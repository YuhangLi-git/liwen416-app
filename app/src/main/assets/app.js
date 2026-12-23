/* global PRESET_DATA, AndroidBridge */
(function () {
  'use strict';

  const STORAGE_KEY = 'seu_wifi25d_map_pkg_v1';
  const hasAndroid = typeof window.AndroidBridge !== 'undefined';

  // ---- Global State ----
  let mapPkg = loadSavedPackage();
  let activeTab = 'locate';

  // Locate state
  let locView = 'auto';
  let lastLocResult = null;
  let lastLocGt = null;

  // Map (build) state
  let mapFloor = '4F';
  let selectedRpId = null;
  let isCollecting = false;

  // Track state
  let trkMode = 'live'; // 'live' | 'replay'
  let trkView = 'all';
  let liveRunning = false;
  let livePoints = [];      // Realtime smoothed WiFi points: [{t, floor, x, y, z}]
  let liveFusedPoints = []; // Post-stop global Procrustes WiFi+IMU fused points: [{t, floor, x, y, z}]
  let liveWifiFixes = [];   // [{t, floor, x, y, z, apCount, throttled}]
  let liveImuRaw = [];      // [{t, ax, ay, az, gx, gy, gz}] (t in seconds from liveStartMs)
  let liveFreshCnt = 0;
  let liveCacheCnt = 0;
  let liveStartMs = 0;
  let liveSteps = 0;
  let liveYaw = 0;          // relative radians for display
  let livePos = null;       // {floor, x, y, z}
  let liveTimer = null;
  let liveWifiTimeout = null;
  let imuLastTs = 0;
  let accEma = 9.81;
  let lastStepMs = 0;
  let stepAbove = false;
  let gVec = [0, 0, 9.81];  // low-pass gravity estimate for vertical yaw projection

  // Replay state
  let replayIdx = 0;
  let replayPlaying = false;
  let replayRaf = null;
  let replayLastFrame = 0;

  // ---- Utilities ----
  function $(id) { return document.getElementById(id); }

  function showToast(msg) {
    const t = $('toast');
    t.textContent = msg;
    t.classList.add('show');
    clearTimeout(t._tid);
    t._tid = setTimeout(() => t.classList.remove('show'), 2400);
  }

  function deepClone(o) { return JSON.parse(JSON.stringify(o)); }

  function loadSavedPackage() {
    try {
      const raw = localStorage.getItem(STORAGE_KEY);
      if (raw) {
        const parsed = JSON.parse(raw);
        if (parsed && parsed.geometry && Array.isArray(parsed.rps)) return parsed;
      }
    } catch (e) { /* ignore */ }
    return deepClone(PRESET_DATA.defaultMapPackage);
  }

  function savePackage() {
    try {
      localStorage.setItem(STORAGE_KEY, JSON.stringify(mapPkg));
    } catch (e) { /* storage full */ }
    updateHeaderAndPkgUI();
  }

  function radioKey(bssid, freq) {
    const b = String(bssid || '').trim().toLowerCase();
    const f = String(freq || '').trim();
    if (b.length >= 17) return b.slice(3) + '_' + f;
    return b + (f ? '_' + f : '');
  }

  function parseNetworkSurveyCsv(text) {
    const lines = text.split(/\r?\n/);
    let header = null;
    const byTime = new Map();
    for (const rawLine of lines) {
      const line = rawLine.trim();
      if (!line || line.startsWith('#')) continue;
      const cols = line.split(',');
      if (!header) {
        header = cols.map(c => c.trim().toLowerCase());
        continue;
      }
      const idxT = header.indexOf('devicetime');
      const idxB = header.indexOf('bssid');
      const idxS = header.indexOf('signalstrength');
      const idxF = header.indexOf('frequencymhz');
      if (idxB < 0 || idxS < 0) continue;
      const t = idxT >= 0 ? cols[idxT] : 'round_0';
      const b = cols[idxB];
      const s = parseFloat(cols[idxS]);
      const f = idxF >= 0 ? cols[idxF] : '';
      if (!b || !Number.isFinite(s) || s >= 0) continue;
      const rk = radioKey(b, f);
      if (!byTime.has(t)) byTime.set(t, new Map());
      const m = byTime.get(t);
      if (!m.has(rk)) m.set(rk, []);
      m.get(rk).push(s);
    }
    const rounds = [];
    for (const [, m] of byTime.entries()) {
      const obj = {};
      for (const [rk, arr] of m.entries()) {
        obj[rk] = arr.reduce((a, b) => a + b, 0) / arr.length;
      }
      if (Object.keys(obj).length > 0) rounds.push(obj);
    }
    return rounds;
  }

  function rebuildCoreAps() {
    const cnt = new Map();
    for (const rp of mapPkg.rps) {
      for (const rk of Object.keys(rp.fp || {})) {
        cnt.set(rk, (cnt.get(rk) || 0) + 1);
      }
    }
    const aps = [];
    for (const [rk, c] of cnt.entries()) {
      if (c >= 1) aps.push(rk);
    }
    aps.sort();
    mapPkg.aps = aps;
  }

  // ---- Geometry Clamp (No Wall Crossing) ----
  function clampMap(floor, x, y) {
    if (floor === '5F') {
      return [Math.max(3.15, Math.min(8.65, x)), Math.max(6.75, Math.min(10.65, y))];
    }
    if (floor === 'stairs') {
      return [Math.max(-2.65, Math.min(5.45, x)), Math.max(10.95, Math.min(13.85, y))];
    }
    if (x >= 9.22) {
      return [Math.max(9.22, Math.min(11.65, x)), Math.max(2.05, Math.min(8.35, y))];
    }
    if (x >= 3.0) {
      const cy = Math.max(6.75, Math.min(10.65, y));
      const cx = Math.max(3.15, Math.min(cy > 8.5 ? 8.65 : 9.22, x));
      return [cx, cy];
    }
    return [Math.max(0.15, Math.min(3.0, x)), Math.max(6.75, Math.min(8.30, y))];
  }

  function inferRegionLabel(floor, x, y) {
    if (floor === 'stairs') return '楼梯间 (4F↔5F)';
    if (floor === '5F') return '5F 中间走廊 C';
    if (x < 3.0) return '4F 左侧支廊 B';
    if (x >= 9.22) return '4F 右侧走廊 R';
    return '4F 中间走廊 C';
  }

  // ---- 2.5D Localization Engine ----
  function checkGuardrails() {
    if (!mapPkg || !mapPkg.geometry) return '未加载有效地图包，无法定位。';
    if (!mapPkg.calibrated) return '当前地图包尚未完成比例尺标定，请先在建图/地图包中标定。';
    if (!mapPkg.rps || mapPkg.rps.length < 2) return '当前地图包参考点不足（少于 2 个），请先在「建图」页采集数据。';
    if (!mapPkg.aps || mapPkg.aps.length < 3) return '当前指纹库有效 AP 特征不足，无法进行定位。';
    return null;
  }

  function localizeScan(scanDict, algo = 'wknn_cos', useClamp = true) {
    const guardErr = checkGuardrails();
    if (guardErr) return { ok: false, level: 4, levelText: '异常拦截', message: guardErr };

    const missing = mapPkg.missing_rssi || -100;
    const aps = mapPkg.aps;
    const D = aps.length;

    // Build query vector
    const q = new Float64Array(D);
    let matchedAps = 0;
    let qNorm2 = 0;
    for (let j = 0; j < D; j++) {
      const v = scanDict[aps[j]];
      if (v !== undefined && v < 0) {
        q[j] = v;
        matchedAps++;
      } else {
        q[j] = missing;
      }
      const s = Math.max(0, q[j] - missing);
      qNorm2 += s * s;
    }
    const qNorm = Math.sqrt(qNorm2) || 1e-9;

    if (matchedAps < 3) {
      return {
        ok: false, level: 4, levelText: 'L4 · 无法定位',
        matchedAps, bestSim: 0,
        message: `仅匹配到 ${matchedAps} 个建库 AP（需至少 3 个），可能不在李文正楼 416 覆盖范围内，拒绝输出误导坐标。`
      };
    }

    // Score all RPs using Cosine similarity (for Stage 1 floor classification)
    const scored = mapPkg.rps.map(rp => {
      let dot = 0, rNorm2 = 0, l2Sum = 0, ll = 0;
      const fp = rp.fp || {};
      const st = rp.std || {};
      for (let j = 0; j < D; j++) {
        const rv = fp[aps[j]] !== undefined ? fp[aps[j]] : missing;
        const qs = Math.max(0, q[j] - missing);
        const rs = Math.max(0, rv - missing);
        dot += qs * rs;
        rNorm2 += rs * rs;
        const diff = q[j] - rv;
        l2Sum += diff * diff;
        const sd = st[aps[j]] !== undefined ? Math.max(4.0, st[aps[j]]) : 4.0;
        ll += -0.5 * Math.log(2 * Math.PI * sd * sd) - (diff * diff) / (2 * sd * sd);
      }
      const sim = dot / (qNorm * (Math.sqrt(rNorm2) || 1e-9));
      const cosDist = Math.max(0, 1 - sim);
      const l2Dist = Math.sqrt(l2Sum);
      return { rp, sim, cosDist, l2Dist, ll };
    });

    scored.sort((a, b) => a.cosDist - b.cosDist);
    const bestSim = scored[0].sim;

    // Stage 1: Floor classification (Cosine-WKNN3)
    const top3All = scored.slice(0, Math.min(3, scored.length));
    const votes = {};
    for (const item of top3All) {
      const w = 1.0 / (item.cosDist + 1e-6);
      votes[item.rp.floor] = (votes[item.rp.floor] || 0) + w;
    }
    const predFloor = Object.entries(votes).sort((a, b) => b[1] - a[1])[0][0];

    // Stage 2: Intra-floor coordinate estimation
    const sub = scored.filter(s => s.rp.floor === predFloor);
    let px = sub[0].rp.x, py = sub[0].rp.y, pz = sub[0].rp.z || 0;
    let neighbors = [];

    if (algo === 'nn_l2') {
      sub.sort((a, b) => a.l2Dist - b.l2Dist);
      px = sub[0].rp.x; py = sub[0].rp.y; pz = sub[0].rp.z || 0;
      neighbors = [sub[0].rp];
    } else if (algo === 'knn_l2') {
      sub.sort((a, b) => a.l2Dist - b.l2Dist);
      const k = Math.min(2, sub.length);
      px = 0; py = 0; pz = 0;
      for (let i = 0; i < k; i++) {
        px += sub[i].rp.x / k; py += sub[i].rp.y / k; pz += (sub[i].rp.z || 0) / k;
        neighbors.push(sub[i].rp);
      }
    } else if (algo === 'bayes') {
      const maxLl = Math.max(...sub.map(s => s.ll));
      let sumP = 0;
      const probs = sub.map(s => {
        const p = Math.exp(s.ll - maxLl);
        sumP += p;
        return p;
      });
      px = 0; py = 0; pz = 0;
      for (let i = 0; i < sub.length; i++) {
        const w = probs[i] / (sumP || 1);
        px += w * sub[i].rp.x; py += w * sub[i].rp.y; pz += w * (sub[i].rp.z || 0);
      }
      neighbors = sub.slice().sort((a, b) => b.ll - a.ll).slice(0, 3).map(s => s.rp);
    } else {
      // WKNN-Cosine (default)
      sub.sort((a, b) => a.cosDist - b.cosDist);
      const k = Math.min(predFloor === '5F' ? 2 : 3, sub.length);
      let wSum = 0;
      const ws = [];
      for (let i = 0; i < k; i++) {
        const w = 1.0 / Math.pow(sub[i].cosDist + 1e-6, 2);
        ws.push(w); wSum += w;
        neighbors.push(sub[i].rp);
      }
      px = 0; py = 0; pz = 0;
      for (let i = 0; i < k; i++) {
        const w = ws[i] / wSum;
        px += w * sub[i].rp.x; py += w * sub[i].rp.y; pz += w * (sub[i].rp.z || 0);
      }
    }

    if (predFloor === '4F') pz = 0.0;
    else if (predFloor === '5F') pz = 3.0;
    else pz = Math.max(0, Math.min(3.0, pz));

    if (useClamp) {
      [px, py] = clampMap(predFloor, px, py);
    }

    // 4-Level Graded Output
    const region = inferRegionLabel(predFloor, px, py);
    let level = 1, levelText = 'L1 · 精确坐标', msg = `定位成功：${region}`;
    if (bestSim < 0.25) {
      level = 4; levelText = 'L4 · 无法定位';
      msg = `特征相似度过低 (${(bestSim * 100).toFixed(0)}%)，当前环境与指纹库差异过大，拒绝输出坐标。`;
      return { ok: false, level, levelText, matchedAps, bestSim, message: msg };
    } else if (bestSim < 0.45) {
      level = 3; levelText = 'L3 · 仅输出楼层';
      msg = `信号波动较大（相似度 ${(bestSim * 100).toFixed(0)}%），降级仅输出楼层：${predFloor}。`;
    } else if (predFloor === 'stairs' || bestSim < 0.62) {
      level = 2; levelText = 'L2 · 楼层+区域';
      msg = predFloor === 'stairs'
        ? `当前位于楼梯间过渡区域（约高度 ${pz.toFixed(1)} m）。`
        : `中等置信度（${(bestSim * 100).toFixed(0)}%），输出楼层与功能区：${region}。`;
    }

    return {
      ok: true, level, levelText, floor: predFloor, region,
      x: px, y: py, z: pz, bestSim, matchedAps, neighbors, message: msg
    };
  }

  // ---- Canvas Floorplan Renderer ----
  function getTransform(canvas, mode) {
    const dpr = window.devicePixelRatio || 1;
    const rect = canvas.getBoundingClientRect();
    const w = Math.max(300, Math.round(rect.width));
    const h = Math.max(240, Math.round(rect.height));
    if (canvas.width !== w * dpr || canvas.height !== h * dpr) {
      canvas.width = w * dpr;
      canvas.height = h * dpr;
    }
    const ctx = canvas.getContext('2d');
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);

    // Coordinate bounds depending on mode
    let xmin = -3.3, xmax = 12.3, ymin = 1.4, ymax = 14.5;
    if (mode === '5F') { xmin = -3.2; xmax = 9.8; ymin = 6.0; ymax = 14.5; }
    else if (mode === 'stairs') { xmin = -3.3; xmax = 6.2; ymin = 10.2; ymax = 14.5; }

    const pad = 16;
    const sx = (w - pad * 2) / (xmax - xmin);
    const sy = (h - pad * 2) / (ymax - ymin);
    const s = Math.min(sx, sy);
    const ox = (w - (xmax - xmin) * s) / 2 - xmin * s;
    const oy = (h - (ymax - ymin) * s) / 2 + ymax * s;

    return {
      ctx, w, h, s,
      toPx: (x, y) => [ox + x * s, oy - y * s],
      toWorld: (px, py) => [(px - ox) / s, (oy - py) / s]
    };
  }

  function drawPoly(ctx, pts, toPx, fill, stroke, lineW = 1.5, dash = []) {
    if (!pts || pts.length < 3) return;
    ctx.save();
    ctx.beginPath();
    const [x0, y0] = toPx(pts[0][0], pts[0][1]);
    ctx.moveTo(x0, y0);
    for (let i = 1; i < pts.length; i++) {
      const [xi, yi] = toPx(pts[i][0], pts[i][1]);
      ctx.lineTo(xi, yi);
    }
    ctx.closePath();
    if (fill) { ctx.fillStyle = fill; ctx.fill(); }
    if (stroke) { ctx.strokeStyle = stroke; ctx.lineWidth = lineW; ctx.setLineDash(dash); ctx.stroke(); }
    ctx.restore();
  }

  function drawBaseMap(tf, floorMode) {
    const { ctx, w, h, toPx } = tf;
    ctx.clearRect(0, 0, w, h);
    ctx.fillStyle = '#0b1220';
    ctx.fillRect(0, 0, w, h);

    // Subtle 1m grid
    ctx.strokeStyle = 'rgba(148,163,184,0.08)';
    ctx.lineWidth = 1;
    for (let gx = -3; gx <= 12; gx++) {
      const [px] = toPx(gx, 0);
      ctx.beginPath(); ctx.moveTo(px, 0); ctx.lineTo(px, h); ctx.stroke();
    }
    for (let gy = 2; gy <= 14; gy++) {
      const [, py] = toPx(0, gy);
      ctx.beginPath(); ctx.moveTo(0, py); ctx.lineTo(w, py); ctx.stroke();
    }

    const g4 = mapPkg.geometry['4F'];
    const g5 = mapPkg.geometry['5F'];

    if (floorMode === '4F' || floorMode === 'all') {
      drawPoly(ctx, g4.B, toPx, 'rgba(56,189,248,0.10)', '#38bdf8', 1.5);
      drawPoly(ctx, g4.C, toPx, 'rgba(56,189,248,0.12)', '#38bdf8', 1.5);
      drawPoly(ctx, g4.R, toPx, 'rgba(56,189,248,0.10)', '#38bdf8', 1.5);
      drawPoly(ctx, g4.O, toPx, 'rgba(100,116,139,0.22)', '#475569', 1.2, [4, 3]);
      drawPoly(ctx, g4.stairs, toPx, 'rgba(245,158,11,0.12)', '#f59e0b', 1.5);
    } else if (floorMode === '5F') {
      drawPoly(ctx, g5.C, toPx, 'rgba(168,85,247,0.15)', '#a855f7', 1.6);
      drawPoly(ctx, g5.stairs, toPx, 'rgba(245,158,11,0.10)', '#f59e0b', 1.4, [4, 3]);
    } else if (floorMode === 'stairs') {
      drawPoly(ctx, g4.stairs, toPx, 'rgba(245,158,11,0.16)', '#f59e0b', 1.8);
    }

    // Door opening highlight
    const door = g4.door;
    if (door) {
      const [dx1, dy1] = toPx(door.x1, 10.8);
      const [dx2, dy2] = toPx(door.x2, 10.8);
      ctx.strokeStyle = '#22c55e'; ctx.lineWidth = 3.5;
      ctx.beginPath(); ctx.moveTo(dx1, dy1); ctx.lineTo(dx2, dy2); ctx.stroke();
    }

    // Region labels
    ctx.fillStyle = 'rgba(226,232,240,0.45)';
    ctx.font = 'bold 11px sans-serif';
    ctx.textAlign = 'center';
    const labelAt = (txt, x, y) => { const [px, py] = toPx(x, y); ctx.fillText(txt, px, py); };
    if (floorMode === '4F' || floorMode === 'all') {
      labelAt('B', 1.5, 7.5); labelAt(floorMode === 'all' ? '4F/5F 走廊 C' : '走廊 C', 5.9, 8.6);
      labelAt('右侧走廊 R', 10.5, 5.2); labelAt('障碍 O', 10.3, 9.6); labelAt('楼梯间 T', 1.4, 12.4);
    } else if (floorMode === '5F') {
      labelAt('5F 中间走廊 C', 5.9, 8.6); labelAt('楼梯口', 4.4, 11.15);
    } else if (floorMode === 'stairs') {
      labelAt('楼梯间 T (4F → 半层平台 → 5F)', 1.4, 12.4);
    }
  }

  function drawRps(tf, filterFloor, highlightIds = [], selectedId = null) {
    const { ctx, toPx } = tf;
    for (const rp of mapPkg.rps) {
      if (filterFloor !== 'all' && rp.floor !== filterFloor) continue;
      const [px, py] = toPx(rp.x, rp.y);
      const isSel = rp.id === selectedId;
      const isHi = highlightIds.includes(rp.id);
      ctx.beginPath();
      ctx.arc(px, py, isSel ? 6.5 : (isHi ? 5.5 : 3.8), 0, Math.PI * 2);
      ctx.fillStyle = isSel ? '#f59e0b' : (isHi ? '#38bdf8' : (rp.floor === '5F' ? '#a855f7' : rp.floor === 'stairs' ? '#f59e0b' : '#64748b'));
      ctx.fill();
      if (isSel || isHi) {
        ctx.strokeStyle = '#fff'; ctx.lineWidth = 1.6; ctx.stroke();
      }
      ctx.fillStyle = isSel || isHi ? '#f8fafc' : 'rgba(203,213,225,0.75)';
      ctx.font = (isSel ? 'bold ' : '') + '9.5px sans-serif';
      ctx.textAlign = 'center';
      ctx.fillText(rp.id, px, py - 8);
    }
  }

  // ---- Render Locate Canvas ----
  function renderLocateCanvas() {
    const view = locView === 'auto'
      ? (lastLocResult && lastLocResult.ok ? lastLocResult.floor : '4F')
      : locView;
    const tf = getTransform($('locCanvas'), view);
    drawBaseMap(tf, view);
    const hi = lastLocResult && lastLocResult.neighbors ? lastLocResult.neighbors.map(n => n.id) : [];
    drawRps(tf, view, hi);

    // Draw GT if from sample scan
    if (lastLocGt && (view === 'all' || view === lastLocGt.floor)) {
      const [gx, gy] = tf.toPx(lastLocGt.x, lastLocGt.y);
      tf.ctx.beginPath(); tf.ctx.arc(gx, gy, 6, 0, Math.PI * 2);
      tf.ctx.fillStyle = '#22c55e'; tf.ctx.fill();
      tf.ctx.strokeStyle = '#fff'; tf.ctx.lineWidth = 1.8; tf.ctx.stroke();
    }

    // Draw LOC result
    if (lastLocResult && lastLocResult.ok && lastLocResult.level <= 2 && (view === 'all' || view === lastLocResult.floor)) {
      const [lx, ly] = tf.toPx(lastLocResult.x, lastLocResult.y);
      if (lastLocGt && lastLocGt.floor === lastLocResult.floor) {
        const [gx, gy] = tf.toPx(lastLocGt.x, lastLocGt.y);
        tf.ctx.strokeStyle = 'rgba(239,68,68,0.75)'; tf.ctx.lineWidth = 1.8;
        tf.ctx.setLineDash([4, 3]);
        tf.ctx.beginPath(); tf.ctx.moveTo(gx, gy); tf.ctx.lineTo(lx, ly); tf.ctx.stroke();
        tf.ctx.setLineDash([]);
      }
      tf.ctx.beginPath(); tf.ctx.arc(lx, ly, 13, 0, Math.PI * 2);
      tf.ctx.fillStyle = 'rgba(239,68,68,0.22)'; tf.ctx.fill();
      tf.ctx.beginPath(); tf.ctx.arc(lx, ly, 6.5, 0, Math.PI * 2);
      tf.ctx.fillStyle = '#ef4444'; tf.ctx.fill();
      tf.ctx.strokeStyle = '#fff'; tf.ctx.lineWidth = 2; tf.ctx.stroke();
    }
  }

  function displayLocResult(res, gt = null) {
    lastLocResult = res;
    lastLocGt = gt;
    const badge = $('locLevelBadge');
    badge.textContent = res.levelText || '--';
    badge.className = 'badge ' + (res.level === 1 ? 'ok' : res.level === 2 ? '' : res.level === 3 ? 'warn' : 'err');
    $('locSummaryText').textContent = res.message;

    if (res.ok) {
      $('resFloor').textContent = res.floor === 'stairs' ? '楼梯间' : res.floor;
      $('resCoord').textContent = res.level <= 2 ? `${res.x.toFixed(2)}, ${res.y.toFixed(2)}` : '已降级隐藏';
      $('resConf').textContent = `${(res.bestSim * 100).toFixed(0)}% / ${res.matchedAps}`;
      let detail = `最近邻参考点：${(res.neighbors || []).map(n => n.id).join(', ')}`;
      if (gt) {
        const err = Math.hypot(res.x - gt.x, res.y - gt.y);
        const flOk = res.floor === gt.floor ? '楼层正确' : `楼层误判(真值${gt.floor})`;
        detail += ` ｜ 与真值 ${gt.id} 误差：${err.toFixed(2)} m（${flOk}）`;
      }
      $('resDetailLine').textContent = detail;
    } else {
      $('resFloor').textContent = '无法定位';
      $('resCoord').textContent = '--';
      $('resConf').textContent = `${((res.bestSim || 0) * 100).toFixed(0)}% / ${res.matchedAps || 0}`;
      $('resDetailLine').textContent = '已触发分级降级与异常防护机制。';
    }
    renderLocateCanvas();
  }

  // ---- Render Map (Build) Canvas ----
  function renderMapCanvas() {
    const tf = getTransform($('mapCanvas'), mapFloor);
    drawBaseMap(tf, mapFloor);
    drawRps(tf, mapFloor, [], selectedRpId);
  }

  function refreshRpList() {
    const box = $('rpListBox');
    const sub = mapPkg.rps.filter(r => r.floor === mapFloor);
    $('mapRpCountBadge').textContent = `总计 ${mapPkg.rps.length} 点`;
    const c4 = mapPkg.rps.filter(r => r.floor === '4F').length;
    const cs = mapPkg.rps.filter(r => r.floor === 'stairs').length;
    const c5 = mapPkg.rps.filter(r => r.floor === '5F').length;
    document.querySelector('[data-map-floor="4F"]').textContent = `4F (${c4}点)`;
    document.querySelector('[data-map-floor="stairs"]').textContent = `楼梯间 (${cs}点)`;
    document.querySelector('[data-map-floor="5F"]').textContent = `5F (${c5}点)`;

    if (sub.length === 0) {
      box.innerHTML = '<div style="font-size:12px;color:var(--muted);padding:8px;">当前楼层暂无参考点，请点击上方平面图添加。</div>';
      return;
    }
    box.innerHTML = sub.map(rp => `
      <div class="rp-item ${rp.id === selectedRpId ? 'selected' : ''}" data-rp-id="${rp.id}">
        <span><b>${rp.id}</b> · (${rp.x.toFixed(2)}, ${rp.y.toFixed(2)}) m</span>
        <span style="color:var(--muted);">${rp.rounds || 0} 轮 · ${Object.keys(rp.fp || {}).length} AP</span>
      </div>
    `).join('');
    box.querySelectorAll('.rp-item').forEach(el => {
      el.addEventListener('click', () => selectRp(el.dataset.rpId));
    });
  }

  function selectRp(id) {
    selectedRpId = id;
    const rp = mapPkg.rps.find(r => r.id === id);
    if (rp) {
      $('inpRpId').value = rp.id;
      $('inpRpFloor').value = rp.floor;
      $('inpRpX').value = rp.x.toFixed(2);
      $('inpRpY').value = rp.y.toFixed(2);
      $('inpRpZ').value = (rp.z || 0).toFixed(2);
    }
    refreshRpList();
    renderMapCanvas();
  }

  function nextRpId(floor) {
    const prefix = floor === '4F' ? 'P4-' : floor === '5F' ? 'P5-' : 'S-';
    let maxN = 0;
    for (const rp of mapPkg.rps) {
      if (rp.id.startsWith(prefix)) {
        const n = parseInt(rp.id.slice(prefix.length), 10);
        if (Number.isFinite(n) && n > maxN) maxN = n;
      }
    }
    return prefix + String(maxN + 1).padStart(2, '0');
  }

  function mergeRoundsIntoRp(rp, roundsList) {
    const sums = new Map();
    const sum2 = new Map();
    const cnts = new Map();
    for (const rd of roundsList) {
      for (const [rk, val] of Object.entries(rd)) {
        sums.set(rk, (sums.get(rk) || 0) + val);
        sum2.set(rk, (sum2.get(rk) || 0) + val * val);
        cnts.set(rk, (cnts.get(rk) || 0) + 1);
      }
    }
    const fp = {}, std = {};
    const nRds = roundsList.length;
    const missing = mapPkg.missing_rssi || -100;
    for (const [rk, s] of sums.entries()) {
      const c = cnts.get(rk);
      const mean = (s + (nRds - c) * missing) / nRds;
      const meanSq = (sum2.get(rk) + (nRds - c) * missing * missing) / nRds;
      const sd = Math.max(4.0, Math.sqrt(Math.max(0, meanSq - mean * mean)));
      fp[rk] = Math.round(mean * 100) / 100;
      std[rk] = Math.round(sd * 100) / 100;
    }
    rp.fp = fp;
    rp.std = std;
    rp.rounds = nRds;
    rebuildCoreAps();
    savePackage();
  }

  // ---- Android Bridge Helpers ----
  function scanWifiOnce() {
    return new Promise((resolve, reject) => {
      if (!hasAndroid) {
        reject(new Error('当前为浏览器模式，无法调用手机底层 WiFi 扫描。请使用离线样本或导入 CSV，或在安卓手机安装 APK。'));
        return;
      }
      window.__onWifiScanResult = (jsonStr) => {
        try {
          const obj = typeof jsonStr === 'string' ? JSON.parse(jsonStr) : jsonStr;
          if (obj.error) { reject(new Error(obj.error)); return; }
          const dict = {};
          const sums = new Map();
          for (const ap of (obj.aps || [])) {
            const rk = radioKey(ap.bssid, ap.freq);
            if (!sums.has(rk)) sums.set(rk, []);
            sums.get(rk).push(ap.rssi);
          }
          for (const [rk, arr] of sums.entries()) {
            dict[rk] = arr.reduce((a, b) => a + b, 0) / arr.length;
          }
          resolve({ dict, rawCount: (obj.aps || []).length, throttled: !!obj.throttled });
        } catch (e) {
          reject(e);
        }
      };
      try {
        AndroidBridge.scanWifi();
      } catch (e) {
        reject(e);
      }
    });
  }

  // ---- Live WiFi + IMU Two-Stage Trajectory Engine ----
  // Stage A (walking): High-frequency chained WiFi scan -> smoothed realtime path (no heading assumption!)
  //                    while silently recording 50Hz Acc + Gyro in liveImuRaw.
  // Stage B (on stop): Global Procrustes similarity alignment + stair step factor + Gaussian soft pull.
  window.__onImuBatch = function (jsonStr) {
    if (!liveRunning) return;
    let samples;
    try { samples = typeof jsonStr === 'string' ? JSON.parse(jsonStr) : jsonStr; } catch (e) { return; }
    for (const s of samples) {
      const ts = s.t; // ms
      const tSec = Math.max(0, (ts - liveStartMs) / 1000);
      liveImuRaw.push({ t: tSec, ax: s.ax, ay: s.ay, az: s.az, gx: s.gx, gy: s.gy, gz: s.gz });

      const dt = imuLastTs > 0 ? Math.min(0.1, Math.max(0, (ts - imuLastTs) / 1000)) : 0.02;
      imuLastTs = ts;

      // Low-pass gravity vector
      const alphaG = 0.92;
      gVec[0] = alphaG * gVec[0] + (1 - alphaG) * s.ax;
      gVec[1] = alphaG * gVec[1] + (1 - alphaG) * s.ay;
      gVec[2] = alphaG * gVec[2] + (1 - alphaG) * s.az;
      const gNorm = Math.hypot(gVec[0], gVec[1], gVec[2]) || 9.81;

      // Gravity-projected vertical angular velocity (for telemetry display)
      const gzProj = (s.gx * gVec[0] + s.gy * gVec[1] + s.gz * gVec[2]) / gNorm;
      if (Math.abs(gzProj) > 0.03) {
        liveYaw += gzProj * dt;
      }

      // Step counter (telemetry only; does NOT push unaligned position)
      const aMag = Math.hypot(s.ax, s.ay, s.az);
      accEma = 0.8 * accEma + 0.2 * aMag;
      const dyn = accEma - gNorm;
      if (!stepAbove && dyn > 1.15 && (ts - lastStepMs) > 380) {
        stepAbove = true;
        lastStepMs = ts;
        liveSteps++;
      } else if (stepAbove && dyn < 0.35) {
        stepAbove = false;
      }
    }
    updateLiveTelemetryUI();
  };

  function updateLiveTelemetryUI() {
    $('liveSteps').textContent = String(liveSteps);
    $('liveYaw').textContent = `${Math.round(((liveYaw * 180 / Math.PI) % 360 + 360) % 360)}°`;
    $('liveWifiCnt').textContent = `${liveWifiFixes.length} (${liveFreshCnt}/${liveCacheCnt})`;
    $('liveFloor').textContent = livePos ? (livePos.floor === 'stairs' ? '楼梯间' : livePos.floor) : '--';
    $('livePos').textContent = livePos ? `${livePos.x.toFixed(1)}, ${livePos.y.toFixed(1)}` : '--';
    if (liveRunning) {
      $('liveDur').textContent = `${((Date.now() - liveStartMs) / 1000).toFixed(1)}s`;
    }
  }

  async function runChainedWifiLoop() {
    if (!liveRunning) return;
    let nextDelay = 900;
    try {
      const scan = await scanWifiOnce();
      if (!liveRunning) return;
      if (scan.throttled) {
        liveCacheCnt++;
        nextDelay = 1600;
      } else {
        liveFreshCnt++;
        nextDelay = 850;
      }
      const useClamp = $('selLiveClamp').value === 'on';
      const res = localizeScan(scan.dict, 'wknn_cos', useClamp);
      if (res.ok && res.level <= 2) {
        const t = (Date.now() - liveStartMs) / 1000;
        liveWifiFixes.push({
          t, floor: res.floor, x: res.x, y: res.y, z: res.z,
          apCount: res.matchedAps, throttled: scan.throttled
        });
        if (!livePos || res.floor !== livePos.floor) {
          livePos = { floor: res.floor, x: res.x, y: res.y, z: res.z };
        } else {
          // Exponential smoothing for clean real-time path without heading drift
          const alpha = 0.65;
          let nx = (1 - alpha) * livePos.x + alpha * res.x;
          let ny = (1 - alpha) * livePos.y + alpha * res.y;
          if (useClamp) [nx, ny] = clampMap(livePos.floor, nx, ny);
          livePos.x = nx; livePos.y = ny; livePos.z = (1 - alpha) * livePos.z + alpha * res.z;
        }
        livePoints.push({ t, floor: livePos.floor, x: livePos.x, y: livePos.y, z: livePos.z });
        updateLiveTelemetryUI();
        renderTrackCanvas();
      } else {
        updateLiveTelemetryUI();
      }
    } catch (e) {
      nextDelay = 1500;
    }
    if (liveRunning) {
      liveWifiTimeout = setTimeout(runChainedWifiLoop, nextDelay);
    }
  }

  // Global Procrustes + Stair Factor + Gaussian Soft Pull (ported 1:1 from run_traj_optimization.py)
  function runProcrustesFusion(useClamp) {
    if (liveWifiFixes.length < 3 || liveImuRaw.length < 25) return [];

    const maxT = Math.max(
      liveImuRaw[liveImuRaw.length - 1].t,
      liveWifiFixes[liveWifiFixes.length - 1].t
    );
    const maxB = Math.min(6000, Math.max(10, Math.ceil(maxT * 10)));
    const n = maxB + 1;

    // Bin 50Hz IMU into 0.1s bins with gravity-projected vertical gyro
    const gyrSum = new Float64Array(n);
    const gyrCnt = new Int32Array(n);
    const accSum = new Float64Array(n);
    const accSum2 = new Float64Array(n);
    const accCnt = new Int32Array(n);
    let gxG = 0, gyG = 0, gzG = 9.81;

    for (const s of liveImuRaw) {
      const b = Math.floor(s.t * 10);
      if (b < 0 || b > maxB) continue;
      gxG = 0.92 * gxG + 0.08 * s.ax;
      gyG = 0.92 * gyG + 0.08 * s.ay;
      gzG = 0.92 * gzG + 0.08 * s.az;
      const gn = Math.hypot(gxG, gyG, gzG) || 9.81;
      const gzProj = (s.gx * gxG + s.gy * gyG + s.gz * gzG) / gn;
      gyrSum[b] += gzProj; gyrCnt[b]++;
      const am = Math.hypot(s.ax, s.ay, s.az);
      accSum[b] += am; accSum2[b] += am * am; accCnt[b]++;
    }

    const gz = new Float64Array(n);
    const std = new Float64Array(n);
    let biasSum = 0, biasCnt = 0;
    for (let b = 0; b < n; b++) {
      if (gyrCnt[b] > 0) {
        gz[b] = gyrSum[b] / gyrCnt[b];
        if (b < Math.min(25, n)) { biasSum += gz[b]; biasCnt++; }
      }
      if (accCnt[b] > 1) {
        const m = accSum[b] / accCnt[b];
        std[b] = Math.sqrt(Math.max(0, accSum2[b] / accCnt[b] - m * m));
      }
    }
    const bias = biasCnt > 0 ? biasSum / biasCnt : 0;
    const yaw = new Float64Array(n);
    for (let b = 1; b < n; b++) {
      yaw[b] = yaw[b - 1] + (gz[b] - bias) * 0.1;
    }

    // Assign floor per bin from nearest WiFi anchor in time
    const binFloor = new Array(n);
    let fi = 0;
    for (let b = 0; b < n; b++) {
      const tCur = b * 0.1;
      while (fi + 1 < liveWifiFixes.length &&
             Math.abs(liveWifiFixes[fi + 1].t - tCur) <= Math.abs(liveWifiFixes[fi].t - tCur)) {
        fi++;
      }
      binFloor[b] = liveWifiFixes[fi].floor;
    }

    // Integrate local IMU trajectory (stair horizontal factor = 0.68)
    const imuX = new Float64Array(n);
    const imuY = new Float64Array(n);
    for (let b = 1; b < n; b++) {
      const mov = std[b] > 0.22 ? 1.0 : 0.0;
      let spd = mov * (0.5 + 0.15 * Math.min(1.2, std[b]));
      if (binFloor[b] === 'stairs') spd *= 0.68;
      imuX[b] = imuX[b - 1] + spd * Math.cos(yaw[b]) * 0.1;
      imuY[b] = imuY[b - 1] + spd * Math.sin(yaw[b]) * 0.1;
    }

    // Global 2D Procrustes similarity fit across all WiFi fixes
    const m = liveWifiFixes.length;
    const bins = liveWifiFixes.map(f => Math.max(0, Math.min(maxB, Math.round(f.t * 10))));
    let mIx = 0, mIy = 0, mWx = 0, mWy = 0;
    for (let i = 0; i < m; i++) {
      mIx += imuX[bins[i]]; mIy += imuY[bins[i]];
      mWx += liveWifiFixes[i].x; mWy += liveWifiFixes[i].y;
    }
    mIx /= m; mIy /= m; mWx /= m; mWy /= m;

    let den = 1e-9, numA = 0, numB = 0;
    for (let i = 0; i < m; i++) {
      const icx = imuX[bins[i]] - mIx, icy = imuY[bins[i]] - mIy;
      const wcx = liveWifiFixes[i].x - mWx, wcy = liveWifiFixes[i].y - mWy;
      den += icx * icx + icy * icy;
      numA += icx * wcx + icy * wcy;
      numB += icx * wcy - icy * wcx;
    }
    const a = numA / den;
    const bc = numB / den;

    // If user barely moved (IMU variance tiny), fall back gracefully
    if (den < 0.05) return [];

    // WiFi residuals for Gaussian low-pass soft pull (tau = 14s, alpha = 0.40)
    const resX = new Float64Array(m);
    const resY = new Float64Array(m);
    for (let i = 0; i < m; i++) {
      const icx = imuX[bins[i]] - mIx, icy = imuY[bins[i]] - mIy;
      const px = mWx + a * icx - bc * icy;
      const py = mWy + bc * icx + a * icy;
      resX[i] = liveWifiFixes[i].x - px;
      resY[i] = liveWifiFixes[i].y - py;
    }

    // Smooth Z along stair bins
    const bStart = bins[0], bEnd = bins[m - 1];
    const stairBins = [];
    for (let b = bStart; b <= bEnd; b++) {
      if (binFloor[b] === 'stairs') stairBins.push(b);
    }
    const stairZ = new Float64Array(n);
    if (stairBins.length > 0) {
      const sb0 = stairBins[0], sb1 = stairBins[stairBins.length - 1];
      const zStart = (sb0 > bStart && binFloor[sb0 - 1] === '5F') ? 3.0 : 0.0;
      const zEnd = (sb1 < bEnd && binFloor[sb1 + 1] === '5F') ? 3.0 : (zStart === 3.0 ? 0.0 : 3.0);
      let tot = 0;
      const cum = new Float64Array(stairBins.length);
      for (let i = 1; i < stairBins.length; i++) {
        const bPrev = stairBins[i - 1], bCur = stairBins[i];
        tot += Math.hypot(imuX[bCur] - imuX[bPrev], imuY[bCur] - imuY[bPrev]);
        cum[i] = tot;
      }
      for (let i = 0; i < stairBins.length; i++) {
        const frac = tot > 1e-5 ? cum[i] / tot : i / Math.max(1, stairBins.length - 1);
        stairZ[stairBins[i]] = zStart + (zEnd - zStart) * frac;
      }
    }

    const out = [];
    const tau = 14.0, softPull = 0.40;
    const stepB = Math.max(2, Math.floor((bEnd - bStart) / 300));
    for (let b = bStart; b <= bEnd; b += stepB) {
      const dx = imuX[b] - mIx, dy = imuY[b] - mIy;
      let px = mWx + a * dx - bc * dy;
      let py = mWy + bc * dx + a * dy;
      const tCur = b * 0.1;

      let gwSum = 1e-9, pullX = 0, pullY = 0;
      for (let i = 0; i < m; i++) {
        const dt = (tCur - liveWifiFixes[i].t) / tau;
        const w = Math.exp(-0.5 * dt * dt);
        gwSum += w; pullX += w * resX[i]; pullY += w * resY[i];
      }
      px += softPull * (pullX / gwSum);
      py += softPull * (pullY / gwSum);

      const seg = binFloor[b];
      const pz = seg === '4F' ? 0.0 : seg === '5F' ? 3.0 : stairZ[b];
      if (useClamp) [px, py] = clampMap(seg, px, py);
      out.push({ t: tCur, floor: seg, x: px, y: py, z: pz });
    }
    return out;
  }

  function startLiveTracking() {
    const err = checkGuardrails();
    if (err) { showToast(err); return; }
    if (!hasAndroid) {
      showToast('浏览器无法读取手机陀螺仪与 WiFi，请切换到「T-01 实测跨层回放」或在安卓 APK 中使用！');
      return;
    }
    liveRunning = true;
    livePoints = [];
    liveFusedPoints = [];
    liveWifiFixes = [];
    liveImuRaw = [];
    liveFreshCnt = 0;
    liveCacheCnt = 0;
    liveSteps = 0;
    liveYaw = 0;
    livePos = null;
    liveStartMs = Date.now();
    imuLastTs = 0;

    $('btnStartLiveTrk').classList.add('hidden');
    $('btnStopLiveTrk').classList.remove('hidden');
    $('trkLiveState').textContent = '高频采集中...';
    $('trkLiveState').className = 'badge ok';
    $('selLiveTrkLayer').value = 'realtime';

    try { AndroidBridge.startImu(); } catch (e) { showToast('启动 IMU 失败: ' + e.message); }
    runChainedWifiLoop();
    liveTimer = setInterval(updateLiveTelemetryUI, 500);
    showToast('已启动高频 WiFi 实时追踪 + 后台 50Hz IMU 记录');
  }

  function stopLiveTracking() {
    liveRunning = false;
    clearTimeout(liveWifiTimeout);
    clearInterval(liveTimer);
    if (hasAndroid) {
      try { AndroidBridge.stopImu(); } catch (e) { /* ignore */ }
    }
    $('btnStartLiveTrk').classList.remove('hidden');
    $('btnStopLiveTrk').classList.add('hidden');

    const useClamp = $('selLiveClamp').value === 'on';
    liveFusedPoints = runProcrustesFusion(useClamp);
    if (liveFusedPoints.length > 0) {
      $('selLiveTrkLayer').value = 'fused';
      $('trkLiveState').textContent = `精修完成 (${liveFusedPoints.length}点)`;
      $('trkLiveState').className = 'badge ok';
      showToast(`全局 Procrustes 精修完成（${liveWifiFixes.length} 个 WiFi 锚点 + ${liveImuRaw.length} 帧 IMU）`);
    } else {
      $('selLiveTrkLayer').value = 'realtime';
      $('trkLiveState').textContent = `已记录 ${livePoints.length} 点`;
      $('trkLiveState').className = 'badge';
      showToast('记录已停止（WiFi 锚点或步行距离较短，保留实时 WiFi 轨迹）');
    }
    renderTrackCanvas();
  }

  // ---- Track Canvas Renderer (Live + T-01 Replay) ----
  function renderTrackCanvas() {
    const rep = PRESET_DATA.t01Replay;
    const isReplay = trkMode === 'replay';
    const useFused = !liveRunning && $('selLiveTrkLayer').value === 'fused' && liveFusedPoints.length > 0;
    const activeLiveArr = useFused ? liveFusedPoints : livePoints;
    const trackArr = isReplay
      ? ($('selReplayVer').value === 'map' ? rep.track_map : rep.track_pure)
      : activeLiveArr.map(p => [p.t, p.floor, p.x, p.y, p.z]);

    const curCount = isReplay ? Math.max(1, Math.min(trackArr.length, replayIdx + 1)) : trackArr.length;
    const curPt = curCount > 0 ? trackArr[curCount - 1] : null;
    const view = trkView === 'auto' ? (curPt ? curPt[1] : '4F') : trkView;

    const tf = getTransform($('trkCanvas'), view);
    drawBaseMap(tf, view);
    drawRps(tf, view);

    const { ctx, toPx } = tf;

    // Draw GT polyline in replay mode
    if (isReplay && $('selReplayGt').value !== 'none') {
      ctx.save();
      ctx.strokeStyle = 'rgba(34,197,94,0.85)';
      ctx.lineWidth = 2.4;
      ctx.setLineDash([6, 4]);
      for (const fl of ['4F', 'stairs', '5F']) {
        if (view !== 'all' && view !== fl) continue;
        const poly = rep.gt[fl];
        ctx.beginPath();
        poly.forEach((pt, idx) => {
          const [px, py] = toPx(pt[0], pt[1]);
          if (idx === 0) ctx.moveTo(px, py); else ctx.lineTo(px, py);
        });
        ctx.stroke();
      }
      ctx.restore();
    }

    // Draw WiFi fixes
    const fixes = isReplay ? ($('selReplayGt').value === 'both' ? rep.wifi_fixes : []) : liveWifiFixes;
    const curT = curPt ? curPt[0] : 99999;
    for (const f of fixes) {
      if (isReplay && f.t > curT) continue;
      if (view !== 'all' && view !== f.floor) continue;
      const [px, py] = toPx(f.x, f.y);
      ctx.beginPath(); ctx.arc(px, py, 4.2, 0, Math.PI * 2);
      ctx.fillStyle = 'rgba(239,68,68,0.85)'; ctx.fill();
    }

    // Draw continuous trajectory colored by floor
    const segColors = { '4F': '#38bdf8', 'stairs': '#f59e0b', '5F': '#a855f7' };
    for (let i = 1; i < curCount; i++) {
      const p0 = trackArr[i - 1], p1 = trackArr[i];
      if (view !== 'all' && p1[1] !== view) continue;
      const [x0, y0] = toPx(p0[2], p0[3]);
      const [x1, y1] = toPx(p1[2], p1[3]);
      ctx.strokeStyle = segColors[p1[1]] || '#38bdf8';
      ctx.lineWidth = 3.0;
      ctx.beginPath(); ctx.moveTo(x0, y0); ctx.lineTo(x1, y1); ctx.stroke();
    }

    // Current position head
    if (curPt && (view === 'all' || view === curPt[1])) {
      const [hx, hy] = toPx(curPt[2], curPt[3]);
      ctx.beginPath(); ctx.arc(hx, hy, 11, 0, Math.PI * 2);
      ctx.fillStyle = 'rgba(255,255,255,0.22)'; ctx.fill();
      ctx.beginPath(); ctx.arc(hx, hy, 5.5, 0, Math.PI * 2);
      ctx.fillStyle = segColors[curPt[1]] || '#fff'; ctx.fill();
      ctx.strokeStyle = '#fff'; ctx.lineWidth = 2; ctx.stroke();
    }

    if (isReplay && curPt) {
      const relT = Math.max(0, curPt[0] - rep.t0);
      $('replayTimeLabel').textContent = `${relT.toFixed(1)} s / ${rep.duration_s.toFixed(1)} s`;
      $('replayPosLabel').textContent = `${curPt[1]} (${curPt[2].toFixed(2)}, ${curPt[3].toFixed(2)}, z=${curPt[4].toFixed(1)})`;
    }
  }

  function stepReplay(ts) {
    if (!replayPlaying) return;
    const rep = PRESET_DATA.t01Replay;
    const total = rep.track_map.length;
    const speed = parseFloat($('selReplaySpeed').value) || 2;
    if (!replayLastFrame) replayLastFrame = ts;
    const dt = (ts - replayLastFrame) / 1000;
    if (dt >= 0.08 / speed) {
      replayLastFrame = ts;
      replayIdx += Math.max(1, Math.round(dt * 8 * speed));
      if (replayIdx >= total - 1) {
        replayIdx = total - 1;
        replayPlaying = false;
        $('btnReplayPlay').textContent = '▶ 重新播放';
      }
      $('rngReplay').value = String(replayIdx);
      renderTrackCanvas();
    }
    if (replayPlaying) replayRaf = requestAnimationFrame(stepReplay);
  }

  // ---- Export File Helper (Android WebView + Browser fallback) ----
  function exportTextFile(filename, text, mime = 'application/json') {
    if (hasAndroid && typeof AndroidBridge.saveTextFile === 'function') {
      try {
        const savedPath = AndroidBridge.saveTextFile(filename, text);
        showToast('已保存到：' + savedPath);
        return;
      } catch (e) { /* fallback */ }
    }
    const blob = new Blob([text], { type: mime });
    const url = URL.createObjectURL(blob);
    const a = document.createElement('a');
    a.href = url; a.download = filename;
    document.body.appendChild(a); a.click(); a.remove();
    setTimeout(() => URL.revokeObjectURL(url), 1000);
    showToast('已导出 ' + filename);
  }

  // ---- Header / Package / Diagnostics UI ----
  function updateHeaderAndPkgUI() {
    $('hdrPkgName').textContent = `${mapPkg.name} · ${mapPkg.rps.length}点 / ${mapPkg.aps.length} AP`;
    const guardErr = checkGuardrails();
    const banner = $('locGuardBanner');
    if (guardErr) {
      banner.textContent = '⚠️ 异常状态拦截：' + guardErr;
      banner.classList.remove('hidden');
    } else {
      banner.classList.add('hidden');
    }

    const c4 = mapPkg.rps.filter(r => r.floor === '4F').length;
    const cs = mapPkg.rps.filter(r => r.floor === 'stairs').length;
    const c5 = mapPkg.rps.filter(r => r.floor === '5F').length;
    $('pkgInfoBox').innerHTML = `
      <div><b>名称：</b>${mapPkg.name}</div>
      <div><b>标识：</b><span class="mono">${mapPkg.id}</span></div>
      <div><b>参考点分布：</b>4F ${c4} 点 ｜ 楼梯间 ${cs} 点 ｜ 5F ${c5} 点（共 ${mapPkg.rps.length} 点）</div>
      <div><b>指纹特征维度：</b>${mapPkg.aps.length} 个去重物理 AP 射频</div>
      <div><b>标定比例：</b>1 m = ${mapPkg.scale_px_per_m || 100} px</div>
    `;
    refreshRpList();
  }

  function updateDiagUI() {
    const badge = $('hdrModeBadge');
    if (hasAndroid) {
      badge.textContent = '安卓传感器就绪';
      badge.className = 'badge ok';
      let info = '运行环境：Android 原生 WebView 混合壳';
      try {
        const st = JSON.parse(AndroidBridge.getStatus());
        info += `<br/>定位权限：${st.hasLocationPerm ? '已授权 ✅' : '未授权 ❌（请允许位置权限）'}`;
        info += `<br/>WiFi 开关：${st.wifiEnabled ? '已开启 ✅' : '未开启 ❌'}`;
        info += `<br/>加速度计：${st.hasAcc ? '可用 ✅' : '缺失 ❌'} ｜ 陀螺仪：${st.hasGyro ? '可用 ✅' : '缺失 ❌'}`;
      } catch (e) { /* ignore */ }
      $('diagBox').innerHTML = info;
    } else {
      badge.textContent = '离线浏览/回放';
      badge.className = 'badge warn';
      $('diagBox').innerHTML =
        '运行环境：PC / 手机浏览器（离线演示模式）。<br/>支持 25 点离线样本测试、导入 Network Survey CSV、建图编辑、地图包导入导出与 T-01 跨层轨迹回放。<br/>打包为 Android APK 安装后，将自动激活手机底层 WiFi 扫描与陀螺仪/加速度计实时轨迹记录。';
    }
  }

  // ---- Event Wiring ----
  function initEvents() {
    // Bottom navigation
    document.querySelectorAll('.nav-item').forEach(btn => {
      btn.addEventListener('click', () => {
        activeTab = btn.dataset.tab;
        document.querySelectorAll('.nav-item').forEach(b => b.classList.toggle('active', b === btn));
        document.querySelectorAll('.tab-panel').forEach(p => p.classList.toggle('active', p.id === 'tab-' + activeTab));
        setTimeout(() => {
          if (activeTab === 'locate') renderLocateCanvas();
          if (activeTab === 'map') renderMapCanvas();
          if (activeTab === 'track') renderTrackCanvas();
        }, 30);
      });
    });

    // Locate view switch
    document.querySelectorAll('[data-loc-view]').forEach(btn => {
      btn.addEventListener('click', () => {
        locView = btn.dataset.locView;
        document.querySelectorAll('[data-loc-view]').forEach(b => b.classList.toggle('active', b === btn));
        renderLocateCanvas();
      });
    });

    // Populate offline sample scans
    const selSample = $('selSampleScan');
    PRESET_DATA.sampleScans.forEach((s, i) => {
      const opt = document.createElement('option');
      opt.value = String(i);
      opt.textContent = `${s.label} · ${Object.keys(s.scan).length} AP`;
      selSample.appendChild(opt);
    });

    $('btnRunSample').addEventListener('click', () => {
      const idx = parseInt(selSample.value, 10) || 0;
      const sample = PRESET_DATA.sampleScans[idx];
      const res = localizeScan(sample.scan, $('selAlgo').value, $('selClamp').value === 'on');
      displayLocResult(res, { id: sample.true_id, floor: sample.true_floor, x: sample.true_x, y: sample.true_y });
    });

    $('btnLiveLocate').addEventListener('click', async () => {
      const guardErr = checkGuardrails();
      if (guardErr) { showToast(guardErr); return; }
      if (!hasAndroid) {
        showToast('浏览器模式：已自动用当前离线样本演示定位');
        $('btnRunSample').click();
        return;
      }
      const btn = $('btnLiveLocate');
      btn.disabled = true;
      btn.textContent = '📡 正在扫描周围 WiFi...';
      try {
        const scan = await scanWifiOnce();
        const res = localizeScan(scan.dict, $('selAlgo').value, $('selClamp').value === 'on');
        displayLocResult(res, null);
        if (scan.throttled) showToast('提示：系统触发了 WiFi 扫描节流，请在开发者选项关闭');
      } catch (e) {
        showToast('扫描失败：' + e.message);
      } finally {
        btn.disabled = false;
        btn.textContent = '📡 现场扫描 WiFi 并定位';
      }
    });

    $('inpLocCsv').addEventListener('change', (ev) => {
      const file = ev.target.files[0];
      if (!file) return;
      const reader = new FileReader();
      reader.onload = () => {
        const rounds = parseNetworkSurveyCsv(String(reader.result || ''));
        if (rounds.length === 0) { showToast('未在 CSV 中解析到有效 WiFi 数据'); return; }
        // Average all rounds in file for robust single-point test
        const avg = {}, cnt = {};
        for (const r of rounds) {
          for (const [k, v] of Object.entries(r)) {
            avg[k] = (avg[k] || 0) + v; cnt[k] = (cnt[k] || 0) + 1;
          }
        }
        for (const k of Object.keys(avg)) avg[k] /= cnt[k];
        const res = localizeScan(avg, $('selAlgo').value, $('selClamp').value === 'on');
        displayLocResult(res, null);
        showToast(`已解析 ${rounds.length} 轮扫描并完成定位`);
      };
      reader.readAsText(file);
      ev.target.value = '';
    });

    // Map floor switch
    document.querySelectorAll('[data-map-floor]').forEach(btn => {
      btn.addEventListener('click', () => {
        mapFloor = btn.dataset.mapFloor;
        document.querySelectorAll('[data-map-floor]').forEach(b => b.classList.toggle('active', b === btn));
        selectedRpId = null;
        refreshRpList();
        renderMapCanvas();
      });
    });

    // Tap on Map Canvas to select or create RP
    $('mapCanvas').addEventListener('click', (ev) => {
      const canvas = $('mapCanvas');
      const rect = canvas.getBoundingClientRect();
      const px = ev.clientX - rect.left;
      const py = ev.clientY - rect.top;
      const tf = getTransform(canvas, mapFloor);

      // Check if clicking near an existing RP
      let nearest = null, bestD = 22;
      for (const rp of mapPkg.rps) {
        if (rp.floor !== mapFloor) continue;
        const [rx, ry] = tf.toPx(rp.x, rp.y);
        const d = Math.hypot(rx - px, ry - py);
        if (d < bestD) { bestD = d; nearest = rp; }
      }
      if (nearest) {
        selectRp(nearest.id);
        return;
      }

      // Create a new RP at tapped world coordinate
      const [wx, wy] = tf.toWorld(px, py);
      const [cx, cy] = clampMap(mapFloor, wx, wy);
      const newId = nextRpId(mapFloor);
      const newRp = {
        id: newId, floor: mapFloor,
        x: Math.round(cx * 100) / 100,
        y: Math.round(cy * 100) / 100,
        z: mapFloor === '5F' ? 3.0 : mapFloor === 'stairs' ? 1.5 : 0.0,
        rounds: 0, fp: {}, std: {}
      };
      mapPkg.rps.push(newRp);
      savePackage();
      selectRp(newId);
      showToast(`已在 ${mapFloor} 添加新点 ${newId}，请采集或导入指纹`);
    });

    $('btnSaveRpMeta').addEventListener('click', () => {
      const rp = mapPkg.rps.find(r => r.id === selectedRpId);
      if (!rp) { showToast('请先在图上或列表中选中一个参考点'); return; }
      rp.id = $('inpRpId').value.trim() || rp.id;
      rp.floor = $('inpRpFloor').value;
      rp.x = parseFloat($('inpRpX').value) || rp.x;
      rp.y = parseFloat($('inpRpY').value) || rp.y;
      rp.z = parseFloat($('inpRpZ').value) || 0;
      selectedRpId = rp.id;
      savePackage();
      renderMapCanvas();
      showToast(`已更新参考点 ${rp.id}`);
    });

    $('btnDeleteRp').addEventListener('click', () => {
      if (!selectedRpId) { showToast('请先选中要删除的参考点'); return; }
      mapPkg.rps = mapPkg.rps.filter(r => r.id !== selectedRpId);
      selectedRpId = null;
      rebuildCoreAps();
      savePackage();
      renderMapCanvas();
      showToast('已删除参考点');
    });

    $('btnLiveCollect').addEventListener('click', async () => {
      if (isCollecting) return;
      const rp = mapPkg.rps.find(r => r.id === selectedRpId);
      if (!rp) { showToast('请先点击地图添加或选中一个参考点'); return; }
      if (!hasAndroid) { showToast('浏览器无法直接扫 WiFi，请点击「导入 CSV 绑定指纹」或在安卓 APK 中使用'); return; }

      const totalRounds = Math.max(1, Math.min(30, parseInt($('inpCollectRounds').value, 10) || 5));
      isCollecting = true;
      const prog = $('collectProgress');
      prog.classList.remove('hidden');
      const collected = [];
      try {
        for (let i = 1; i <= totalRounds; i++) {
          prog.textContent = `正在为 ${rp.id} 现场扫描第 ${i} / ${totalRounds} 轮...`;
          const scan = await scanWifiOnce();
          collected.push(scan.dict);
          prog.textContent = `已完成 ${i} / ${totalRounds} 轮（本轮扫到 ${scan.rawCount} 个 AP）`;
          if (i < totalRounds) await new Promise(r => setTimeout(r, 2500));
        }
        mergeRoundsIntoRp(rp, collected);
        showToast(`${rp.id} 建库完成（${collected.length} 轮）`);
      } catch (e) {
        showToast('采集失败：' + e.message);
      } finally {
        isCollecting = false;
        setTimeout(() => prog.classList.add('hidden'), 3000);
        renderMapCanvas();
      }
    });

    $('inpMapCsv').addEventListener('change', (ev) => {
      const file = ev.target.files[0];
      if (!file) return;
      const rp = mapPkg.rps.find(r => r.id === selectedRpId);
      if (!rp) { showToast('请先选中一个参考点再导入 CSV'); ev.target.value = ''; return; }
      const reader = new FileReader();
      reader.onload = () => {
        const rounds = parseNetworkSurveyCsv(String(reader.result || ''));
        if (rounds.length === 0) { showToast('CSV 中未解析到有效 WiFi 数据'); return; }
        mergeRoundsIntoRp(rp, rounds);
        showToast(`已将 ${rounds.length} 轮指纹绑定到 ${rp.id}`);
        renderMapCanvas();
      };
      reader.readAsText(file);
      ev.target.value = '';
    });

    // Track mode switch
    document.querySelectorAll('[data-trk-mode]').forEach(btn => {
      btn.addEventListener('click', () => {
        trkMode = btn.dataset.trkMode;
        document.querySelectorAll('[data-trk-mode]').forEach(b => b.classList.toggle('active', b === btn));
        $('trkLivePanel').classList.toggle('hidden', trkMode !== 'live');
        $('trkReplayPanel').classList.toggle('hidden', trkMode !== 'replay');
        if (trkMode === 'replay') {
          const total = PRESET_DATA.t01Replay.track_map.length;
          $('rngReplay').max = String(total - 1);
          if (replayIdx === 0) { replayIdx = total - 1; $('rngReplay').value = String(replayIdx); }
        }
        renderTrackCanvas();
      });
    });

    document.querySelectorAll('[data-trk-view]').forEach(btn => {
      btn.addEventListener('click', () => {
        trkView = btn.dataset.trkView;
        document.querySelectorAll('[data-trk-view]').forEach(b => b.classList.toggle('active', b === btn));
        renderTrackCanvas();
      });
    });

    $('btnStartLiveTrk').addEventListener('click', startLiveTracking);
    $('btnStopLiveTrk').addEventListener('click', stopLiveTracking);
    $('selLiveTrkLayer').addEventListener('change', renderTrackCanvas);
    $('selLiveClamp').addEventListener('change', () => {
      if (!liveRunning && liveWifiFixes.length >= 3 && liveImuRaw.length >= 25) {
        liveFusedPoints = runProcrustesFusion($('selLiveClamp').value === 'on');
      }
      renderTrackCanvas();
    });
    $('btnClearLiveTrk').addEventListener('click', () => {
      if (liveRunning) stopLiveTracking();
      livePoints = []; liveFusedPoints = []; liveWifiFixes = []; liveImuRaw = [];
      liveFreshCnt = 0; liveCacheCnt = 0; liveSteps = 0; livePos = null;
      $('trkLiveState').textContent = '待机';
      $('trkLiveState').className = 'badge';
      updateLiveTelemetryUI(); renderTrackCanvas();
      showToast('已清空现场轨迹');
    });
    $('btnExportLiveTrk').addEventListener('click', () => {
      const src = ($('selLiveTrkLayer').value === 'fused' && liveFusedPoints.length > 0) ? liveFusedPoints : livePoints;
      if (src.length === 0) { showToast('暂无轨迹可导出'); return; }
      const header = 't_sec,floor,x,y,z\n';
      const rows = src.map(p => `${p.t.toFixed(2)},${p.floor},${p.x.toFixed(3)},${p.y.toFixed(3)},${p.z.toFixed(2)}`).join('\n');
      exportTextFile('live_trajectory.csv', header + rows, 'text/csv');
    });

    // Replay controls
    $('btnReplayPlay').addEventListener('click', () => {
      const total = PRESET_DATA.t01Replay.track_map.length;
      if (replayPlaying) {
        replayPlaying = false;
        cancelAnimationFrame(replayRaf);
        $('btnReplayPlay').textContent = '▶ 继续播放';
      } else {
        if (replayIdx >= total - 1) replayIdx = 0;
        replayPlaying = true;
        replayLastFrame = 0;
        $('btnReplayPlay').textContent = '⏸ 暂停回放';
        replayRaf = requestAnimationFrame(stepReplay);
      }
    });
    $('btnReplayReset').addEventListener('click', () => {
      replayPlaying = false; cancelAnimationFrame(replayRaf);
      replayIdx = 0; $('rngReplay').value = '0';
      $('btnReplayPlay').textContent = '▶ 播放回放';
      renderTrackCanvas();
    });
    $('rngReplay').addEventListener('input', (ev) => {
      replayIdx = parseInt(ev.target.value, 10) || 0;
      renderTrackCanvas();
    });
    $('selReplayVer').addEventListener('change', () => {
      $('replayErrBadge').textContent = $('selReplayVer').value === 'map' ? '3D均差 0.75 m' : '3D均差 0.79 m';
      renderTrackCanvas();
    });
    $('selReplayGt').addEventListener('change', renderTrackCanvas);

    // Map Package management
    $('btnExportPkg').addEventListener('click', () => {
      exportTextFile(`${mapPkg.id || 'map_package'}.json`, JSON.stringify(mapPkg, null, 2));
    });
    $('inpImportPkg').addEventListener('change', (ev) => {
      const file = ev.target.files[0];
      if (!file) return;
      const reader = new FileReader();
      reader.onload = () => {
        try {
          const parsed = JSON.parse(String(reader.result || ''));
          if (!parsed.geometry || !Array.isArray(parsed.rps)) throw new Error('格式不符合地图包规范');
          mapPkg = parsed;
          rebuildCoreAps();
          savePackage();
          renderLocateCanvas();
          showToast('已导入地图包：' + (mapPkg.name || '自定义'));
        } catch (e) {
          showToast('导入失败：' + e.message);
        }
      };
      reader.readAsText(file);
      ev.target.value = '';
    });
    $('btnNewBlankPkg').addEventListener('click', () => {
      mapPkg = deepClone(PRESET_DATA.defaultMapPackage);
      mapPkg.id = 'custom-416-' + Date.now().toString().slice(-4);
      mapPkg.name = '新建空白 416 地图包';
      mapPkg.rps = [];
      mapPkg.aps = [];
      selectedRpId = null;
      savePackage();
      renderLocateCanvas();
      showToast('已切换到空白地图包（可前往「建图」现场采集）');
    });
    $('btnResetPresetPkg').addEventListener('click', () => {
      mapPkg = deepClone(PRESET_DATA.defaultMapPackage);
      selectedRpId = null;
      savePackage();
      renderLocateCanvas();
      showToast('已恢复预置李文正楼 416（25点）指纹库');
    });

    window.addEventListener('resize', () => {
      if (activeTab === 'locate') renderLocateCanvas();
      if (activeTab === 'map') renderMapCanvas();
      if (activeTab === 'track') renderTrackCanvas();
    });
  }

  // ---- Boot ----
  initEvents();
  updateHeaderAndPkgUI();
  updateDiagUI();
  renderLocateCanvas();
})();
