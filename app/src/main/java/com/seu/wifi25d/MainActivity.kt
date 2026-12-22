package com.seu.wifi25d

import android.Manifest
import android.annotation.SuppressLint
import android.app.Activity
import android.content.BroadcastReceiver
import android.content.Context
import android.content.Intent
import android.content.IntentFilter
import android.content.pm.PackageManager
import android.hardware.Sensor
import android.hardware.SensorEvent
import android.hardware.SensorEventListener
import android.hardware.SensorManager
import android.net.Uri
import android.net.wifi.WifiManager
import android.os.Bundle
import android.os.Environment
import android.os.Handler
import android.os.Looper
import android.webkit.JavascriptInterface
import android.webkit.ValueCallback
import android.webkit.WebChromeClient
import android.webkit.WebSettings
import android.webkit.WebView
import android.webkit.WebViewClient
import androidx.activity.result.contract.ActivityResultContracts
import androidx.appcompat.app.AppCompatActivity
import androidx.core.app.ActivityCompat
import androidx.core.content.ContextCompat
import org.json.JSONArray
import org.json.JSONObject
import java.io.File
import java.util.concurrent.CopyOnWriteArrayList

class MainActivity : AppCompatActivity(), SensorEventListener {

    private lateinit var webView: WebView
    private lateinit var wifiManager: WifiManager
    private lateinit var sensorManager: SensorManager
    private var accSensor: Sensor? = null
    private var gyroSensor: Sensor? = null

    private val mainHandler = Handler(Looper.getMainLooper())
    private var waitingWifiScan = false
    private var wifiTimeoutRunnable: Runnable? = null

    // IMU streaming buffer
    private var imuActive = false
    private var lastAx = 0f
    private var lastAy = 0f
    private var lastAz = 9.81f
    private var lastGx = 0f
    private var lastGy = 0f
    private var lastGz = 0f
    private val imuBuffer = CopyOnWriteArrayList<JSONObject>()
    private var imuFlushRunnable: Runnable? = null

    // File chooser support for <input type="file">
    private var filePathCallback: ValueCallback<Array<Uri>>? = null
    private val fileChooserLauncher = registerForActivityResult(
        ActivityResultContracts.StartActivityForResult()
    ) { result ->
        val cb = filePathCallback
        filePathCallback = null
        if (cb == null) return@registerForActivityResult
        if (result.resultCode == Activity.RESULT_OK && result.data != null) {
            val uri = result.data?.data
            cb.onReceiveValue(if (uri != null) arrayOf(uri) else null)
        } else {
            cb.onReceiveValue(null)
        }
    }

    private val wifiReceiver = object : BroadcastReceiver() {
        override fun onReceive(context: Context?, intent: Intent?) {
            if (!waitingWifiScan) return
            val updated = intent?.getBooleanExtra(WifiManager.EXTRA_RESULTS_UPDATED, false) ?: false
            deliverWifiResults(throttled = !updated)
        }
    }

    @SuppressLint("SetJavaScriptEnabled")
    override fun onCreate(savedInstanceState: Bundle?) {
        super.onCreate(savedInstanceState)

        wifiManager = applicationContext.getSystemService(Context.WIFI_SERVICE) as WifiManager
        sensorManager = getSystemService(Context.SENSOR_SERVICE) as SensorManager
        accSensor = sensorManager.getDefaultSensor(Sensor.TYPE_ACCELEROMETER)
        gyroSensor = sensorManager.getDefaultSensor(Sensor.TYPE_GYROSCOPE)

        webView = WebView(this)
        setContentView(webView)

        val settings = webView.settings
        settings.javaScriptEnabled = true
        settings.domStorageEnabled = true
        settings.allowFileAccess = true
        settings.cacheMode = WebSettings.LOAD_DEFAULT

        webView.webViewClient = WebViewClient()
        webView.webChromeClient = object : WebChromeClient() {
            override fun onShowFileChooser(
                webView: WebView?,
                filePathCallback: ValueCallback<Array<Uri>>?,
                fileChooserParams: FileChooserParams?
            ): Boolean {
                this@MainActivity.filePathCallback?.onReceiveValue(null)
                this@MainActivity.filePathCallback = filePathCallback
                return try {
                    val intent = fileChooserParams?.createIntent()
                        ?: Intent(Intent.ACTION_GET_CONTENT).apply { type = "*/*" }
                    fileChooserLauncher.launch(intent)
                    true
                } catch (e: Exception) {
                    this@MainActivity.filePathCallback = null
                    false
                }
            }
        }

        webView.addJavascriptInterface(JsBridge(), "AndroidBridge")
        ContextCompat.registerReceiver(
            this,
            wifiReceiver,
            IntentFilter(WifiManager.SCAN_RESULTS_AVAILABLE_ACTION),
            ContextCompat.RECEIVER_EXPORTED
        )

        requestPermissionsIfNeeded()
        webView.loadUrl("file:///android_asset/index.html")
    }

    private fun hasLocationPermission(): Boolean {
        return ContextCompat.checkSelfPermission(
            this, Manifest.permission.ACCESS_FINE_LOCATION
        ) == PackageManager.PERMISSION_GRANTED
    }

    private fun requestPermissionsIfNeeded() {
        if (!hasLocationPermission()) {
            ActivityCompat.requestPermissions(
                this,
                arrayOf(
                    Manifest.permission.ACCESS_FINE_LOCATION,
                    Manifest.permission.ACCESS_COARSE_LOCATION
                ),
                1001
            )
        }
    }

    @SuppressLint("MissingPermission")
    private fun deliverWifiResults(throttled: Boolean) {
        waitingWifiScan = false
        wifiTimeoutRunnable?.let { mainHandler.removeCallbacks(it) }
        val payload = JSONObject()
        try {
            if (!hasLocationPermission()) {
                payload.put("error", "未授予精确定位权限，无法读取 WiFi 扫描结果。")
            } else {
                val arr = JSONArray()
                val results = wifiManager.scanResults ?: emptyList()
                for (sr in results) {
                    val o = JSONObject()
                    o.put("bssid", sr.BSSID ?: "")
                    o.put("ssid", sr.SSID ?: "")
                    o.put("rssi", sr.level)
                    o.put("freq", sr.frequency)
                    arr.put(o)
                }
                payload.put("aps", arr)
                payload.put("throttled", throttled)
            }
        } catch (e: Exception) {
            payload.put("error", e.message ?: "WiFi 读取异常")
        }

        val jsArg = JSONObject.quote(payload.toString())
        mainHandler.post {
            webView.evaluateJavascript("window.__onWifiScanResult && window.__onWifiScanResult($jsArg);", null)
        }
    }

    private fun startImuStream() {
        if (imuActive) return
        imuActive = true
        imuBuffer.clear()
        accSensor?.let { sensorManager.registerListener(this, it, SensorManager.SENSOR_DELAY_GAME) }
        gyroSensor?.let { sensorManager.registerListener(this, it, SensorManager.SENSOR_DELAY_GAME) }

        val task = object : Runnable {
            override fun run() {
                if (!imuActive) return
                if (imuBuffer.isNotEmpty()) {
                    val arr = JSONArray()
                    val snap = ArrayList(imuBuffer)
                    imuBuffer.clear()
                    for (item in snap) arr.put(item)
                    val jsArg = JSONObject.quote(arr.toString())
                    webView.evaluateJavascript("window.__onImuBatch && window.__onImuBatch($jsArg);", null)
                }
                mainHandler.postDelayed(this, 160)
            }
        }
        imuFlushRunnable = task
        mainHandler.postDelayed(task, 160)
    }

    private fun stopImuStream() {
        imuActive = false
        sensorManager.unregisterListener(this)
        imuFlushRunnable?.let { mainHandler.removeCallbacks(it) }
        imuBuffer.clear()
    }

    override fun onSensorChanged(event: SensorEvent?) {
        if (!imuActive || event == null) return
        when (event.sensor.type) {
            Sensor.TYPE_ACCELEROMETER -> {
                lastAx = event.values[0]
                lastAy = event.values[1]
                lastAz = event.values[2]
                val obj = JSONObject()
                obj.put("t", System.currentTimeMillis())
                obj.put("ax", lastAx.toDouble())
                obj.put("ay", lastAy.toDouble())
                obj.put("az", lastAz.toDouble())
                obj.put("gx", lastGx.toDouble())
                obj.put("gy", lastGy.toDouble())
                obj.put("gz", lastGz.toDouble())
                imuBuffer.add(obj)
            }
            Sensor.TYPE_GYROSCOPE -> {
                lastGx = event.values[0]
                lastGy = event.values[1]
                lastGz = event.values[2]
            }
        }
    }

    override fun onAccuracyChanged(sensor: Sensor?, accuracy: Int) {}

    override fun onDestroy() {
        super.onDestroy()
        stopImuStream()
        try { unregisterReceiver(wifiReceiver) } catch (_: Exception) {}
    }

    inner class JsBridge {
        @JavascriptInterface
        fun getStatus(): String {
            val o = JSONObject()
            o.put("hasLocationPerm", hasLocationPermission())
            o.put("wifiEnabled", wifiManager.isWifiEnabled)
            o.put("hasAcc", accSensor != null)
            o.put("hasGyro", gyroSensor != null)
            return o.toString()
        }

        @JavascriptInterface
        fun scanWifi() {
            mainHandler.post {
                if (!hasLocationPermission()) {
                    requestPermissionsIfNeeded()
                    deliverWifiResults(throttled = false)
                    return@post
                }
                waitingWifiScan = true
                @Suppress("DEPRECATION")
                val started = try { wifiManager.startScan() } catch (_: Exception) { false }
                if (!started) {
                    deliverWifiResults(throttled = true)
                    return@post
                }
                val timeout = Runnable {
                    if (waitingWifiScan) deliverWifiResults(throttled = false)
                }
                wifiTimeoutRunnable = timeout
                mainHandler.postDelayed(timeout, 4500)
            }
        }

        @JavascriptInterface
        fun startImu() {
            mainHandler.post { startImuStream() }
        }

        @JavascriptInterface
        fun stopImu() {
            mainHandler.post { stopImuStream() }
        }

        @JavascriptInterface
        fun saveTextFile(filename: String, content: String): String {
            val dir = getExternalFilesDir(Environment.DIRECTORY_DOWNLOADS) ?: filesDir
            val safeName = filename.replace(Regex("[^a-zA-Z0-9._-]"), "_")
            val file = File(dir, safeName)
            file.writeText(content, Charsets.UTF_8)
            return file.absolutePath
        }
    }
}
