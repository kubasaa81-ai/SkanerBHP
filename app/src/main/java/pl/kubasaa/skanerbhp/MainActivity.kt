package pl.kubasaa.skanerbhp

import android.Manifest
import android.content.ContentValues
import android.provider.CalendarContract
import android.content.Intent
import android.content.pm.PackageManager
import android.graphics.Color
import android.graphics.Typeface
import android.graphics.drawable.GradientDrawable
import android.media.AudioManager
import android.media.ToneGenerator
import android.net.ConnectivityManager
import android.net.NetworkCapabilities
import android.net.Uri
import android.os.Build
import android.os.Bundle
import android.telephony.SmsManager
import android.os.Handler
import android.os.Looper
import android.os.SystemClock
import android.text.InputType
import android.util.TypedValue
import android.view.Gravity
import android.view.HapticFeedbackConstants
import android.view.View
import android.view.WindowManager
import android.app.AlertDialog
import android.widget.AdapterView
import android.widget.ArrayAdapter
import android.widget.Button
import android.widget.CheckBox
import android.widget.Spinner
import android.widget.EditText
import android.widget.LinearLayout
import android.widget.ScrollView
import android.widget.TextView
import android.widget.Toast
import androidx.activity.addCallback
import androidx.activity.result.contract.ActivityResultContracts
import androidx.appcompat.app.AppCompatActivity
import androidx.camera.core.Camera
import androidx.camera.core.CameraSelector
import androidx.camera.core.ExperimentalGetImage
import androidx.camera.core.ImageAnalysis
import android.graphics.Bitmap
import android.graphics.BitmapFactory
import android.graphics.Matrix
import android.media.ExifInterface
import android.text.Editable
import android.text.TextWatcher
import android.widget.HorizontalScrollView
import android.widget.ImageView
import android.widget.ListView
import androidx.activity.result.PickVisualMediaRequest
import java.io.File
import java.io.FileOutputStream
import androidx.camera.core.ImageProxy
import androidx.camera.core.Preview
import androidx.camera.lifecycle.ProcessCameraProvider
import androidx.camera.view.PreviewView
import androidx.core.content.ContextCompat
import androidx.core.content.FileProvider
import com.google.mlkit.vision.barcode.BarcodeScanner
import com.google.mlkit.vision.barcode.BarcodeScannerOptions
import com.google.mlkit.vision.barcode.BarcodeScanning
import com.google.mlkit.vision.barcode.common.Barcode
import com.google.mlkit.vision.common.InputImage
import com.google.mlkit.vision.text.TextRecognition
import com.google.mlkit.vision.text.latin.TextRecognizerOptions
import java.net.Inet4Address
import java.net.NetworkInterface
import java.util.concurrent.ExecutorService
import java.util.concurrent.Executors
import kotlin.system.exitProcess

/**
 * Skaner BHP - telefon jako skaner dla Programu BHP (Excel) przez sieć firmową (GlobalProtect).
 * Ekran startowy: Odzież i ŚOI (-> Wydanie / Dostawa / Inwentura / Kody producenta) / Wypadki / Chemia / Zakończ.
 * Wydanie: komputer wysyła listę "co wydać", aparat czyta kody, komputer pobiera skany i odsyła wynik.
 * Dostawa / Inwentura / Kody: katalog z komputera (warianty, rozmiary, stany, kody producenta) -
 *   znany kod = od razu pozycja, nieznany = wybór z listy i przypisanie kodu; polecenia @DOST / @INW / @KOD.
 * Etykiety chemii: komputer wysyła spis substancji (produkt x wydział), na wydziale robisz zdjęcia etykiet
 *   produktów "do ustalenia" (czy niebezpieczny, czy karta wymagana) - komputer pobiera je do produktów
 *   (Spis substancji -> "Zdjęcia z telefonu").  Lista zostaje w telefonie, gdy na hali nie ma zasięgu.
 * Maszyny - pomiary: komputer wysyła źródła z pomiarów (stary spis) i kartotekę maszyn; na hali przypisujesz
 *   źródłu maszynę z kartoteki (nr inw. z tabliczki albo wybór z listy, kilka maszyn = rozbicie, "nie maszyna");
 *   komputer pobiera przypisania (Pomiary -> Maszyny w pomiarach -> "Połączenia z telefonu").
 * Kontrola maszyny: Program BHP wysyła kontrole w toku z pytaniami (lista kontrolna, zakres) - telefon pokazuje
 *   jedno pytanie na ekranie (TAK / NIE / NIE DOTYCZY, przy złej odpowiedzi uwagi ze słownika), odpowiedzi idą do bazy same.
 *   Z telefonu też: nowa kontrola (maszyna z kartoteki, przyczyna, data) i poprawa danych maszyny (nr wewn., rok budowy...).
 * Komisja BHP: komputer wysyła punkty z poprzedniego protokołu, telefon pokazuje je po jednym
 *   (Wykonano / Nie wykonano / W trakcie / Pomiń), komputer pobiera oceny ("Z telefonu").
 * Wypadki -> Zapomogi: na posiedzeniu komisji telefon pokazuje protokoły zapomóg czekające na komisję (nr protokołu,
 *   co się wydarzyło, skutki) - Poprzedni / Następny, decyzja Rozpatrzono / Przeniesiono idzie sama do Programu BHP.
 * Zdjęcia (wypadki): zdjęcia zrobione zwykłym aparatem wybierasz z galerii (podgląd, opis każdego) -
 *   kopie (pomniejszone) czekają w aplikacji, komputer pobiera je do protokołu oględzin
 *   (Oględziny -> "Z telefonu") i wtedy aplikacja kasuje swoje kopie.
 * Audyty (Apteczki, Chemia, P.poż i BHP, Defibrylatory AED): Program BHP (sam plik otwarty) wysyła obszary i pytania -
 *   telefon pokazuje jeden krok na ekranie (wyposażenie apteczki / dane defibrylatora / pytanie OK, +/-, NOK, NIE DOTYCZY
 *   z opisem niezgodności), audyt w toku zapisuje się po każdej odpowiedzi, zakończony idzie sam do bazy
 *   (raport do kierownika - Centrum zadań w Programie BHP).
 */
class MainActivity : AppCompatActivity(), Serwer.Obsluga {

    private val zielony = Color.rgb(46, 125, 50)
    private val czerwony = Color.rgb(198, 40, 40)
    private val pomaranczowy = Color.rgb(230, 81, 0)
    private val szary = Color.rgb(96, 125, 139)
    private val niebieski = Color.rgb(21, 101, 192)

    private lateinit var ekranStart: LinearLayout
    private lateinit var ekranWydanie: LinearLayout
    private lateinit var ekranMag: LinearLayout
    private lateinit var ekranZdj: LinearLayout
    private lateinit var ekranChem: LinearLayout
    private lateinit var ekranOdziez: LinearLayout
    private lateinit var ekranChemMenu: LinearLayout
    private lateinit var tKomputerChemMenu: TextView
    private lateinit var tTytulChem: TextView
    private lateinit var przewChem: ScrollView
    private lateinit var bRozpoznajChem: Button
    private lateinit var wPrzyciskiChem: LinearLayout
    private var trybChem = 0                                  // 0 do ustalenia, 1 bez kart, 2 zdjęcie substancji
    private lateinit var wWydzChem: LinearLayout
    private lateinit var bKartaChem: Button
    private lateinit var wGaleriaChem: LinearLayout
    // seria zdjęć: 1 substancje (wydział na końcu), 2 strony karty znanego produktu, 3 strony karty - produkt rozpozna z karty
    private var trybSerii = 0
    private class ZdjSerii(val plik: File) { @Volatile var tekst = ""; @Volatile var nazwa = ""; @Volatile var gotowe = false; var zrobione = false }
    private val seriaChem = mutableListOf<ZdjSerii>()
    private var kartaCel: Triple<Int, String, String>? = null
    private var dalejSerii: (() -> Unit)? = null                     // seria substancji: po wyborze produktu - następne zdjęcie
    private var zapisKarty: ((Triple<Int, String, String>) -> Unit)? = null   // seria karty: wybrany produkt -> zapis stron
    private var nSeriiAuto = 0
    private var nSeriiRecz = 0
    private lateinit var ekranMasz: LinearLayout
    private lateinit var tKomputerOdz: TextView
    @Volatile private var tryb = "MENU"            // MENU / WYDANIE / DOSTAWA / INWENTURA / KODY / ZDJECIA / CHEMIA
    private val naWydaniu: Boolean get() = tryb == "WYDANIE"

    // magazyn (dostawa / inwentura / kody)
    private lateinit var podgladWyd: PreviewView
    private lateinit var podgladMag: PreviewView
    private lateinit var tTytulMag: TextView
    private lateinit var tKomputerMag: TextView
    private lateinit var tPozycja: TextView
    private lateinit var tStanProg: TextView
    private lateinit var wIlosc: LinearLayout
    private lateinit var eIlosc: EditText
    private lateinit var bAkcja: Button
    private lateinit var tWynikMag: TextView
    private lateinit var historiaMag: LinearLayout
    private var wybrana: Kat? = null
    private var oknoOtwarte = false

    // katalog z komputera
    private class Kat(val w: Int, val r: Int, val asort: String, val wariant: String, val rozm: String, var stan: Int, val kody: MutableList<String>)
    private var katalog: List<Kat> = emptyList()
    @Volatile private var katWersja = "0"

    // zdjęcia (wypadki): pliki w katalogu aplikacji  zdjecia/zdj_<nr>.jpg  +  zdj_<nr>.txt (opis)
    private lateinit var tSprawaZdj: TextView
    private lateinit var tKomputerZdj: TextView
    private lateinit var bGaleria: Button
    private lateinit var tStanZdj: TextView
    private lateinit var listaZdj: LinearLayout
    private val wyborZdjec = registerForActivityResult(ActivityResultContracts.PickMultipleVisualMedia(30)) { uris ->
        if (uris.isNotEmpty()) importujZdjecia(uris)
    }
    @Volatile private var sprawaZdj = ""
    // sprawy wypadkowe z komputera (bez nazwisk - RODO): wypadki/sprawy.txt "WSL|wersja" + linie "id|opis"
    private var sprawyWyp: List<Pair<Int, String>> = emptyList()
    @Volatile private var wersjaSprawWyp = ""
    private lateinit var spSprawaZdj: Spinner
    private val aparatZdj = registerForActivityResult(ActivityResultContracts.TakePicture()) { ok ->
        val f = plikAparatu
        if (ok && f != null && f.exists()) {
            val sp = sprawaWybranaZdj()
            watekKamery.execute {
                try {
                    val bmp = wczytajObraz({ f.inputStream() }, 1600)
                    if (bmp != null) {
                        val nr = (plikiZdjec().maxOfOrNull { it.first } ?: 0) + 1
                        FileOutputStream(File(folderZdj, "zdj_$nr.jpg")).use { bmp.compress(Bitmap.CompressFormat.JPEG, 85, it) }
                        File(folderZdj, "zdj_$nr.sp").writeText(sp.toString(), Charsets.UTF_8)
                    }
                } catch (e: Exception) {
                }
                f.delete()
                runOnUiThread {
                    pokazListeZdjec()
                    AlertDialog.Builder(this)
                        .setTitle("Zapisano zdjęcie")
                        .setMessage("Opis możesz dopisać pod zdjęciem. Komputer zabierze zdjęcia sam, gdy Program BHP jest otwarty.")
                        .setPositiveButton("Następne zdjęcie") { _, _ -> zrobZdjecieWyp() }
                        .setNegativeButton("Koniec", null)
                        .show()
                }
            }
        }
    }
    private val prosbaKameraZdj = registerForActivityResult(ActivityResultContracts.RequestPermission()) { ok ->
        if (ok) zrobZdjecieWyp() else Toast.makeText(this, "Bez zgody na aparat - wybierz zdjęcia z galerii", Toast.LENGTH_LONG).show()
    }
    private val folderZdj: File by lazy { File(filesDir, "zdjecia").apply { mkdirs() } }

    // etykiety chemii: lista z komputera (chemia/lista.txt), zdjęcia chemia/ch_<nr>.jpg + ch_<nr>.txt ("id|kod|nazwa")
    private class ProdChem(val id: Int, val kod: String, val doUst: Boolean, val nazwa: String, val producent: String, val miejsce: String, val stan: String = "", val maZdj: Boolean = true, val dataKarty: String = "", val nZdj: Int = -1,
                           val ident: String = "P")       // P potwierdzona, U do ustalenia (tylko nazwa), N karta niezgodna, S karta do sprawdzenia
    private var listaChem: List<ProdChem> = emptyList()
    // inne nazwy produktów (z kart, z wydziałów, z etykiet) i UFI - z komputera ("A|id|nazwa", "U|id|UFI")
    private var aliasyChem: Map<Int, List<String>> = emptyMap()
    private var ufiChem: Map<String, Int> = emptyMap()
    @Volatile private var dataListyChem = ""
    @Volatile private var wersjaListyChem = ""
    @Volatile private var ostatnieTlo = 0L                 // ostatnie odpytanie w tle (GET /stan) - Program BHP otwarty
    private lateinit var tWynikiChem: TextView
    private var filtrChem = 0                               // 0 do ustalenia, 1 brak karty, 2 wszystkie
    private val rozpoznawanie by lazy { TextRecognition.getClient(TextRecognizerOptions.DEFAULT_OPTIONS) }
    private val folderChem: File by lazy { File(filesDir, "chemia").apply { mkdirs() } }
    private lateinit var tKomputerChem: TextView
    private lateinit var tStanChem: TextView
    private lateinit var spWydzChem: Spinner
    private lateinit var bWszystkieChem: Button
    private lateinit var listaChemWidok: LinearLayout
    private var wydzialyChem: List<String> = emptyList()
    private var wszystkieWydzChem: List<Pair<String, String>> = emptyList()     // kod, nazwa - wszystkie wydziały z komputera
    private var celZdjecia: Triple<Int, String, String>? = null      // id produktu (0 = spoza listy, -1 do przypisania, -2 rozpoznaj), kod wydziału, nazwa
    private var zProsbyChem = false                                   // zdjęcie na prośbę okna produktu w Programie BHP
    private var oknoProsbyChem: AlertDialog? = null
    private var typZdjeciaChem = "E"                                  // E etykieta, K karta charakterystyki (papier na wydziale)
    private var plikAparatu: File? = null
    private val aparatChem = registerForActivityResult(ActivityResultContracts.TakePicture()) { ok ->
        val f = plikAparatu
        val cel = celZdjecia
        if (trybSerii != 0) {
            if (ok && f != null && f.exists()) dodajDoSerii(f) else if (seriaChem.isEmpty()) trybSerii = 0 else pytajSerie()
        } else if (ok && f != null && f.exists() && cel != null && cel.first == -2) {
            rozpoznajZdjecieChem(f, cel.second)
        } else if (ok && f != null && f.exists() && cel != null) {
            zapiszZdjecieChem(cel, { f.inputStream() }, typZdjeciaChem) { f.delete() }
            if (cel.first == -1 || zProsbyChem) {
                AlertDialog.Builder(this)
                    .setTitle(if (zProsbyChem) "Zapisano: ${cel.third}" else "Zapisano zdjęcie (wydział ${cel.second})")
                    .setPositiveButton("Następne zdjęcie") { _, _ -> zrobZdjecieChem() }
                    .setNegativeButton("Koniec") { _, _ -> zProsbyChem = false; pokazListeChem(); if (tryb == "CHEMIA") ustawWydzialyChem() }
                    .show()
            }
        }
    }
    private val galeriaChem = registerForActivityResult(ActivityResultContracts.PickMultipleVisualMedia(10)) { uris ->
        val cel = celZdjecia
        if (cel != null && cel.first != -2) for (u in uris) zapiszZdjecieChem(cel, { contentResolver.openInputStream(u) }, typZdjeciaChem) {}
    }
    // seria: zdjęcia z galerii dokładane do serii (substancje / strony karty)
    private val galeriaSerii = registerForActivityResult(ActivityResultContracts.PickMultipleVisualMedia(20)) { uris ->
        if (uris.isEmpty()) {
            if (seriaChem.isEmpty()) zakonczSerie() else pytajSerie()
        } else {
            for (u in uris) {
                try {
                    val f = File(cacheDir, "seria_${System.currentTimeMillis()}_${seriaChem.size}.jpg")
                    contentResolver.openInputStream(u)?.use { we -> FileOutputStream(f).use { we.copyTo(it) } }
                    if (f.exists() && f.length() > 0) dodajDoSerii(f, false)
                } catch (e: Exception) {}
            }
            if (seriaChem.isEmpty()) {
                Toast.makeText(this, "Nie udało się wczytać zdjęć z galerii", Toast.LENGTH_LONG).show()
                zakonczSerie()
            } else pytajSerie()
        }
    }
    private val prosbaKameraChem = registerForActivityResult(ActivityResultContracts.RequestPermission()) { ok ->
        if (ok) zrobZdjecieChem() else Toast.makeText(this, "Bez zgody na aparat - wybierz zdjęcie z galerii", Toast.LENGTH_LONG).show()
    }

    // audyt AED: zdjęcie tabliczki defibrylatora / opakowania elektrod -> model, nr seryjny, data ważności
    private class OdczytAed(val model: String, val sn: String, val data: String, val pediatryczne: Boolean, val skad: String)
    private var plikAed: File? = null
    private var celAed: ((OdczytAed) -> Unit)? = null
    private val aparatAed = registerForActivityResult(ActivityResultContracts.TakePicture()) { ok ->
        val f = plikAed
        if (ok && f != null && f.exists() && f.length() > 0) odczytajZdjecieAed(f)
    }
    private val prosbaKameraAed = registerForActivityResult(ActivityResultContracts.RequestPermission()) { ok ->
        if (ok) zrobZdjecieAed() else Toast.makeText(this, "Bez zgody na aparat nie odczytam danych - wpisz ręcznie", Toast.LENGTH_LONG).show()
    }

    // maszyny - pomiary: lista z komputera maszyny/lista.txt, przypisania maszyny/powiazania.txt ("idZ|P/R/X|id,id")
    private class ZrodloM(val id: Int, val kod: String, val nazwa: String, val typ: String, val nrInw: String, val idM: Int, val opisM: String, val poza: Boolean)
    private class MaszynaK(val id: Int, val kod: String, val nrInw: String, val nrWewn: String, val nazwa: String, val typ: String, val miejsce: String)
    private var zrodlaM: List<ZrodloM> = emptyList()
    private var kartotekaM: List<MaszynaK> = emptyList()
    @Volatile private var dataListyM = ""
    @Volatile private var wersjaListyM = ""
    private val folderMasz: File by lazy { File(filesDir, "maszyny").apply { mkdirs() } }
    private lateinit var tKomputerMasz: TextView
    private lateinit var tStanMasz: TextView
    private lateinit var spWydzMasz: Spinner
    private lateinit var bTylkoMasz: Button
    private lateinit var listaMaszWidok: LinearLayout
    private var wszystkieMasz = false
    private var wydzialyMasz: List<String> = emptyList()

    // komisja BHP - ocena zaleceń z poprzedniego protokołu (jeden punkt na ekranie)
    private class PunktKom(val nr: Int, val etyk: String, val tekst: String, val stary: String)
    private var punktyKom: List<PunktKom> = emptyList()
    @Volatile private var idListyKom = ""
    private var tytulKom = ""
    private var biezacyKom = 0
    private val folderKom: File by lazy { File(filesDir, "komisja").apply { mkdirs() } }
    private lateinit var ekranKom: LinearLayout
    private lateinit var tTytulKom: TextView
    private lateinit var tLicznikKom: TextView
    private lateinit var tEtykKom: TextView
    private lateinit var tTrescKom: TextView
    private lateinit var tStatusKom: TextView
    private lateinit var przewKom: ScrollView
    private lateinit var wOcenyKom: LinearLayout
    private lateinit var wNawKom: LinearLayout

    // wypadki - podmenu i zapomogi (podgląd protokołów na posiedzeniu komisji)
    private class ProtZap(val id: Int, val nr: String, val stan: String, val sprawa: String, val data: String,
                          val rodzaj: String, val osoba: String, val dni: String) {
        val skutki = StringBuilder()
        val opis = StringBuilder()
    }
    private var protZap: List<ProtZap> = emptyList()
    @Volatile private var idListyZap = "0"
    private var tytulZap = ""
    private var biezacyZap = 0
    private val folderZap: File by lazy { File(filesDir, "zapomogi").apply { mkdirs() } }

    // wypadki - referowanie na zebraniu (dane z Programu BHP, bez nazwisk)
    private class ZdWyp(val data: String, val praca: Boolean, val flaga: String, val ciezki: Boolean, val smiertelny: Boolean,
                        val zbiorowy: Boolean, val dni: Int?, val wydzial: String, val skutek: String)
    @Volatile private var wersjaWsk = "0"
    private var stanNaWsk = ""
    private var zdWsk: List<ZdWyp> = emptyList()
    private var zatrWsk: Map<Int, Int> = emptyMap()
    private var rokWsk = 0
    private var miesWsk = 0
    private lateinit var ekranWsk: LinearLayout
    private lateinit var kontWsk: LinearLayout
    private lateinit var tMiesWsk: TextView
    private lateinit var przewWsk: ScrollView
    private val plikWsk: File by lazy { File(filesDir, "wskazniki.txt") }
    private lateinit var ekranWypMenu: LinearLayout
    private lateinit var ekranZap: LinearLayout
    private lateinit var tTytulZap: TextView
    private lateinit var tLicznikZap: TextView
    private lateinit var tNrZap: TextView
    private lateinit var tSprawaZap: TextView
    private lateinit var tOsobaZap: TextView
    private lateinit var tOpisZap: TextView
    private lateinit var tSkutkiZap: TextView
    private lateinit var tDniZap: TextView
    private lateinit var tStatusZap: TextView
    private lateinit var przewZap: ScrollView
    private lateinit var wDecZap: LinearLayout
    private lateinit var wNawZap: LinearLayout

    // kontrola maszyny - pytania z bazy po jednym na ekranie
    private class PytanieKon(val idK: Int, val czesc: String, val poz: Int, val kod: String, val prawid: String,
                             val naglowek: String, val tresc: String, val wskaz: String, val slownik: List<String>,
                             val odpPc: String, val uwagiPc: String)
    private class KontrolaKon(val id: Int, val maszyna: String, val opis: String, val pytania: MutableList<PytanieKon>, val idM: Int = 0)
    private class MaszynaKon(val id: Int, var nazwa: String, val nrInw: String, var nrWewn: String, var wydz: String, var typ: String,
                             var prod: String, var rok: String, var lokal: String, var odpow: String, var uwagi: String, val ostatnia: String)
    private var maszynyKon: List<MaszynaKon> = emptyList()
    private var przyczynyKon: List<Pair<String, String>> = emptyList()
    private var wydzialyKon: List<Pair<String, String>> = emptyList()
    private class BudowaPytKon(val idK: Int, val czesc: String, val poz: Int, val kod: String, val prawid: String,
                               val odp: String, val nagl: String) {
        val tresc = StringBuilder()
        val wskaz = StringBuilder()
        val slownik = mutableListOf<String>()
        var uwagi = ""
    }
    private class OdpKon(val sekw: String, val klucz: String, val odp: String, val uwagi: String, val wlasna: String)
    private var kontroleKon: List<KontrolaKon> = emptyList()
    @Volatile private var wersjaKon = ""
    private var aktKon: KontrolaKon? = null
    private var biezKon = 0
    private var widokKon = "lista"          // lista / pytanie / maszyny / maszyna - odświeżanie z komputera tylko listy i pytania
    private val kolorKon = Color.rgb(69, 90, 100)
    private val folderKon: File by lazy { File(filesDir, "kontrole").apply { mkdirs() } }
    private lateinit var ekranKon: LinearLayout
    private lateinit var trescKon: LinearLayout

    // start
    private lateinit var tSiec: TextView
    private lateinit var tKomputerStart: TextView
    private lateinit var bVpn: Button

    // wydanie
    private lateinit var tKomputer: TextView
    private var podgladAkt: PreviewView? = null
    private lateinit var tKod: TextView
    private lateinit var tWynik: TextView
    private lateinit var listaWidok: LinearLayout
    private lateinit var eReczny: EditText
    private lateinit var bLatarka: Button

    private val serwer = Serwer(this)
    private val handler = Handler(Looper.getMainLooper())
    private var kamera: Camera? = null
    private var dostawcaKamery: ProcessCameraProvider? = null
    private var latarka = false
    private lateinit var watekKamery: ExecutorService
    private var skaner: BarcodeScanner? = null
    private var ton: ToneGenerator? = null

    // kontakt z komputerem
    @Volatile private var ostatniKontakt = 0L
    @Volatile private var adresKomputera = ""

    // skany (komputer pobiera je przez /skany)
    private class Skan(val nr: Int, val kod: String)
    private val skany = mutableListOf<Skan>()
    private var nastepnyNr = 1
    private var sesja = System.currentTimeMillis() % 1000000      // zmienia się przy nowej liście / starcie

    // ten sam kod nie wysyła się drugi raz, dopóki nie zniknie z kadru
    private var kodWKadrze: String? = null
    private var ostatnioWidziany = 0L
    private var ostatnioWyslany = 0L
    private var ostatniWyslanyKod: String? = null

    // lista do wydania
    private class Wpis(val rozmiar: String, val wariant: Int)
    // sztuka zeskanowana: nr skanu (do wyniku z komputera), kod (do cofnięcia), ok = komputer policzył
    private class Sztuka(val wpis: Wpis, val nr: Int, val kod: String) {
        var ok = false
    }
    private class Pozycja(
        val nazwa: String, val ilosc: Int, val rozmiar: String,
        val warianty: List<String>, val wpisy: Map<String, Wpis>
    ) {
        val skany = mutableListOf<Sztuka>()
        var uwaga = false
    }
    private val lista = mutableListOf<Pozycja>()
    private var listaTekst: String? = null
    @Volatile private var maListe = false       // dla komputera: czy telefon ma listę (gdy nie - komputer ją wyśle)
    private val cofanie = ArrayDeque<Int>()      // numery skanów sztuk na liście (kolejność - do "Cofnij")

    // skan tylko po naciśnięciu SKANUJ (przytrzymanie aparatu nie dodaje kilku sztuk)
    private var uzbrojony = false
    private lateinit var bSkanuj: Button
    private lateinit var bSkanujMag: Button          // to samo w Dostawie / Inwenturze / Kodach
    private val rozbroj = Runnable { ustawSkanuj(false) }

    private val prosbaKamera = registerForActivityResult(ActivityResultContracts.RequestPermission()) { ok ->
        if (ok) uruchomKamere() else {
            tKod.text = "Brak zgody na aparat"
            tKod.setTextColor(czerwony)
        }
    }

    // SMS z komputera (np. hasło do pliku z danymi osobowymi) - zgoda pytana przy starcie aplikacji
    private val prosbaSms = registerForActivityResult(ActivityResultContracts.RequestPermission()) { ok ->
        if (!ok) Toast.makeText(this, "Bez zgody na SMS program BHP nie wyśle hasła z telefonu", Toast.LENGTH_LONG).show()
    }

    private val odswiezanie = object : Runnable {
        override fun run() {
            pokazStan()
            handler.postDelayed(this, 1500)
        }
    }

    override fun onCreate(savedInstanceState: Bundle?) {
        super.onCreate(savedInstanceState)
        window.addFlags(WindowManager.LayoutParams.FLAG_KEEP_SCREEN_ON)
        watekKamery = Executors.newSingleThreadExecutor()
        ton = try {
            ToneGenerator(AudioManager.STREAM_NOTIFICATION, 90)
        } catch (e: Exception) {
            null
        }
        zbudujStart()
        zbudujOdziez()
        zbudujWydanie()
        zbudujMagazyn()
        zbudujZdjecia()
        zbudujChemie()
        zbudujChemiaMenu()
        zbudujMaszyny()
        zbudujKomisje()
        zbudujKontrole()
        zbudujMaszynyMenu()
        zbudujWypadkiMenu()
        zbudujZapomogi()
        zbudujWskazniki()
        zbudujAudyty()
        pokazStart()
        if (ContextCompat.checkSelfPermission(this, Manifest.permission.SEND_SMS) != PackageManager.PERMISSION_GRANTED) {
            prosbaSms.launch(Manifest.permission.SEND_SMS)
        }
        val blad = serwer.start(8080)
        if (blad != null) Toast.makeText(this, "Serwer: $blad", Toast.LENGTH_LONG).show()
        onBackPressedDispatcher.addCallback(this) {
            when (tryb) {
                "MENU" -> moveTaskToBack(true)
                "INWENTURA" -> if (powrotDoWydania) wrocDoWydania() else pokazOdziez()
                "WYDANIE", "DOSTAWA", "KODY" -> pokazOdziez()
                "CHEMIA" -> pokazChemiaMenu()
                "MASZYNY" -> pokazMaszynyMenu()
                "KONTROLA" -> if (widokKon == "lista") pokazMaszynyMenu() else pokazListeKon()
                "AUDYT" -> when (widokAud) {
                    "krok", "start" -> pokazObszaryAud()
                    "podsumowanie" -> pokazKrokAud()
                    "obszary" -> pokazRodzajeAud()
                    else -> pokazStart()
                }
                "ZDJECIA", "ZAPOMOGI", "WSKAZNIKI" -> pokazWypadkiMenu()
                else -> pokazStart()
            }
        }
    }

    override fun onResume() {
        super.onResume()
        handler.post(odswiezanie)
    }

    override fun onPause() {
        super.onPause()
        handler.removeCallbacks(odswiezanie)
    }

    // ------------------------------------------------------------------
    //  WIDOKI
    // ------------------------------------------------------------------
    private fun dp(v: Int) = TypedValue.applyDimension(TypedValue.COMPLEX_UNIT_DIP, v.toFloat(), resources.displayMetrics).toInt()

    private fun przycisk(tekst: String, kolor: Int, rozmiar: Float = 15f, akcja: () -> Unit): Button {
        val b = Button(this)
        b.text = tekst
        b.isAllCaps = false
        b.setTextColor(Color.WHITE)
        b.textSize = rozmiar
        val tlo = GradientDrawable()
        tlo.cornerRadius = dp(10).toFloat()
        tlo.setColor(kolor)
        b.background = tlo
        b.setPadding(dp(10), dp(8), dp(10), dp(8))
        b.setOnClickListener { akcja() }
        return b
    }

    private fun wiersz(): LinearLayout {
        val l = LinearLayout(this)
        l.orientation = LinearLayout.HORIZONTAL
        l.gravity = Gravity.CENTER_VERTICAL
        return l
    }

    private fun lp(waga: Float, lewy: Int = 0): LinearLayout.LayoutParams {
        val p = LinearLayout.LayoutParams(0, LinearLayout.LayoutParams.WRAP_CONTENT, waga)
        p.leftMargin = dp(lewy)
        return p
    }

    // przycisk z dwiema liniami tekstu
    private fun lpWysoki(gora: Int): LinearLayout.LayoutParams {
        val p = LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, dp(96))
        p.topMargin = dp(gora)
        return p
    }

    private fun lpPelny(gora: Int): LinearLayout.LayoutParams {
        val p = LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, dp(64))
        p.topMargin = dp(gora)
        return p
    }

    private fun tekst(t: String, rozmiar: Float, kolor: Int, gruby: Boolean = false): TextView {
        val v = TextView(this)
        v.text = t
        v.textSize = rozmiar
        v.setTextColor(kolor)
        if (gruby) v.setTypeface(null, Typeface.BOLD)
        return v
    }

    private fun zbudujStart() {
        ekranStart = LinearLayout(this)
        ekranStart.orientation = LinearLayout.VERTICAL
        ekranStart.setPadding(dp(18), dp(24), dp(18), dp(18))
        ekranStart.setBackgroundColor(Color.rgb(245, 248, 252))

        ekranStart.addView(tekst("Skaner BHP", 30f, Color.rgb(0, 105, 92), true))
        ekranStart.addView(tekst("Program BHP - odzież i ŚOI, wypadki, chemia, maszyny, audyty", 15f, szary))

        tSiec = tekst("", 15f, szary, true)
        tSiec.setPadding(0, dp(16), 0, 0)
        ekranStart.addView(tSiec)
        tKomputerStart = tekst("", 14f, szary)
        tKomputerStart.setPadding(0, dp(4), 0, dp(8))
        ekranStart.addView(tKomputerStart)

        bVpn = przycisk("Włącz GlobalProtect", niebieski, 17f) { otworzGlobalProtect() }
        ekranStart.addView(bVpn, lpPelny(4))

        ekranStart.addView(przycisk("Odzież i ŚOI", Color.rgb(46, 125, 50), 24f) { pokazOdziez() }, lpPelny(18))
        ekranStart.addView(przycisk("Wypadki", Color.rgb(198, 40, 40), 22f) { pokazWypadkiMenu() }, lpPelny(12))
        ekranStart.addView(przycisk("Chemia", Color.rgb(106, 27, 154), 22f) { pokazChemiaMenu() }, lpPelny(12))
        ekranStart.addView(przycisk("Maszyny", Color.rgb(69, 90, 100), 22f) { pokazMaszynyMenu() }, lpPelny(12))
        ekranStart.addView(przycisk("Komisja BHP - zalecenia", Color.rgb(173, 20, 87), 22f) { pokazKomisje() }, lpPelny(12))
        ekranStart.addView(przycisk("Audyty", Color.rgb(230, 81, 0), 22f) { pokazAudyty() }, lpPelny(12))

        val odstep = View(this)
        ekranStart.addView(odstep, LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, 0, 1f))
        ekranStart.addView(przycisk("Zakończ", czerwony, 20f) { zakoncz() }, lpPelny(12))
    }

    // podmenu: Odzież i ŚOI
    private fun zbudujOdziez() {
        ekranOdziez = LinearLayout(this)
        ekranOdziez.orientation = LinearLayout.VERTICAL
        ekranOdziez.setPadding(dp(18), dp(18), dp(18), dp(18))
        ekranOdziez.setBackgroundColor(Color.rgb(245, 248, 252))
        val w1 = wiersz()
        w1.addView(przycisk("\u2190 Menu", szary) { pokazStart() })
        w1.addView(tekst("  Odzież i ŚOI", 24f, Color.rgb(46, 125, 50), true), lp(1f))
        w1.addView(przycisk("Zakończ", czerwony) { zakoncz() })
        ekranOdziez.addView(w1)
        tKomputerOdz = tekst("", 14f, szary)
        tKomputerOdz.setPadding(0, dp(10), 0, dp(4))
        ekranOdziez.addView(tKomputerOdz)
        ekranOdziez.addView(przycisk("Wydanie", Color.rgb(46, 125, 50), 22f) { pokazWydanie() }, lpPelny(14))
        ekranOdziez.addView(przycisk("Dostawa", Color.rgb(93, 64, 55), 22f) { pokazMagazyn("DOSTAWA") }, lpPelny(12))
        ekranOdziez.addView(przycisk("Inwentura", Color.rgb(2, 119, 189), 22f) { pokazMagazyn("INWENTURA") }, lpPelny(12))
        ekranOdziez.addView(przycisk("Kody producenta", Color.rgb(239, 108, 0), 20f) { pokazMagazyn("KODY") }, lpPelny(12))
    }

    private fun pokazOdziez() {
        powrotDoWydania = false
        tryb = "ODZIEZ"
        zatrzymajKamere()
        ustawSkanuj(false)
        setContentView(ekranOdziez)
        pokazStan()
    }

    private fun zbudujWydanie() {
        ekranWydanie = LinearLayout(this)
        ekranWydanie.orientation = LinearLayout.VERTICAL
        ekranWydanie.setPadding(dp(12), dp(12), dp(12), dp(12))
        ekranWydanie.setBackgroundColor(Color.rgb(245, 248, 252))

        val w1 = wiersz()
        w1.addView(przycisk("← Odzież", szary) { pokazOdziez() })
        val tyt = tekst("  Wydanie", 22f, Color.rgb(46, 125, 50), true)
        w1.addView(tyt, lp(1f))
        w1.addView(przycisk("Zakończ", czerwony) { zakoncz() })
        ekranWydanie.addView(w1)

        tKomputer = tekst("", 14f, szary, true)
        tKomputer.setPadding(0, dp(6), 0, dp(6))
        ekranWydanie.addView(tKomputer)

        podgladWyd = PreviewView(this)
        podgladWyd.scaleType = PreviewView.ScaleType.FILL_CENTER
        ekranWydanie.addView(podgladWyd, LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, 0, 1f))

        tKod = tekst("Naciśnij SKANUJ i skieruj aparat na kod", 20f, szary, true)
        tKod.gravity = Gravity.CENTER
        tKod.setPadding(0, dp(6), 0, dp(2))
        ekranWydanie.addView(tKod)

        tWynik = tekst("", 15f, szary, true)
        tWynik.gravity = Gravity.CENTER
        tWynik.setPadding(0, 0, 0, dp(4))
        ekranWydanie.addView(tWynik)

        bSkanuj = przycisk("SKANUJ", niebieski, 22f) { ustawSkanuj(!uzbrojony) }
        ekranWydanie.addView(bSkanuj, LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, dp(64)))

        val w3 = wiersz()
        w3.setPadding(0, dp(6), 0, 0)
        w3.addView(przycisk("+1 ten sam", Color.rgb(46, 125, 50)) { ponowTenSam() }, lp(1f))
        w3.addView(przycisk("Cofnij", Color.rgb(121, 85, 72)) { cofnij() }, lp(1f, 6))
        bLatarka = przycisk("Latarka", Color.rgb(96, 125, 139)) { przelaczLatarke() }
        w3.addView(bLatarka, lp(1f, 6))
        ekranWydanie.addView(w3)

        val przew = ScrollView(this)
        listaWidok = LinearLayout(this)
        listaWidok.orientation = LinearLayout.VERTICAL
        listaWidok.setPadding(0, dp(6), 0, dp(6))
        przew.addView(listaWidok)
        ekranWydanie.addView(przew, LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, 0, 1f))

        val w4 = wiersz()
        eReczny = EditText(this)
        eReczny.hint = "kod ręcznie"
        eReczny.inputType = InputType.TYPE_CLASS_NUMBER
        w4.addView(eReczny, lp(1f))
        w4.addView(przycisk("Wyślij", Color.rgb(106, 27, 154)) { wyslijRecznie() }, lp(0.5f, 6))
        ekranWydanie.addView(w4)
        pokazListe()
    }

    private fun pokazStart() {
        tryb = "MENU"
        zatrzymajKamere()
        setContentView(ekranStart)
        pokazStan()
    }

    private fun pokazWydanie() {
        zatrzymajKamere()
        tryb = "WYDANIE"
        podgladAkt = podgladWyd
        setContentView(ekranWydanie)
        wlaczKamere()
        pokazStan()
    }

    private fun wlaczKamere() {
        if (ContextCompat.checkSelfPermission(this, Manifest.permission.CAMERA) == PackageManager.PERMISSION_GRANTED) {
            uruchomKamere()
        } else {
            prosbaKamera.launch(Manifest.permission.CAMERA)
        }
    }

    // ------------------------------------------------------------------
    //  SIEĆ / VPN / KOMPUTER
    // ------------------------------------------------------------------
    private fun vpnWlaczony(): Boolean {
        return try {
            val cm = getSystemService(ConnectivityManager::class.java)
            cm.allNetworks.any { n -> cm.getNetworkCapabilities(n)?.hasTransport(NetworkCapabilities.TRANSPORT_VPN) == true }
        } catch (e: Exception) {
            false
        }
    }

    private fun adresTelefonu(): String {
        var wynik = ""
        try {
            for (ni in NetworkInterface.getNetworkInterfaces()) {
                if (!ni.isUp || ni.isLoopback) continue
                for (a in ni.inetAddresses) {
                    if (a is Inet4Address && !a.isLoopbackAddress) {
                        val ip = a.hostAddress ?: continue
                        if (ni.name.startsWith("tun") || ni.name.startsWith("ppp") || wynik.isEmpty()) wynik = ip
                    }
                }
            }
        } catch (e: Exception) {
        }
        return wynik
    }

    private fun komputerWidziany(): Boolean = ostatniKontakt > 0 && SystemClock.elapsedRealtime() - ostatniKontakt < 5000
    // Program BHP otwarty na komputerze (odpytuje w tle co kilkanaście sekund)
    private fun tloWidziane(): Boolean = ostatnieTlo > 0 && SystemClock.elapsedRealtime() - ostatnieTlo < 75000

    private fun pokazStan() {
        val vpn = vpnWlaczony()
        val ip = adresTelefonu()
        if (vpn) {
            tSiec.text = "✔ GlobalProtect włączony   (telefon: $ip)"
            tSiec.setTextColor(zielony)
            bVpn.visibility = View.GONE
        } else {
            tSiec.text = "GlobalProtect wyłączony - włącz, żeby komputer widział telefon"
            tSiec.setTextColor(czerwony)
            bVpn.visibility = View.VISIBLE
        }
        val k = if (komputerWidziany()) {
            "✔ Komputer połączony ($adresKomputera)"
        } else if (ostatniKontakt > 0) {
            "Komputer nie odpytuje - w Programie BHP otwórz Wydanie"
        } else {
            "Komputer jeszcze się nie połączył - Wydanie -> \"Lista na telefon\""
        }
        val kolor = if (komputerWidziany()) zielony else pomaranczowy
        // ekran startowy: połączenie w tle (Program BHP otwarty) też się liczy - nie tylko Wydanie odzieży
        tKomputerStart.text = when {
            komputerWidziany() -> k
            tloWidziane() -> "✔ Program BHP otwarty - komputer połączony (wymiana w tle)"
            !vpn -> "Komputer nie widzi telefonu - włącz GlobalProtect"
            else -> "Czekam na komputer - Program BHP połączy się sam w kilka sekund po otwarciu"
        }
        tKomputerStart.setTextColor(if (komputerWidziany() || tloWidziane()) zielony else pomaranczowy)
        if (::tKomputerOdz.isInitialized) {
            tKomputerOdz.text = k
            tKomputerOdz.setTextColor(kolor)
        }
        if (::tKomputer.isInitialized) {
            tKomputer.text = if (vpn) k else "GlobalProtect wyłączony - wróć do Menu i włącz"
            tKomputer.setTextColor(if (vpn) kolor else czerwony)
        }
        if (::tKomputerZdj.isInitialized) {
            tKomputerZdj.text = when {
                !vpn -> "GlobalProtect wyłączony - zdjęcia czekają w telefonie, komputer zabierze je później"
                tloWidziane() || komputerWidziany() -> "\u2714 Program BHP otwarty - zdjęcia same idą do sprawy"
                else -> "Program BHP zamknięty - zdjęcia czekają w telefonie, pójdą same po jego otwarciu"
            }
            tKomputerZdj.setTextColor(if (vpn && (tloWidziane() || komputerWidziany())) zielony else szary)
        }
        if (::tKomputerMasz.isInitialized) {
            tKomputerMasz.text = when {
                zrodlaM.isEmpty() -> "Brak listy - otwórz Program BHP na komputerze (lista przyjdzie sama)"
                !vpn -> "Lista z $dataListyM - przypisania czekają w telefonie, komputer pobierze je później"
                tloWidziane() || komputerWidziany() -> "\u2714 Program BHP otwarty - połączenia idą do bazy same  (lista z $dataListyM)"
                else -> "Lista z $dataListyM - Program BHP zamknięty: połączenia czekają, pójdą same po jego otwarciu"
            }
            tKomputerMasz.setTextColor(if (zrodlaM.isEmpty()) pomaranczowy else if (vpn && (tloWidziane() || komputerWidziany())) zielony else szary)
        }
        if (::tKomputerChemMenu.isInitialized) {
            tKomputerChemMenu.text = if (vpn && (tloWidziane() || komputerWidziany())) "\u2714 Program BHP otwarty - spis i zdjęcia wymieniają się same"
                else if (!vpn) "GlobalProtect wyłączony - zdjęcia czekają w telefonie" else "Program BHP zamknięty - zdjęcia pójdą same po jego otwarciu"
            tKomputerChemMenu.setTextColor(if (vpn && (tloWidziane() || komputerWidziany())) zielony else szary)
        }
        if (::tKomputerChem.isInitialized) {
            tKomputerChem.text = when {
                listaChem.isEmpty() && (tloWidziane() || komputerWidziany()) -> "Program BHP otwarty - spis za chwilę przyjdzie sam"
                listaChem.isEmpty() -> "Brak spisu - otwórz Program BHP na komputerze (spis przyjdzie sam)"
                !vpn -> "Spis z $dataListyChem (${listaChem.size} poz.) - zdjęcia czekają w telefonie, pójdą same po włączeniu GlobalProtect"
                tloWidziane() || komputerWidziany() -> "\u2714 Program BHP otwarty - zdjęcia idą do bazy na bieżąco  (spis z $dataListyChem)"
                else -> "Spis z $dataListyChem - Program BHP zamknięty: zdjęcia czekają, pójdą same po jego otwarciu"
            }
            tKomputerChem.setTextColor(if (listaChem.isEmpty()) pomaranczowy else if (vpn && (tloWidziane() || komputerWidziany())) zielony else szary)
        }
        if (::tKomputerMag.isInitialized) {
            tKomputerMag.text = when {
                !vpn -> "GlobalProtect wyłączony - wróć do Menu i włącz"
                katalog.isEmpty() -> "Czekam na katalog - w komputerze otwórz Magazyn odzieży"
                komputerWidziany() -> "\u2714 Komputer połączony, katalog: ${katalog.size} poz."
                else -> "Komputer nie odpytuje - w komputerze otwórz Magazyn odzieży"
            }
            tKomputerMag.setTextColor(if (vpn && komputerWidziany() && katalog.isNotEmpty()) zielony else pomaranczowy)
        }
    }

    private fun otworzGlobalProtect() {
        val i = packageManager.getLaunchIntentForPackage("com.paloaltonetworks.globalprotect")
        if (i != null) {
            startActivity(i)
        } else {
            try {
                startActivity(Intent(Intent.ACTION_VIEW, Uri.parse("market://details?id=com.paloaltonetworks.globalprotect")))
            } catch (e: Exception) {
                Toast.makeText(this, "Otwórz GlobalProtect ręcznie", Toast.LENGTH_LONG).show()
            }
        }
    }

    // --- serwer (wątki sieciowe) ---
    override fun ping(): String = "SKANER_BHP|$tryb"

    override fun komputer(adres: String) {
        ostatniKontakt = SystemClock.elapsedRealtime()
        adresKomputera = adres
    }

    override fun lista(tekst: String) {
        // "BHP1|U" = aktualizacja po zmianie w komputerze (Wniosek / Protokół, ilość, rozmiar):
        // zeskanowane sztuki i numeracja skanów zostają; zwykła lista ("BHP1") zaczyna wydanie od nowa
        val aktualizacja = tekst.substringBefore("\n").trim().endsWith("|U")
        if (!aktualizacja) synchronized(skany) {
            skany.clear()
            nastepnyNr = 1
            sesja = System.currentTimeMillis() % 1000000
        }
        runOnUiThread {
            if (tryb == "MENU") pokazWydanie()          // w Dostawie / Inwenturze lista tylko się wczytuje
            wczytajListe(tekst, aktualizacja)
        }
    }

    override fun skany(od: Int): String {
        synchronized(skany) {
            val linie = skany.filter { it.nr >= od }.joinToString("") { "\n${it.nr}|${it.kod}" }
            return "SESJA|$sesja$linie\nLISTA|" + (if (maListe) "1" else "0") + "\nKATALOG|$katWersja"
        }
    }

    override fun wynik(tekst: String) {
        // "nr|kolor|D|tekst"  (D: 1 = komputer policzył sztukę, 0 = odrzucił)  albo stare "nr|kolor|tekst"
        val p4 = tekst.split("|", limit = 4)
        val nowy = p4.size >= 4 && (p4[2] == "0" || p4[2] == "1")
        val p = if (nowy) listOf(p4[0], p4[1], p4[3]) else tekst.split("|", limit = 3)
        if (p.size < 3) return
        val nrSkanu = p[0].toIntOrNull() ?: -1
        val dodano = if (nowy) p4[2] == "1" else true
        runOnUiThread { potwierdzSztuke(nrSkanu, dodano) }
        val kolor = when (p[1]) {
            "1" -> zielony
            "2" -> czerwony
            "3" -> pomaranczowy
            else -> szary
        }
        runOnUiThread {
            val t = if (naWydaniu || !::tWynikMag.isInitialized) tWynik else tWynikMag
            t.text = "Komputer: " + p[2]
            t.setTextColor(if (p[1] == "4") czerwony else kolor)
            when (p[1]) {
                "2" -> { ton?.startTone(ToneGenerator.TONE_SUP_ERROR, 300); pokazOknoKomputera("\u2716  NIE WYDANO", p[2], Color.rgb(255, 235, 238)) }   // błąd
                "3" -> ton?.startTone(ToneGenerator.TONE_PROP_ACK, 150)           // uwaga (np. inny rozmiar niż ostatnio) - bez dźwięku błędu
                "4" -> { ton?.startTone(ToneGenerator.TONE_CDMA_ALERT_CALL_GUARD, 600)
                         val kodSk = synchronized(skany) { skany.firstOrNull { it.nr == nrSkanu }?.kod } ?: ""
                         pokazOknoKomputera("\u26A0  BRAK W MAGAZYNIE", p[2].removePrefix("BRAK W MAGAZYNIE wg programu: "),
                             Color.rgb(255, 243, 224), if (naWydaniu) kodSk else "") }
            }
        }
    }

    // błąd (kolor 2) i brak w magazynie (kolor 4) z komputera - dodatkowe okno na środku ekranu, do kliknięcia OK
    // (jedno naraz - nowe zastępuje poprzednie)
    private var oknoKomputera: AlertDialog? = null
    // kodInw niepusty: przycisk "Popraw stan (inwentura)" - ekran Inwentury z tą pozycją; lista wydania zostaje
    private fun pokazOknoKomputera(tytul: String, tekst: String, tlo: Int, kodInw: String = "") {
        if (isFinishing) return
        try { oknoKomputera?.dismiss() } catch (e: Exception) {}
        val t = TextView(this)
        t.text = tekst.removePrefix("\u2716").trim()
        t.textSize = 20f
        t.setTextColor(Color.rgb(33, 33, 33))
        t.setPadding(dp(20), dp(12), dp(20), dp(8))
        val b = AlertDialog.Builder(this)
            .setTitle(tytul)
            .setView(t)
        if (kodInw.isNotEmpty()) {
            t.text = t.text.toString().substringBefore("  Sztuka NIE") + "\n\nSztuka NIE dopisana do wydania."
            b.setPositiveButton("Popraw stan (inwentura)") { _, _ -> inwenturaZWydania(kodInw) }
            b.setNegativeButton("Zamknij", null)
        } else {
            b.setPositiveButton("OK", null)
        }
        oknoKomputera = b.show()
        try {
            oknoKomputera?.window?.decorView?.setBackgroundColor(tlo)
            oknoKomputera?.getButton(AlertDialog.BUTTON_POSITIVE)?.textSize = 20f
            oknoKomputera?.getButton(AlertDialog.BUTTON_NEGATIVE)?.textSize = 18f
        } catch (e: Exception) {}
    }

    // inwentura prosto z wydania: ta sama pozycja (wg kodu), po "Zapisz stan" powrót do wydania - lista zostaje
    private var powrotDoWydania = false
    private fun inwenturaZWydania(kod: String) {
        powrotDoWydania = true
        pokazMagazyn("INWENTURA")
        val k = znajdzWKatalogu(kod)
        if (k != null) {
            ustawWybrana(k, "Kod $kod")
            tWynikMag.text = "Policz sztuki w kartonie, wpisz ilość i \"Zapisz stan\" - potem wrócisz do wydania"
            tWynikMag.setTextColor(niebieski)
        } else {
            tWynikMag.text = if (katalog.isEmpty()) "Nie ma jeszcze katalogu - zeskanuj karton albo wybierz z listy"
                             else "Zeskanuj karton (kod $kod nie jest w katalogu telefonu) albo wybierz z listy"
            tWynikMag.setTextColor(pomaranczowy)
        }
    }

    private fun wrocDoWydania() {
        powrotDoWydania = false
        bWsteczMag.text = "\u2190 Odzież"
        pokazWydanie()
        tKod.text = "Stan poprawiony"
        tKod.setTextColor(zielony)
        tWynik.text = "Zeskanuj karton jeszcze raz"
        tWynik.setTextColor(niebieski)
    }

    override fun koniec(tekst: String) {
        runOnUiThread {
            lista.clear()
            cofanie.clear()
            listaTekst = null
            maListe = false
            pokazListe()
            tKod.text = "Wydano ✔"
            tKod.setTextColor(zielony)
            tWynik.text = if (tekst.isNotBlank()) tekst else "Wydanie zapisane w komputerze"
            tWynik.setTextColor(zielony)
            ton?.startTone(ToneGenerator.TONE_PROP_BEEP2, 300)
        }
    }

    // ------------------------------------------------------------------
    //  ZDJĘCIA (wypadki)
    // ------------------------------------------------------------------
    private fun zbudujZdjecia() {
        ekranZdj = LinearLayout(this)
        ekranZdj.orientation = LinearLayout.VERTICAL
        ekranZdj.setPadding(dp(12), dp(12), dp(12), dp(12))
        ekranZdj.setBackgroundColor(Color.rgb(245, 248, 252))

        val w1 = wiersz()
        w1.addView(przycisk("← Wypadki", szary) { pokazWypadkiMenu() })
        w1.addView(tekst("  Zdjęcia - wypadki", 22f, czerwony, true), lp(1f))
        w1.addView(przycisk("Zakończ", czerwony) { zakoncz() })
        ekranZdj.addView(w1)

        tSprawaZdj = tekst("", 15f, Color.rgb(173, 20, 87), true)
        tSprawaZdj.setPadding(0, dp(6), 0, 0)
        ekranZdj.addView(tSprawaZdj)
        tKomputerZdj = tekst("", 13f, szary)
        tKomputerZdj.setPadding(0, dp(2), 0, dp(6))
        ekranZdj.addView(tKomputerZdj)

        val ws = wiersz()
        ws.addView(tekst("Sprawa: ", 16f, szary, true))
        spSprawaZdj = Spinner(this)
        ws.addView(spSprawaZdj, lp(1f))
        ekranZdj.addView(ws)

        val wz = wiersz()
        wz.addView(przycisk("\uD83D\uDCF7  Zrób zdjęcie", czerwony, 18f) { zrobZdjecieWyp() }, lp(1f))
        bGaleria = przycisk("Z galerii", Color.rgb(121, 85, 72), 16f) {
            wyborZdjec.launch(PickVisualMediaRequest(ActivityResultContracts.PickVisualMedia.ImageOnly))
        }
        wz.addView(bGaleria, lp(0.6f, 6))
        ekranZdj.addView(wz, LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, dp(64)))
        wczytajSprawyWypZPliku()

        tStanZdj = tekst("", 15f, szary, true)
        tStanZdj.gravity = Gravity.CENTER
        tStanZdj.setPadding(0, dp(6), 0, dp(6))
        ekranZdj.addView(tStanZdj)

        val przew = ScrollView(this)
        listaZdj = LinearLayout(this)
        listaZdj.orientation = LinearLayout.VERTICAL
        przew.addView(listaZdj)
        ekranZdj.addView(przew, LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, 0, 1f))

        ekranZdj.addView(przycisk("Usuń wszystkie z aplikacji", szary) { usunWszystkieZdjecia() },
            LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, dp(52)))
        pokazListeZdjec()
    }

    private fun pokazZdjecia() {
        zatrzymajKamere()
        tryb = "ZDJECIA"
        setContentView(ekranZdj)
        tSprawaZdj.text = if (sprawaZdj.isNotBlank()) sprawaZdj else ""
        ustawSprawyWyp()
        pokazListeZdjec()
        pokazStan()
    }

    private fun plikiZdjec(): List<Pair<Int, File>> {
        val f = folderZdj.listFiles() ?: return emptyList()
        return f.filter { it.name.startsWith("zdj_") && it.name.endsWith(".jpg") }
            .mapNotNull { pl -> pl.name.removePrefix("zdj_").removeSuffix(".jpg").toIntOrNull()?.let { Pair(it, pl) } }
            .sortedBy { it.first }
    }

    private fun opisZdjecia(nr: Int): String {
        val t = File(folderZdj, "zdj_$nr.txt")
        return if (t.exists()) t.readText(Charsets.UTF_8) else ""
    }

    private fun pokazLicznikZdjec() {
        if (!::tStanZdj.isInitialized) return
        val n = plikiZdjec().size
        tStanZdj.text = if (n == 0) "Brak zdjęć - wybierz je z galerii" else "Wybrane: $n zdj. - czekają na komputer (dotknij zdjęcia = podgląd)"
        tStanZdj.setTextColor(if (n == 0) szary else pomaranczowy)
    }

    // obraz z galerii / pliku: najdłuższy bok do max px, obrót wg EXIF
    private fun wczytajObraz(otworz: () -> java.io.InputStream?, max: Int): Bitmap? {
        val o = BitmapFactory.Options()
        o.inJustDecodeBounds = true
        otworz()?.use { BitmapFactory.decodeStream(it, null, o) }
        if (o.outWidth <= 0 || o.outHeight <= 0) return null
        var sk = 1
        while (maxOf(o.outWidth, o.outHeight) / (sk * 2) >= max) sk *= 2
        val o2 = BitmapFactory.Options()
        o2.inSampleSize = sk
        var bmp = otworz()?.use { BitmapFactory.decodeStream(it, null, o2) } ?: return null
        val dl = maxOf(bmp.width, bmp.height)
        if (dl > max) {
            val k = max.toFloat() / dl
            bmp = Bitmap.createScaledBitmap(bmp, (bmp.width * k).toInt(), (bmp.height * k).toInt(), true)
        }
        val orient = try {
            otworz()?.use { ExifInterface(it).getAttributeInt(ExifInterface.TAG_ORIENTATION, ExifInterface.ORIENTATION_NORMAL) }
                ?: ExifInterface.ORIENTATION_NORMAL
        } catch (e: Exception) {
            ExifInterface.ORIENTATION_NORMAL
        }
        val obrot = when (orient) {
            ExifInterface.ORIENTATION_ROTATE_90 -> 90f
            ExifInterface.ORIENTATION_ROTATE_180 -> 180f
            ExifInterface.ORIENTATION_ROTATE_270 -> 270f
            else -> 0f
        }
        if (obrot != 0f) {
            val m = Matrix()
            m.postRotate(obrot)
            bmp = Bitmap.createBitmap(bmp, 0, 0, bmp.width, bmp.height, m, true)
        }
        return bmp
    }

    private fun importujZdjecia(uris: List<Uri>) {
        bGaleria.isEnabled = false
        tStanZdj.text = "Kopiuję zdjęcia (${uris.size}) ..."
        tStanZdj.setTextColor(niebieski)
        val spr = sprawaWybranaZdj()
        watekKamery.execute {
            var ok = 0
            for (u in uris) {
                try {
                    val bmp = wczytajObraz({ contentResolver.openInputStream(u) }, 1600) ?: continue
                    val nr = (plikiZdjec().maxOfOrNull { it.first } ?: 0) + 1
                    FileOutputStream(File(folderZdj, "zdj_$nr.jpg")).use { bmp.compress(Bitmap.CompressFormat.JPEG, 85, it) }
                    File(folderZdj, "zdj_$nr.sp").writeText(spr.toString(), Charsets.UTF_8)
                    ok++
                } catch (e: Exception) {
                }
            }
            runOnUiThread {
                bGaleria.isEnabled = true
                pokazListeZdjec()
                if (ok < uris.size) Toast.makeText(this, "Nie udało się skopiować: ${uris.size - ok}", Toast.LENGTH_LONG).show()
            }
        }
    }

    private fun pokazListeZdjec() {
        if (!::listaZdj.isInitialized) return
        listaZdj.removeAllViews()
        for ((nr, plik) in plikiZdjec()) {
            val w = wiersz()
            w.setPadding(0, dp(6), 0, dp(6))
            val iv = ImageView(this)
            iv.scaleType = ImageView.ScaleType.CENTER_CROP
            try {
                iv.setImageBitmap(wczytajObraz({ plik.inputStream() }, 300))
            } catch (e: Exception) {
            }
            iv.setOnClickListener { podgladZdjecia(plik) }
            w.addView(iv, LinearLayout.LayoutParams(dp(110), dp(110)))

            val kol = LinearLayout(this)
            kol.orientation = LinearLayout.VERTICAL
            kol.setPadding(dp(8), 0, 0, 0)
            val opis = EditText(this)
            opis.hint = "Opis zdjęcia (co widać)"
            opis.setText(opisZdjecia(nr))
            opis.textSize = 15f
            opis.minLines = 2
            opis.inputType = InputType.TYPE_CLASS_TEXT or InputType.TYPE_TEXT_FLAG_CAP_SENTENCES or InputType.TYPE_TEXT_FLAG_MULTI_LINE
            opis.addTextChangedListener(object : TextWatcher {
                override fun beforeTextChanged(a: CharSequence?, b: Int, c: Int, d: Int) {}
                override fun onTextChanged(a: CharSequence?, b: Int, c: Int, d: Int) {}
                override fun afterTextChanged(e: Editable?) {
                    try {
                        File(folderZdj, "zdj_$nr.txt").writeText(e?.toString()?.trim() ?: "", Charsets.UTF_8)
                    } catch (x: Exception) {
                    }
                }
            })
            kol.addView(opis, LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, LinearLayout.LayoutParams.WRAP_CONTENT))
            val wb = wiersz()
            wb.addView(przycisk("Podgląd", niebieski, 13f) { podgladZdjecia(plik) }, lp(1f))
            wb.addView(przycisk("Usuń", Color.rgb(121, 85, 72), 13f) {
                AlertDialog.Builder(this)
                    .setTitle("Usunąć to zdjęcie z aplikacji?")
                    .setMessage("Komputer go nie dostanie.")
                    .setPositiveButton("Usuń") { _, _ -> usunZdjecie(nr); pokazListeZdjec() }
                    .setNegativeButton("Nie", null)
                    .show()
            }, lp(1f, 6))
            kol.addView(wb)
            w.addView(kol, lp(1f))
            listaZdj.addView(w)
        }
        pokazLicznikZdjec()
    }

    private fun podgladZdjecia(plik: File) {
        val iv = ImageView(this)
        iv.adjustViewBounds = true
        iv.scaleType = ImageView.ScaleType.FIT_CENTER
        iv.setBackgroundColor(Color.BLACK)
        try {
            iv.setImageBitmap(BitmapFactory.decodeFile(plik.absolutePath))
        } catch (e: Exception) {
        }
        val d = AlertDialog.Builder(this).setView(iv).setPositiveButton("Zamknij", null).create()
        iv.setOnClickListener { d.dismiss() }
        d.show()
    }

    private fun usunZdjecie(nr: Int) {
        File(folderZdj, "zdj_$nr.jpg").delete()
        File(folderZdj, "zdj_$nr.txt").delete()
        File(folderZdj, "zdj_$nr.sp").delete()
    }

    private fun sprawaZdjecia(nr: Int): Int {
        val t = File(folderZdj, "zdj_$nr.sp")
        return if (t.exists()) t.readText(Charsets.UTF_8).trim().toIntOrNull() ?: 0 else 0
    }

    private fun sprawaWybranaZdj(): Int {
        if (!::spSprawaZdj.isInitialized) return 0
        val i = spSprawaZdj.selectedItemPosition - 1
        return if (i in sprawyWyp.indices) sprawyWyp[i].first else 0
    }

    private fun wczytajSprawyWypZPliku() {
        val f = File(folderZdj, "sprawy.txt")
        if (f.exists()) try { przetworzSprawyWyp(f.readText(Charsets.UTF_8)) } catch (e: Exception) {}
    }

    private fun przetworzSprawyWyp(tekst: String) {
        val linie = tekst.replace("\r", "").split("\n")
        if (linie.isEmpty() || !linie[0].startsWith("WSL|")) return
        sprawyWyp = linie.drop(1).mapNotNull { l ->
            val p = l.split("|", limit = 2)
            val id = p[0].trim().toIntOrNull() ?: return@mapNotNull null
            Pair(id, polskie(p.getOrElse(1) { "" }.trim()))
        }
        wersjaSprawWyp = linie[0].substringAfter("|").trim()
    }

    private fun ustawSprawyWyp() {
        if (!::spSprawaZdj.isInitialized) return
        val stary = sprawaWybranaZdj()
        val opisy = listOf("(wybiorę na komputerze)") + sprawyWyp.map { it.second }
        spSprawaZdj.adapter = ArrayAdapter(this, android.R.layout.simple_spinner_dropdown_item, opisy)
        val i = sprawyWyp.indexOfFirst { it.first == stary }
        spSprawaZdj.setSelection(if (i >= 0) i + 1 else if (sprawyWyp.size == 1) 1 else 0)
    }

    // serwer: POST /zdjecia_sprawy "WSL|wersja" + linie "id|opis"
    override fun zdjeciaSprawy(tekst: String) {
        try { File(folderZdj, "sprawy.txt").writeText(tekst, Charsets.UTF_8) } catch (e: Exception) {}
        przetworzSprawyWyp(tekst)
        runOnUiThread { ustawSprawyWyp() }
    }

    private fun zrobZdjecieWyp() {
        if (ContextCompat.checkSelfPermission(this, Manifest.permission.CAMERA) != PackageManager.PERMISSION_GRANTED) {
            prosbaKameraZdj.launch(Manifest.permission.CAMERA)
            return
        }
        try {
            val f = File(cacheDir, "aparat_wypadek.jpg")
            if (f.exists()) f.delete()
            plikAparatu = f
            aparatZdj.launch(FileProvider.getUriForFile(this, "$packageName.pliki", f))
        } catch (e: Exception) {
            Toast.makeText(this, "Nie udało się otworzyć aparatu: ${e.message}", Toast.LENGTH_LONG).show()
        }
    }

    private fun usunWszystkieZdjecia() {
        val n = plikiZdjec().size
        if (n == 0) return
        AlertDialog.Builder(this)
            .setTitle("Usunąć wszystkie zdjęcia z aplikacji ($n)?")
            .setMessage("Komputer ich już nie dostanie.")
            .setPositiveButton("Usuń") { _, _ -> plikiZdjec().forEach { usunZdjecie(it.first) }; pokazListeZdjec() }
            .setNegativeButton("Nie", null)
            .show()
    }

    // polskie litery -> ~a ~c ... (jak komputer), | i nowa linia -> spacja
    private fun naKomputer(s: String): String {
        val z = "acelnosxzACELNOSXZ"
        val na = "ąćęłńóśźżĄĆĘŁŃÓŚŹŻ"
        val b = StringBuilder()
        for (c in s) {
            val k = na.indexOf(c)
            when {
                k >= 0 -> b.append('~').append(z[k])
                c == '|' || c == '\n' || c == '\r' -> b.append(' ')
                else -> b.append(c)
            }
        }
        return b.toString()
    }

    override fun zdjecia(): String {
        val l = plikiZdjec()
        return "ZDJ|" + l.size + l.joinToString("") { "\n${it.first}|" + naKomputer(opisZdjecia(it.first)) + "|" + sprawaZdjecia(it.first) }
    }

    override fun zdjecie(nr: Int): ByteArray? {
        val f = File(folderZdj, "zdj_$nr.jpg")
        return if (f.exists()) f.readBytes() else null
    }

    override fun odebrane(tekst: String) {
        for (t in tekst.split(",")) {
            val nr = t.trim().toIntOrNull() ?: continue
            usunZdjecie(nr)
        }
        runOnUiThread {
            pokazListeZdjec()
            if (tryb == "ZDJECIA") {
                tStanZdj.text = "\u2714 Komputer zabrał zdjęcia do sprawy - " + tStanZdj.text
                ton?.startTone(ToneGenerator.TONE_PROP_BEEP2, 300)
            }
        }
    }

    // POST /sms: "numer\ntreść" (polskie litery jako ~a ...).  Numer 9 cyfr -> +48.
    // ------------------------------------------------------------------
    //  KALENDARZ: POST /kalendarz - posiedzenie komisji z Programu BHP do kalendarza Google (z przypomnieniami)
    // ------------------------------------------------------------------
    private val prosbaKalendarz = registerForActivityResult(ActivityResultContracts.RequestMultiplePermissions()) { w ->
        if (w.values.all { it }) Toast.makeText(this, "Kalendarz: zgoda jest - następne posiedzenia dopiszą się same", Toast.LENGTH_LONG).show()
    }

    private fun kalendarzGoogle(): Long {
        val proj = arrayOf(CalendarContract.Calendars._ID, CalendarContract.Calendars.ACCOUNT_TYPE,
            CalendarContract.Calendars.IS_PRIMARY, CalendarContract.Calendars.CALENDAR_ACCESS_LEVEL, CalendarContract.Calendars.VISIBLE)
        var najlepszy = -1L
        var punkty = -1
        contentResolver.query(CalendarContract.Calendars.CONTENT_URI, proj, null, null, null)?.use { c ->
            while (c.moveToNext()) {
                val dostep = c.getInt(3)
                if (dostep < CalendarContract.Calendars.CAL_ACCESS_CONTRIBUTOR) continue
                var p = 0
                if (c.getString(1) == "com.google") p += 4
                if (c.getInt(2) == 1) p += 2
                if (c.getInt(4) == 1) p += 1
                if (p > punkty) { punkty = p; najlepszy = c.getLong(0) }
            }
        }
        return najlepszy
    }

    // serwer: POST /kalendarz
    override fun kalendarz(tekst: String): String {
        val l = tekst.replace("\r", "").split("\n")
        if (l.size < 3 || l[0].trim() != "KAL1") return "BLAD|zły format"
        val tytul = polskie(l[1].trim())
        val start = try {
            java.text.SimpleDateFormat("yyyy-MM-dd HH:mm", java.util.Locale.US).parse(l[2].trim())?.time
        } catch (e: Exception) { null } ?: return "BLAD|zła data: ${l[2]}"
        val minut = l.getOrNull(3)?.trim()?.toIntOrNull() ?: 60
        val koniec = start + minut * 60_000L
        val miejsce = polskie(l.getOrElse(4) { "" }.trim())
        val opis = polskie(l.getOrElse(5) { "" }.trim()).replace(" / ", "\n")
        val przyp = l.getOrElse(6) { "1440,60" }.split(",").mapNotNull { it.trim().toIntOrNull() }
        val zgoda = ContextCompat.checkSelfPermission(this, Manifest.permission.WRITE_CALENDAR) == PackageManager.PERMISSION_GRANTED &&
            ContextCompat.checkSelfPermission(this, Manifest.permission.READ_CALENDAR) == PackageManager.PERMISSION_GRANTED
        if (!zgoda) {
            // bez zgody: prośba o zgodę + otwarty kalendarz z gotowym wydarzeniem (wystarczy Zapisz)
            runOnUiThread {
                try {
                    prosbaKalendarz.launch(arrayOf(Manifest.permission.READ_CALENDAR, Manifest.permission.WRITE_CALENDAR))
                    val i = Intent(Intent.ACTION_INSERT).setData(CalendarContract.Events.CONTENT_URI)
                        .putExtra(CalendarContract.EXTRA_EVENT_BEGIN_TIME, start)
                        .putExtra(CalendarContract.EXTRA_EVENT_END_TIME, koniec)
                        .putExtra(CalendarContract.Events.TITLE, tytul)
                        .putExtra(CalendarContract.Events.EVENT_LOCATION, miejsce)
                        .putExtra(CalendarContract.Events.DESCRIPTION, opis)
                    i.addFlags(Intent.FLAG_ACTIVITY_NEW_TASK)
                    startActivity(i)
                } catch (e: Exception) {
                    Toast.makeText(this, "Nie udało się otworzyć kalendarza", Toast.LENGTH_LONG).show()
                }
            }
            return "OTWARTO"
        }
        return try {
            val idKal = kalendarzGoogle()
            if (idKal < 0) return "BLAD|w telefonie nie ma kalendarza Google do zapisu"
            // to samo posiedzenie już jest
            contentResolver.query(CalendarContract.Events.CONTENT_URI, arrayOf(CalendarContract.Events._ID),
                "${CalendarContract.Events.CALENDAR_ID} = ? AND ${CalendarContract.Events.DTSTART} = ? AND ${CalendarContract.Events.TITLE} = ? AND ${CalendarContract.Events.DELETED} = 0",
                arrayOf(idKal.toString(), start.toString(), tytul), null)?.use { c -> if (c.count > 0) return "JEST" }
            val w = ContentValues()
            w.put(CalendarContract.Events.CALENDAR_ID, idKal)
            w.put(CalendarContract.Events.TITLE, tytul)
            w.put(CalendarContract.Events.DTSTART, start)
            w.put(CalendarContract.Events.DTEND, koniec)
            w.put(CalendarContract.Events.EVENT_LOCATION, miejsce)
            w.put(CalendarContract.Events.DESCRIPTION, opis)
            w.put(CalendarContract.Events.EVENT_TIMEZONE, java.util.TimeZone.getDefault().id)
            w.put(CalendarContract.Events.HAS_ALARM, if (przyp.isEmpty()) 0 else 1)
            val uri = contentResolver.insert(CalendarContract.Events.CONTENT_URI, w) ?: return "BLAD|kalendarz nie przyjął wydarzenia"
            val idW = uri.lastPathSegment?.toLongOrNull() ?: return "BLAD|brak id wydarzenia"
            for (p in przyp) {
                val r = ContentValues()
                r.put(CalendarContract.Reminders.EVENT_ID, idW)
                r.put(CalendarContract.Reminders.MINUTES, p)
                r.put(CalendarContract.Reminders.METHOD, CalendarContract.Reminders.METHOD_ALERT)
                contentResolver.insert(CalendarContract.Reminders.CONTENT_URI, r)
            }
            runOnUiThread { Toast.makeText(this, "\uD83D\uDCC5 Dodano do kalendarza: $tytul", Toast.LENGTH_LONG).show() }
            "OK"
        } catch (e: Exception) {
            "BLAD|" + (e.message ?: "nie udało się zapisać w kalendarzu")
        }
    }

    override fun sms(tekst: String): String {
        val linie = tekst.replace("\r", "").split("\n", limit = 2)
        if (linie.size < 2) return "BLAD|brak numeru albo treści"
        var numer = linie[0].filter { it.isDigit() || it == '+' }
        if (numer.length == 9 && !numer.startsWith("+")) numer = "+48$numer"
        if (numer.length < 9) return "BLAD|zły numer: ${linie[0]}"
        val tresc = polskie(linie[1].trim())
        if (tresc.isEmpty()) return "BLAD|pusta treść"
        if (ContextCompat.checkSelfPermission(this, Manifest.permission.SEND_SMS) != PackageManager.PERMISSION_GRANTED) {
            // bez zgody (np. "ustawienia z ograniczeniami" dla aplikacji spoza Sklepu Play) -
            // otwiera Wiadomości z gotowym SMS-em, wystarczy nacisnąć Wyślij
            return try {
                val i = Intent(Intent.ACTION_SENDTO, Uri.parse("smsto:$numer")).putExtra("sms_body", tresc)
                i.addFlags(Intent.FLAG_ACTIVITY_NEW_TASK)
                runOnUiThread {
                    try {
                        startActivity(i)
                    } catch (e: Exception) {
                        Toast.makeText(this, "Nie udało się otworzyć Wiadomości", Toast.LENGTH_LONG).show()
                    }
                }
                "OTWARTO"
            } catch (e: Exception) {
                "BRAK_UPRAWNIEN"
            }
        }
        return try {
            @Suppress("DEPRECATION")
            val sm: SmsManager = if (Build.VERSION.SDK_INT >= 31) getSystemService(SmsManager::class.java) else SmsManager.getDefault()
            val czesci = sm.divideMessage(tresc)
            if (czesci.size > 1) sm.sendMultipartTextMessage(numer, null, czesci, null, null)
            else sm.sendTextMessage(numer, null, tresc, null, null)
            val koncowka = numer.takeLast(3)
            runOnUiThread { Toast.makeText(this, "Wysłano SMS z komputera na numer ...$koncowka", Toast.LENGTH_LONG).show() }
            "OK"
        } catch (e: Exception) {
            "BLAD|" + (e.message ?: "nie udało się wysłać SMS")
        }
    }

    override fun zdjeciaSprawa(tekst: String) {
        sprawaZdj = polskie(tekst.trim())
        runOnUiThread {
            if (::tSprawaZdj.isInitialized && sprawaZdj.isNotBlank()) tSprawaZdj.text = sprawaZdj
        }
    }

    // ------------------------------------------------------------------
    //  ETYKIETY CHEMII
    //  POST /chemia:  "CHL|data|wersja" + linie "id|kod|1/0 do ustalenia|nazwa|producent|miejsce|stan karty"  (~a = ą ...)
    //                 kod "-" = produkt bez wydziału (tylko do rozpoznawania zdjęć)
    //  GET /chemia_zdjecia -> "CHZ|n" + linie "nr|id|kod|nazwa|typ E/K|odczyt z etykiety";  GET /chemia_zdjecie?nr=N;
    //  POST /chemia_odebrane "nr,nr";  POST /chemia_wyniki - linie "tekst" (co komputer zrobił ze zdjęciami)
    //  Program BHP otwarty odpytuje w tle GET /stan i sam wysyła spis / zabiera zdjęcia.
    // ------------------------------------------------------------------
    private fun zbudujChemie() {
        ekranChem = LinearLayout(this)
        ekranChem.orientation = LinearLayout.VERTICAL
        ekranChem.setPadding(dp(12), dp(12), dp(12), dp(12))
        ekranChem.setBackgroundColor(Color.rgb(245, 248, 252))
        val fiolet = Color.rgb(106, 27, 154)

        val w1 = wiersz()
        w1.addView(przycisk("← Chemia", szary) { pokazChemiaMenu() })
        tTytulChem = tekst("  Chemia", 20f, fiolet, true)
        w1.addView(tTytulChem, lp(1f))
        w1.addView(przycisk("Zakończ", czerwony) { zakoncz() })
        ekranChem.addView(w1)

        tKomputerChem = tekst("", 13f, szary)
        tKomputerChem.setPadding(0, dp(6), 0, dp(4))
        ekranChem.addView(tKomputerChem)

        val w2 = wiersz()
        wWydzChem = w2
        w2.addView(tekst("Wydział: ", 16f, szary, true))
        spWydzChem = Spinner(this)
        w2.addView(spWydzChem, lp(1f))
        bWszystkieChem = przycisk("Pokaż: do ustalenia", pomaranczowy, 13f) {
            filtrChem = (filtrChem + 1) % 3
            pokazListeChem()
        }
        w2.addView(bWszystkieChem, lp(1f, 6))
        bWszystkieChem.visibility = View.GONE              // rodzaj listy wybierany w menu Chemia
        ekranChem.addView(w2)
        spWydzChem.onItemSelectedListener = object : AdapterView.OnItemSelectedListener {
            override fun onItemSelected(parent: AdapterView<*>?, view: View?, position: Int, id: Long) = pokazListeChem()
            override fun onNothingSelected(parent: AdapterView<*>?) {}
        }

        tStanChem = tekst("", 14f, szary, true)
        tStanChem.gravity = Gravity.CENTER
        tStanChem.setPadding(0, dp(6), 0, dp(2))
        ekranChem.addView(tStanChem)
        tWynikiChem = tekst("", 13f, zielony)
        tWynikiChem.setPadding(0, 0, 0, dp(4))
        tWynikiChem.setOnClickListener { pokazWynikiChem() }
        ekranChem.addView(tWynikiChem)

        przewChem = ScrollView(this)
        listaChemWidok = LinearLayout(this)
        listaChemWidok.orientation = LinearLayout.VERTICAL
        przewChem.addView(listaChemWidok)
        ekranChem.addView(przewChem, LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, 0, 1f))

        bRozpoznajChem = przycisk("\uD83D\uDCF7  Zdjęcie produktu\n(wydział -> zdjęcia -> zakończ = zapis)", fiolet, 18f) { startSeriiSubstancji() }
        ekranChem.addView(bRozpoznajChem, LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, dp(110)))
        val wG = wiersz()
        wGaleriaChem = wG
        wG.addView(przycisk("\uD83D\uDDBC  Z galerii (kilka zdjęć naraz)", Color.rgb(0, 121, 107), 16f) {
            if (trybChem == 1) startSeriiKarty(null, true) else startSeriiSubstancji(true)
        }, lp(1f))
        val lpG = LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, dp(60))
        lpG.topMargin = dp(6)
        ekranChem.addView(wG, lpG)
        bKartaChem = przycisk("\uD83D\uDCC4  Jest karta - zrób zdjęcie\n(strony po kolei, produkt rozpozna z karty)", Color.rgb(198, 40, 40), 17f) { startSeriiKarty(null) }
        val lpK = LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, dp(96))
        lpK.topMargin = dp(6)
        ekranChem.addView(bKartaChem, lpK)
        val w3 = wiersz()
        wPrzyciskiChem = w3
        w3.addView(przycisk("+ Spoza spisu (wpiszę nazwę)", Color.rgb(74, 20, 140), 14f) { produktSpozaListy() }, lp(1f))
        w3.addView(przycisk("Zdjęcia wydziału\n(przypiszemy później)", Color.rgb(0, 121, 107), 14f) { zdjeciaWydzialu() }, lp(1f, 6))
        val lpW3 = LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, dp(60))
        lpW3.topMargin = dp(6)
        ekranChem.addView(w3, lpW3)
        wczytajListeChemZPliku()
        pokazOstatnieWynikiChem()
    }

    // podmenu Chemia: do ustalenia / bez kart / zdjęcie substancji
    private fun zbudujChemiaMenu() {
        val fiolet = Color.rgb(106, 27, 154)
        ekranChemMenu = LinearLayout(this)
        ekranChemMenu.orientation = LinearLayout.VERTICAL
        ekranChemMenu.setPadding(dp(18), dp(18), dp(18), dp(18))
        ekranChemMenu.setBackgroundColor(Color.rgb(245, 248, 252))
        val w1 = wiersz()
        w1.addView(przycisk("\u2190 Menu", szary) { pokazStart() })
        w1.addView(tekst("  Chemia", 24f, fiolet, true), lp(1f))
        w1.addView(przycisk("Zakończ", czerwony) { zakoncz() })
        ekranChemMenu.addView(w1)
        tKomputerChemMenu = tekst("", 14f, szary)
        tKomputerChemMenu.setPadding(0, dp(10), 0, dp(4))
        ekranChemMenu.addView(tKomputerChemMenu)
        ekranChemMenu.addView(przycisk("🔎  Nowa substancja / sprawdź w spisie\n(zdjęcia etykiety - telefon sam szuka w całym spisie)", fiolet, 20f) { startSeriiSubstancji() }, lpWysoki(14))
        ekranChemMenu.addView(przycisk("📋  Braki na wydziale\n(brak karty / do ustalenia / klasyfikacja)", Color.rgb(198, 40, 40), 20f) { pokazChemie(1) }, lpWysoki(12))
        val opisMenu = tekst("• Nowa substancja: wydział → zdjęcia etykiety → Zakończ. Telefon szuka po nazwie, innych nazwach z kart i po UFI. Jeśli produkt jest w spisie - pokaże gdzie i dopisze wydział; jeśli nie ma - doda go do bazy ze zdjęciami (czego nie odczyta - uzupełnisz ręcznie).\n" +
            "• Braki: lista produktów wydziału, którym czegoś brakuje - dotknij i zrób zdjęcie etykiety albo karty.", 14f, szary)
        opisMenu.setPadding(0, dp(14), 0, 0)
        ekranChemMenu.addView(opisMenu)
    }

    private fun pokazChemiaMenu() {
        zatrzymajKamere()
        tryb = "CHEMIA_MENU"
        setContentView(ekranChemMenu)
        pokazStan()
    }

    private fun pokazChemie(t: Int = trybChem) {
        zatrzymajKamere()
        trybChem = t
        filtrChem = if (t == 1) 1 else 0
        tTytulChem.text = when (t) { 0 -> "  Do ustalenia"; 1 -> "  Braki na wydziale"; else -> "  Zdjęcie substancji" }
        val lista = t != 2
        przewChem.visibility = if (lista) View.VISIBLE else View.GONE
        wWydzChem.visibility = if (lista) View.VISIBLE else View.GONE
        bRozpoznajChem.visibility = if (lista) View.GONE else View.VISIBLE
        bKartaChem.visibility = if (t == 1) View.VISIBLE else View.GONE
        wGaleriaChem.visibility = if (t == 0) View.GONE else View.VISIBLE
        wPrzyciskiChem.visibility = View.GONE              // wydział wybierany na końcu serii zdjęć
        tryb = "CHEMIA"
        setContentView(ekranChem)
        ustawWydzialyChem()
        pokazStan()
    }

    private fun wczytajListeChemZPliku() {
        val f = File(folderChem, "lista.txt")
        if (f.exists()) try { przetworzListeChem(f.readText(Charsets.UTF_8)) } catch (e: Exception) {}
    }

    private fun przetworzListeChem(tekst: String) {
        val linie = tekst.replace("\r", "").split("\n")
        if (linie.isEmpty() || !linie[0].startsWith("CHL|")) return
        val nowa = mutableListOf<ProdChem>()
        val wydz = mutableListOf<Pair<String, String>>()
        val aliasy = mutableMapOf<Int, MutableList<String>>()
        val ufi = mutableMapOf<String, Int>()
        for (l in linie.drop(1)) {
            val p = l.split("|")
            if (p.size == 3 && p[0] == "W") { wydz.add(Pair(polskie(p[1].trim()), polskie(p[2].trim()))); continue }
            if (p.size == 3 && p[0] == "A") { p[1].trim().toIntOrNull()?.let { aliasy.getOrPut(it) { mutableListOf() }.add(polskie(p[2].trim())) }; continue }
            if (p.size == 3 && p[0] == "U") { p[1].trim().toIntOrNull()?.let { ufi[p[2].trim().uppercase().replace("-", "")] = it }; continue }
            if (p.size < 4) continue
            val id = p[0].trim().toIntOrNull() ?: continue
            nowa.add(ProdChem(id, polskie(p[1].trim()), p[2].trim() == "1", polskie(p[3].trim()),
                polskie(p.getOrElse(4) { "" }.trim()), polskie(p.getOrElse(5) { "" }.trim()), polskie(p.getOrElse(6) { "" }.trim()), p.getOrElse(7) { "1" }.trim() != "0",
                p.getOrElse(8) { "" }.trim(), p.getOrElse(9) { "" }.trim().toIntOrNull() ?: -1, p.getOrElse(10) { "P" }.trim().ifBlank { "P" }))
        }
        listaChem = nowa
        aliasyChem = aliasy
        ufiChem = ufi
        wszystkieWydzChem = wydz
        val n = linie[0].split("|")
        dataListyChem = n.getOrElse(1) { "" }.trim()
        wersjaListyChem = n.getOrElse(2) { "" }.trim()
    }

    // serwer: POST /chemia
    override fun chemia(tekst: String) {
        try { File(folderChem, "lista.txt").writeText(tekst, Charsets.UTF_8) } catch (e: Exception) {}
        przetworzListeChem(tekst)
        runOnUiThread {
            if (tryb == "CHEMIA") ustawWydzialyChem()
            if (tryb == "CHEMIA") Toast.makeText(this, "Spis substancji z komputera zaktualizowany", Toast.LENGTH_SHORT).show()
        }
    }

    private fun ustawWydzialyChem() {
        val stary = spWydzChem.selectedItem?.toString()
        wydzialyChem = listaChem.map { it.kod }.filter { it != "-" && it.isNotBlank() }.distinct().sorted()
        val opisy = wydzialyChem.map { k ->
            val n = listaChem.count { it.kod == k && it.doUst && liczbaZdjecChem(it.id, k) == 0 }
            val b = listaChem.count { it.kod == k && brakiChem(it) }
            k + if (trybChem == 1) (if (b > 0) "  ($b braków)" else "  \u2714") else if (n > 0) "  ($n do ustalenia)" else ""
        }
        spWydzChem.adapter = ArrayAdapter(this, android.R.layout.simple_spinner_dropdown_item, opisy)
        val i = if (stary != null) opisy.indexOfFirst { it.substringBefore(" ") == stary.substringBefore(" ") } else -1
        if (i >= 0) spWydzChem.setSelection(i)
        pokazListeChem()
    }

    private fun wydzialChem(): String {
        val i = spWydzChem.selectedItemPosition
        return if (i in wydzialyChem.indices) wydzialyChem[i] else ""
    }

    private fun zdjeciaChem(): List<Pair<Int, File>> {
        val f = folderChem.listFiles() ?: return emptyList()
        return f.filter { it.name.startsWith("ch_") && it.name.endsWith(".jpg") }
            .mapNotNull { pl -> pl.name.removePrefix("ch_").removeSuffix(".jpg").toIntOrNull()?.let { Pair(it, pl) } }
            .sortedBy { it.first }
    }

    private fun opisZdjeciaChem(nr: Int): List<String> {
        val t = File(folderChem, "ch_$nr.txt")
        return if (t.exists()) t.readText(Charsets.UTF_8).split("|", limit = 5) else listOf("0", "", "", "E", "")
    }

    private fun liczbaZdjecChem(id: Int, kod: String): Int = zdjeciaChem().count {
        val o = opisZdjeciaChem(it.first)
        o.getOrNull(0) == id.toString() && o.getOrNull(1) == kod
    }

    // zdjęcia już pobrane przez komputer: "id|kod" (żeby na hali było widać, co jest zrobione)
    private fun wyslaneChem(): Set<String> {
        val f = File(folderChem, "wyslane.txt")
        return if (f.exists()) f.readLines(Charsets.UTF_8).toSet() else emptySet()
    }

    private fun pokazListeChem() {
        if (!::listaChemWidok.isInitialized) return
        listaChemWidok.removeAllViews()
        if (trybChem == 2) {
            val czeka = zdjeciaChem().size
            tStanChem.text = (if (listaChem.isEmpty()) "Spis przyjdzie sam, gdy na komputerze będzie otwarty Program BHP\n" else "") +
                "Jeden produkt = jedna seria: wybierz wydział, zrób zdjęcia (albo z galerii), Zakończ. Telefon rozpozna produkt, nowy komputer dopisze do spisu." +
                if (czeka > 0) "\nZdjęć czeka na komputer: $czeka" else ""
            tStanChem.setTextColor(if (czeka > 0) pomaranczowy else szary)
            return
        }
        bWszystkieChem.text = when (filtrChem) { 0 -> "Pokaż: do ustalenia"; 1 -> "Pokaż: braki"; else -> "Pokaż: wszystkie" }
        val kod = wydzialChem()
        val wysl = wyslaneChem()
        val lista = listaChem.filter { it.kod == kod && when (filtrChem) { 0 -> it.doUst; 1 -> brakiChem(it); else -> true } }
            .sortedWith(compareBy({ !brakiChem(it) }, { it.maZdj }, { it.nazwa.lowercase() }))
        val czeka = zdjeciaChem().size
        val wydz = zdjeciaChem().count { val o = opisZdjeciaChem(it.first); o.getOrNull(0) == "-1" && o.getOrNull(1) == kod }
        tStanChem.text = (if (wydz > 0) "Zdjęcia wydziału do przypisania: $wydz\n" else "") + when {
            listaChem.isEmpty() -> "Spis przyjdzie sam, gdy na komputerze będzie otwarty Program BHP"
            lista.isEmpty() && filtrChem == 0 -> "Na tym wydziale nie ma produktów do ustalenia"
            lista.isEmpty() && filtrChem == 1 -> "Na tym wydziale wszystkie karty są aktualne, nic do ustalenia ✔"
            lista.isEmpty() -> "Na tym wydziale nie ma produktów w spisie"
            filtrChem == 1 -> "Braki (karta / do ustalenia): ${lista.size}.  Dotknij produktu - zdjęcia karty z wydziału albo etykiety"
            else -> "Dotknij produktu = zdjęcie etykiety"
        } + if (czeka > 0) "   |   zdjęć czeka na komputer: $czeka" else ""
        tStanChem.setTextColor(if (czeka > 0) pomaranczowy else szary)
        for (p in lista) {
            val n = liczbaZdjecChem(p.id, p.kod)
            val bylo = wysl.contains("${p.id}|${p.kod}")
            val ramka = LinearLayout(this)
            ramka.orientation = LinearLayout.VERTICAL
            ramka.setPadding(dp(10), dp(8), dp(10), dp(8))
            val tlo = GradientDrawable()
            tlo.cornerRadius = dp(8).toFloat()
            tlo.setColor(Color.WHITE)
            tlo.setStroke(dp(2), when {
                n > 0 -> zielony
                bylo -> niebieski
                brakiChem(p) -> pomaranczowy
                else -> Color.rgb(207, 216, 220)
            })
            ramka.background = tlo
            ramka.addView(tekst(p.nazwa, 16f, Color.rgb(38, 50, 56), true))
            val opis = listOf(p.producent, p.miejsce).filter { it.isNotBlank() }.joinToString("  |  ")
            if (opis.isNotBlank()) ramka.addView(tekst(opis, 13f, szary))
            // stan z bazy (na bieżąco): karta i zdjęcia etykiety
            val (kTxt, kKol) = opisKartyChem(p)
            ramka.addView(tekst(kTxt, 13f, kKol, true))
            ramka.addView(tekst(opisZdjecChem(p), 13f, if (p.maZdj) zielony else pomaranczowy, true))
            if (p.doUst && p.stan != "AKTUALNA") ramka.addView(tekst("❓ klasyfikacja do ustalenia", 13f, pomaranczowy))
            when (p.ident) {
                "U" -> ramka.addView(tekst("❓ DO USTALENIA - znamy tylko nazwę: zrób zdjęcie etykiety (nazwa, producent, UFI)", 13f, Color.rgb(198, 40, 40), true))
                "N" -> ramka.addView(tekst("⚠ Karta w bazie ma INNĄ nazwę - zrób zdjęcie etykiety i karty z wydziału", 13f, Color.rgb(198, 40, 40), true))
                "S" -> ramka.addView(tekst("⚠ Karta do sprawdzenia (inna nazwa w karcie)", 13f, pomaranczowy))
            }
            val inne = aliasyChem[p.id].orEmpty()
            if (inne.isNotEmpty()) ramka.addView(tekst("Inne nazwy: " + inne.take(4).joinToString("; ").take(140), 12f, szary))
            val podp = when {
                n > 0 -> "📷 zdjęć: $n - czekają na komputer"
                bylo -> "✔ zdjęcia wysłane do komputera"
                brakKarty(p) && !p.maZdj -> "➜ Jest karta na wydziale? Zrób zdjęcia karty. Nie ma? Zrób zdjęcie etykiety - łatwiej znaleźć kartę"
                brakKarty(p) -> "➜ Jest karta na wydziale? Zrób zdjęcia jej stron"
                else -> ""
            }
            if (podp.isNotEmpty()) ramka.addView(tekst(podp, 13f, if (n > 0) zielony else if (bylo) niebieski else Color.rgb(38, 50, 56), n > 0 || bylo))
            ramka.setOnClickListener { menuProduktuChem(p.id, p.kod, p.nazwa) }
            val lpR = LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, LinearLayout.LayoutParams.WRAP_CONTENT)
            lpR.topMargin = dp(6)
            listaChemWidok.addView(ramka, lpR)
        }
    }

    // czego brakuje produktowi na wydziale: karta / zdjęcie etykiety / klasyfikacja
    //  "Braki na wydziale" = brak aktualnej karty (produkt z aktualną kartą się nie pokazuje, nawet bez zdjęcia etykiety)
    private fun brakiChem(p: ProdChem): Boolean = brakKarty(p) || p.stan == "USTAL KLASYFIKACJĘ" || p.ident == "U" || p.ident == "N"

    // "📄 Karta: ..." + kolor - stan karty w bazie
    private fun opisKartyChem(p: ProdChem): Pair<String, Int> {
        val d = if (p.dataKarty.isNotBlank()) " (" + p.dataKarty + ")" else ""
        val czerw = Color.rgb(198, 40, 40)
        return when (p.stan) {
            "AKTUALNA" -> Pair("📄 Karta: jest - aktualna$d", zielony)
            "BRAK KARTY" -> Pair("📄 Karta: BRAK w bazie", czerw)
            "BRAK KOPII" -> Pair("📄 Karta: wpisana, ale brak skanu w bazie$d", czerw)
            "NIE PO POLSKU" -> Pair("📄 Karta: jest - NIEAKTUALNA (nie po polsku)$d", pomaranczowy)
            "STARY WZÓR" -> Pair("📄 Karta: jest - NIEAKTUALNA (stary wzór)$d", pomaranczowy)
            "DO WERYFIKACJI" -> Pair("📄 Karta: jest - NIEAKTUALNA (stara)$d", pomaranczowy)
            "SPRAWDŹ KARTĘ" -> Pair("📄 Karta: jest - bez daty, do sprawdzenia", pomaranczowy)
            "NIE WYMAGANA" -> Pair("📄 Karta: nie wymagana", szary)
            "USTAL KLASYFIKACJĘ" -> Pair("📄 Karta: brak - najpierw ustalić, czy wymagana", pomaranczowy)
            "" -> Pair("📄 Karta: brak danych (zaktualizuj Program BHP)", szary)
            else -> Pair("📄 Karta: " + p.stan.lowercase() + d, szary)
        }
    }

    // "📷 Zdjęcia etykiety w bazie: ..."
    private fun opisZdjecChem(p: ProdChem): String = when {
        !p.maZdj -> "📷 Zdjęcia etykiety w bazie: BRAK"
        p.nZdj > 0 -> "📷 Zdjęcia etykiety w bazie: są (${p.nZdj})"
        else -> "📷 Zdjęcia etykiety w bazie: są"
    }

    // wydziały, na których produkt jest w spisie
    private fun wydzialyProduktuChem(id: Int): List<String> =
        listaChem.filter { it.id == id && it.kod != "-" && it.kod.isNotBlank() }.map { it.kod }.distinct().sorted()

    private fun menuProduktuChem(id: Int, kod: String, nazwa: String) {
        celZdjecia = Triple(id, kod, nazwa)
        val n = liczbaZdjecChem(id, kod)
        val p = listaChem.firstOrNull { it.id == id && it.kod == kod }
        val zdjEt = "📷  Zdjęcia etykiety (po kolei)"
        val zdjKa = "📄  Zdjęcia karty charakterystyki (strony po kolei)"
        val gal = "🖼  Etykieta z galerii"
        val opcje = mutableListOf<String>()
        if (p != null && brakKarty(p)) { opcje.add(zdjKa); opcje.add(zdjEt) } else { opcje.add(zdjEt); opcje.add(zdjKa) }
        opcje.add(gal)
        if (n > 0) {
            opcje.add("Podgląd zdjęć ($n)")
            opcje.add("Usuń zdjęcia tego produktu ($n)")
        }
        val tyt = nazwa + if (p != null) "\n" + opisKartyChem(p).first + "\n" + opisZdjecChem(p) else ""
        AlertDialog.Builder(this)
            .setTitle(tyt)
            .setItems(opcje.toTypedArray()) { _, k ->
                when (opcje[k]) {
                    zdjEt -> { typZdjeciaChem = "E"; zProsbyChem = true; zrobZdjecieChem() }
                    zdjKa -> startSeriiKarty(Triple(id, kod, nazwa))
                    gal -> { typZdjeciaChem = "E"; galeriaChem.launch(PickVisualMediaRequest(ActivityResultContracts.PickVisualMedia.ImageOnly)) }
                    else -> if (opcje[k].startsWith("Podgląd")) podgladZdjecChem(id, kod) else {
                        zdjeciaChem().filter { val o = opisZdjeciaChem(it.first); o.getOrNull(0) == id.toString() && o.getOrNull(1) == kod }
                            .forEach { usunZdjecieChem(it.first) }
                        pokazListeChem()
                    }
                }
            }
            .setNegativeButton("Zamknij", null)
            .show()
    }

    private fun produktSpozaListy() {
        val kod = wydzialChem()
        val e = EditText(this)
        e.hint = "Nazwa z etykiety (np. WD-40)"
        e.inputType = InputType.TYPE_CLASS_TEXT or InputType.TYPE_TEXT_FLAG_CAP_SENTENCES
        AlertDialog.Builder(this)
            .setTitle("Produkt spoza spisu" + if (kod.isNotEmpty()) " - wydział $kod" else "")
            .setMessage("Komputer dopisze go od razu do spisu tego wydziału.")
            .setView(e)
            .setPositiveButton("Zdjęcie") { _, _ ->
                val n = e.text.toString().trim()
                if (n.isEmpty()) {
                    Toast.makeText(this, "Wpisz nazwę produktu", Toast.LENGTH_LONG).show()
                } else {
                    celZdjecia = Triple(0, kod, n)
                    typZdjeciaChem = "E"
                    zrobZdjecieChem()
                }
            }
            .setNegativeButton("Anuluj", null)
            .show()
    }

    // zdjęcia chemii na wydziale bez wskazania produktu (id -1) - komputer zbiera je "do przypisania"
    private fun zdjeciaWydzialu() {
        val kod = wydzialChem()
        if (kod.isEmpty()) {
            Toast.makeText(this, "Najpierw wybierz wydział (lista z komputera)", Toast.LENGTH_LONG).show()
            return
        }
        val e = EditText(this)
        e.hint = "Gdzie / co to jest (nieobowiązkowo), np. regał przy magazynie"
        e.inputType = InputType.TYPE_CLASS_TEXT or InputType.TYPE_TEXT_FLAG_CAP_SENTENCES
        AlertDialog.Builder(this)
            .setTitle("Zdjęcia chemii - wydział $kod")
            .setMessage("Rób zdjęcia etykiet po kolei (po każdym zapyta o następne). Na komputerze razem przypiszemy je do produktów ze spisu albo dopiszemy nowe.")
            .setView(e)
            .setPositiveButton("Aparat") { _, _ ->
                celZdjecia = Triple(-1, kod, e.text.toString().trim())
                typZdjeciaChem = "E"
                zrobZdjecieChem()
            }
            .setNeutralButton("Z galerii") { _, _ ->
                celZdjecia = Triple(-1, kod, e.text.toString().trim())
                typZdjeciaChem = "E"
                galeriaChem.launch(PickVisualMediaRequest(ActivityResultContracts.PickVisualMedia.ImageOnly))
            }
            .setNegativeButton("Anuluj", null)
            .show()
    }

    // karta do zdobycia (stan z komputera)
    private fun brakKarty(p: ProdChem): Boolean =
        p.stan in setOf("BRAK KARTY", "BRAK KOPII", "NIE PO POLSKU", "STARY WZÓR", "DO WERYFIKACJI", "SPRAWDŹ KARTĘ")

    // ------------------------------------------------------------------
    //  ROZPOZNAWANIE ETYKIETY (napis z etykiety -> produkt ze spisu)
    // ------------------------------------------------------------------
    private fun zdjecieRozpoznaj() {
        val kod = wydzialChem()
        if (kod.isEmpty()) {
            Toast.makeText(this, "Najpierw wybierz wydział (spis przychodzi z komputera sam)", Toast.LENGTH_LONG).show()
            return
        }
        celZdjecia = Triple(-2, kod, "")
        typZdjeciaChem = "E"
        zrobZdjecieChem()
    }

    private fun normCh(t: String): String {
        val z = "ąćęłńóśźżäöüéè"
        val na = "acelnoszzaouee"
        val b = StringBuilder(" ")
        for (c0 in t.lowercase()) {
            val k = z.indexOf(c0)
            val c = if (k >= 0) na[k] else c0
            b.append(if (c in 'a'..'z' || c in '0'..'9') c else ' ')
        }
        b.append(' ')
        return b.toString().replace(Regex(" +"), " ")
    }

    private val slowaPomijaneCh = setOf("karta", "preparat", "srodek", "plyn", "spray", "aerozol", "rozpylacz", "czysty", "czysta",
        "olej", "farba", "nowy", "plus", "extra", "super", "color", "liquid", "conc", "pod", "nad", "przy", "oraz", "dla")

    // UFI z tekstu etykiety: "XXXX-XXXX-XXXX-XXXX" (najlepiej po napisie UFI)
    private fun ufiZTekstu(t: String): String {
        val u = t.uppercase().replace('–', '-')
        Regex("UFI[^A-Z0-9]{0,15}([A-Z0-9]{4})\\s?-\\s?([A-Z0-9]{4})\\s?-\\s?([A-Z0-9]{4})\\s?-\\s?([A-Z0-9]{4})").find(u)?.let {
            return it.groupValues.drop(1).joinToString("-")
        }
        return ""
    }

    // ocena jednej nazwy względem tekstu etykiety (0 = nie pasuje, >= 1.0 = cała nazwa jest w tekście)
    private fun ocenaNazwyChem(nazwa: String, hay: String): Double {
        var nm = nazwa
        var opis = ""
        val i = nm.indexOf(" - ")
        if (i > 3) { opis = normCh(nm.substring(i + 3)); nm = nm.substring(0, i) }
        val j = nm.indexOf(" (")
        if (j > 3) nm = nm.substring(0, j)
        val n = normCh(nm)
        var w = 0.0
        if (n.trim().length > 4 && hay.contains(n)) {
            w = 1.0 + n.length / 1000.0
        } else {
            val sl = n.trim().split(" ").filter { it.length >= 4 && it !in slowaPomijaneCh }
            if (sl.isNotEmpty()) {
                val t = sl.count { hay.contains(" $it ") }
                w = t.toDouble() / sl.size
                if (sl.size == 1 && w > 0) w = 0.7
            }
        }
        if (w < 0.95 && opis.trim().length > 12 && hay.contains(opis)) w = 0.95
        return w
    }

    // [id, nazwa, wynik] najlepiej pasujących produktów ze spisu - nazwa w spisie i inne nazwy produktu (z kart,
    // z wydziałów, z etykiet); ten sam UFI = na pewno ten produkt (wynik 2.0)
    private fun dopasujChem(tekst: String, kod: String): List<Triple<Int, String, Double>> {
        val hay = normCh(tekst)
        val wyn = mutableListOf<Triple<Int, String, Double>>()
        val u = ufiZTekstu(tekst).replace("-", "")
        val idUfi = if (u.length == 16) ufiChem[u] else null
        for (p in listaChem.distinctBy { it.id }) {
            var w = if (p.id == idUfi) 2.0 else 0.0
            if (w < 2.0) for (nz in listOf(p.nazwa) + aliasyChem[p.id].orEmpty()) w = maxOf(w, ocenaNazwyChem(nz, hay))
            if (w > 0 && w < 2.0 && listaChem.any { it.id == p.id && it.kod == kod }) w += 0.1
            if (w >= 0.5) wyn.add(Triple(p.id, p.nazwa, w))
        }
        return wyn.sortedByDescending { it.third }.take(4)
    }

    // słowa nazwy do porównania (jak w Programie BHP): bez ®, %, myślników w kodach, słów ogólnych; osobno liczby
    private val ogolneCh = setOf("do", "w", "z", "i", "na", "od", "po", "ze", "l", "ml", "kg", "g", "plyn", "plynie", "plynne", "plynny", "mydlo", "mydla",
        "preparat", "srodek", "dezynfekcji", "dla", "rak", "mycia", "mycie", "naczyn", "czyszczenia", "czyszczacy", "podlog", "powierzchni", "krem", "zel",
        "spray", "aerozol", "olej", "smar", "pasta", "ciecz", "farba", "lakier", "klej", "rozpuszczalnik", "koncentrat", "uniwersalny", "uniwersalne",
        "profesjonalny", "pomocniczy", "pomocnicze", "przekladniowy", "mieszanina", "substancja", "produkt", "karta", "charakterystyki", "the", "and", "for", "with")
    private fun slowaChem(t0: String): Pair<Set<String>, Set<String>> {
        var t = t0
        val i = t.indexOf(" - "); if (i > 3) t = t.substring(0, i)
        val j = t.indexOf(" ("); if (j > 3) t = t.substring(0, j)
        val syn = mapOf("br" to "brilliant", "brill" to "brilliant", "turq" to "turquoise", "schwarz" to "black", "gelb" to "yellow", "rot" to "red", "blau" to "blue")
        val n = normCh(t.replace(Regex("(?<=[A-Za-z0-9])-(?=[A-Za-z0-9])"), ""))
        val sl = mutableSetOf<String>(); val lb = mutableSetOf<String>()
        for (x0 in n.trim().split(" ")) {
            if (x0.isEmpty()) continue
            val x = syn[x0] ?: x0
            if (x.all { it.isDigit() }) lb.add(x.trimStart('0').ifEmpty { "0" }) else if (x !in ogolneCh) sl.add(x)
        }
        return Pair(sl, lb)
    }

    // produkt ze spisu o tej samej nazwie (albo innej nazwie tego produktu) - przed dodaniem "nowego"
    private fun takiSamChem(nazwa: String, ufi: String): ProdChem? {
        val u = ufi.uppercase().replace("-", "")
        if (u.length == 16) ufiChem[u]?.let { id -> listaChem.firstOrNull { it.id == id }?.let { return it } }
        val (a, la) = slowaChem(nazwa)
        if (a.isEmpty()) return null
        val traf = mutableSetOf<Int>()
        for (p in listaChem.distinctBy { it.id }) {
            for (nz in listOf(p.nazwa) + aliasyChem[p.id].orEmpty()) {
                val (b, lb) = slowaChem(nz)
                if (a == b && (la.isEmpty() || lb.isEmpty() || la.intersect(lb).isNotEmpty())) { traf.add(p.id); break }
            }
        }
        return if (traf.size == 1) listaChem.firstOrNull { it.id == traf.first() } else null
    }

    // zwroty H z kodów i z polskich zdań na etykiecie, hasło ostrzegawcze
    private fun odczytEtykiety(tekst: String): String {
        val kody = linkedSetOf<String>()
        Regex("\\b(EUH\\s?\\d{3}|H\\s?[2-4]\\d{2})\\b").findAll(tekst.uppercase()).forEach { kody.add(it.value.replace(" ", "")) }
        val n = normCh(tekst)
        val zdania = listOf(
            "skrajnie latwopalny aerozol" to "H222", "latwopalny aerozol" to "H223", "pojemnik pod cisnieniem" to "H229",
            "skrajnie latwopalna ciecz" to "H224", "wysoce latwopalna ciecz" to "H225", "latwopalna ciecz i pary" to "H226",
            "dzialaja szkodliwie po polknieciu" to "H302", "dziala szkodliwie po polknieciu" to "H302",
            "moze grozic smiercia" to "H304", "dziala drazniaco na skore" to "H315", "reakcje alergiczna skory" to "H317",
            "powoduje powazne uszkodzenie oczu" to "H318", "dziala drazniaco na oczy" to "H319",
            "powoduje powazne oparzenia skory" to "H314", "podraznienie drog oddechowych" to "H335",
            "uczucie sennosci" to "H336", "bardzo toksycznie na organizmy wodne powodujac dlugotrwale" to "H410",
            "toksycznie na organizmy wodne powodujac dlugotrwale" to "H411", "szkodliwie na organizmy wodne powodujac dlugotrwale" to "H412",
            "wysuszanie lub pekanie skory" to "EUH066", "moze wywolac reakcje alergiczna" to "EUH208")
        for ((z, k) in zdania) if (n.contains(z)) {
            if (k == "H411" && kody.contains("H410")) continue
            if (k == "H412" && (kody.contains("H410") || kody.contains("H411"))) continue
            if (k == "H226" && (kody.contains("H225") || kody.contains("H224"))) continue
            kody.add(k)
        }
        val haslo = when {
            n.contains(" niebezpieczenstwo ") || n.contains(" danger ") || n.contains(" gefahr ") -> "Niebezpieczeństwo"
            n.contains(" uwaga ") || n.contains(" warning ") || n.contains(" achtung ") -> "Uwaga"
            else -> ""
        }
        val ufi = ufiZTekstu(tekst)
        return listOf(kody.sorted().joinToString(", "), haslo, if (ufi.isNotBlank()) "UFI:$ufi" else "").filter { it.isNotBlank() }.joinToString("; ")
    }

    private fun rozpoznajZdjecieChem(f: File, kod: String) {
        val kopia = File(cacheDir, "rozpoznaj_${System.currentTimeMillis()}.jpg")
        if (!f.renameTo(kopia)) { f.copyTo(kopia, true); f.delete() }
        Toast.makeText(this, "Czytam etykietę...", Toast.LENGTH_SHORT).show()
        watekKamery.execute {
            val bmp = try { wczytajObraz({ kopia.inputStream() }, 2000) } catch (e: Exception) { null }
            if (bmp == null) {
                runOnUiThread { wyborProduktuChem(kopia, kod, "", "") }
                return@execute
            }
            rozpoznawanie.process(InputImage.fromBitmap(bmp, 0))
                .addOnSuccessListener { wynik ->
                    // nazwa: linia pisana największą czcionką (min. 3 litery)
                    val linie = wynik.textBlocks.flatMap { it.lines }
                    val nazwa = linie.filter { l -> l.text.count { it.isLetter() } >= 3 }
                        .maxByOrNull { it.boundingBox?.height() ?: 0 }?.text?.trim() ?: ""
                    wyborProduktuChem(kopia, kod, wynik.text, nazwa)
                }
                .addOnFailureListener { wyborProduktuChem(kopia, kod, "", "") }
        }
    }

    private fun wyborProduktuChem(plik: File, kod: String, tekst: String, nazwa: String) {
        val odczyt = if (tekst.isNotBlank()) odczytEtykiety(tekst) else ""
        val kand = if (tekst.isNotBlank()) dopasujChem(tekst, kod) else emptyList()
        val opcje = mutableListOf<String>()
        val akcje = mutableListOf<() -> Unit>()
        for (k in kand) {
            val jest = listaChem.any { it.id == k.first && it.kod == kod }
            opcje.add(if (kod == "-") "✔ " + k.second else (if (jest) "✔ " else "+ ") + k.second + (if (jest) "  (jest na $kod)" else "  (dopisz do $kod)"))
            akcje.add { zapiszRozpoznaneChem(plik, Triple(k.first, kod, k.second), odczyt) }
        }
        opcje.add("🔎 Wybierz z całego spisu")
        akcje.add { wybierzZeSpisuChem(plik, kod, odczyt) }
        opcje.add("✎ Nowy produkt (nie ma go w spisie)")
        akcje.add { nowyProduktChem(plik, kod, nazwa, odczyt) }
        if (zapisKarty == null) {
            opcje.add("⏳ Do przypisania na komputerze")
            akcje.add { zapiszRozpoznaneChem(plik, Triple(-1, kod, nazwa), odczyt) }
        }
        val karta = zapisKarty != null
        val tyt = when {
            tekst.isBlank() -> "Nie udało się odczytać napisu - wybierz produkt"
            kand.isEmpty() -> "Nie ma go w spisie? Odczytano: ${nazwa.take(40)}"
            else -> "Rozpoznano - wybierz produkt"
        }
        val nrSerii = if (dalejSerii != null && zapisKarty == null) seriaChem.indexOfFirst { it.plik == plik } else -1
        runOnUiThread {
            val b = AlertDialog.Builder(this)
                .setTitle((if (karta) "Karta charakterystyki: " else if (nrSerii >= 0) "Zdjęcie ${nrSerii + 1} z ${seriaChem.size}: " else "") +
                    tyt + if (odczyt.isNotBlank() && !karta) "\n$odczyt" else "")
                .setItems(opcje.toTypedArray()) { _, i -> akcje[i]() }
                .setNegativeButton(if (karta) "Usuń zdjęcia karty" else "Usuń zdjęcie") { _, _ ->
                    if (karta) { zakonczSerie(); Toast.makeText(this, "Zdjęcia karty usunięte", Toast.LENGTH_SHORT).show() }
                    else { plik.delete(); dalejSerii?.invoke() }
                }
                .setCancelable(false)
            if (nrSerii >= 0) {
                val iv = ImageView(this)
                iv.adjustViewBounds = true
                iv.maxHeight = dp(220)
                try { iv.setImageBitmap(wczytajObraz({ plik.inputStream() }, 700)) } catch (e: Exception) {}
                b.setView(iv)
            }
            b.show()
        }
    }

    private fun wybierzZeSpisuChem(plik: File, kod: String, odczyt: String) {
        val wszystkie = listaChem.distinctBy { it.id }.sortedBy { it.nazwa.lowercase() }
        val e = EditText(this)
        e.hint = "Szukaj (fragment nazwy)"
        val lv = ListView(this)
        fun filtruj() {
            val f = normCh(e.text.toString()).trim()
            val l = wszystkie.filter { f.isEmpty() || normCh(it.nazwa).contains(f) }
            lv.adapter = ArrayAdapter(this, android.R.layout.simple_list_item_1, l.map { it.nazwa })
            lv.tag = l
        }
        e.addTextChangedListener(object : TextWatcher {
            override fun beforeTextChanged(a: CharSequence?, b: Int, c: Int, d: Int) {}
            override fun onTextChanged(a: CharSequence?, b: Int, c: Int, d: Int) {}
            override fun afterTextChanged(x: Editable?) = filtruj()
        })
        filtruj()
        val kol = LinearLayout(this)
        kol.orientation = LinearLayout.VERTICAL
        kol.setPadding(dp(12), dp(8), dp(12), 0)
        kol.addView(e)
        kol.addView(lv, LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, dp(380)))
        val d = AlertDialog.Builder(this)
            .setTitle("Produkt ze spisu")
            .setView(kol)
            .setNegativeButton("Wróć") { _, _ -> wrocWybor?.invoke() ?: wyborProduktuChem(plik, kod, "", "") }
            .setCancelable(false)
            .create()
        lv.setOnItemClickListener { _, _, i, _ ->
            @Suppress("UNCHECKED_CAST")
            val p = (lv.tag as List<ProdChem>)[i]
            d.dismiss()
            zapiszRozpoznaneChem(plik, Triple(p.id, kod, p.nazwa), odczyt)
        }
        d.show()
    }

    // nowa substancja: nazwa, producent, UFI - z etykiety (co nie odczytane - podświetlone, do przepisania);
    //  przed zapisem sprawdza spis (nazwa, inne nazwy, UFI) - żeby ta sama substancja nie była w spisie dwa razy
    private fun nowyProduktChem(plik: File, kod: String, nazwa: String, odczyt: String) {
        val ufiOdcz = Regex("UFI:([A-Z0-9-]{19})").find(odczyt)?.groupValues?.get(1) ?: ""
        val prodOdcz = Regex("PROD:([^;]+)").find(odczyt)?.groupValues?.get(1)?.trim() ?: ""
        val kol = LinearLayout(this)
        kol.orientation = LinearLayout.VERTICAL
        fun pole(etyk: String, hint: String, wart: String, caps: Boolean): EditText {
            kol.addView(tekst(etyk, 13f, if (wart.isBlank()) pomaranczowy else szary, wart.isBlank()))
            val e = EditText(this)
            e.hint = hint
            e.setText(wart)
            e.inputType = InputType.TYPE_CLASS_TEXT or (if (caps) InputType.TYPE_TEXT_FLAG_CAP_CHARACTERS else InputType.TYPE_TEXT_FLAG_CAP_SENTENCES)
            if (wart.isBlank()) e.setHintTextColor(pomaranczowy)
            kol.addView(e)
            return e
        }
        val eN = pole("Nazwa handlowa" + if (nazwa.isBlank()) " - NIE ODCZYTANO, przepisz z etykiety" else " (odczytana - popraw, jeśli trzeba)", "Nazwa z etykiety", nazwa, false)
        val eP = pole("Producent / dostawca" + if (prodOdcz.isBlank()) " - przepisz z etykiety, jeśli jest" else "", "np. CHT, Archroma, Henkel", prodOdcz, false)
        val eU = pole("UFI" + if (ufiOdcz.isBlank()) " - NIE ODCZYTANO, przepisz z etykiety, jeśli jest" else " (odczytany)", "XXXX-XXXX-XXXX-XXXX", ufiOdcz, true)
        val sv = ScrollView(this)
        sv.addView(kol)
        val brak = listOfNotNull(if (nazwa.isBlank()) "nazwy" else null, if (ufiOdcz.isBlank()) "UFI" else null, if (prodOdcz.isBlank()) "producenta" else null)
        okno("Nowa substancja" + if (kod != "-") "  ($kod)" else "",
            (if (brak.isNotEmpty()) "Nie odczytano: " + brak.joinToString(", ") + " - uzupełnij z etykiety (UFI i producent pomagają znaleźć kartę i uniknąć duplikatów).\n" else "") +
                "Komputer najpierw sprawdzi spis - jeśli to ta sama substancja pod inną nazwą, nie doda jej drugi raz." +
                if (odczyt.isNotBlank()) "\nZ etykiety: " + odczyt.split(";").map { it.trim() }.filter { !it.startsWith("UFI:") && !it.startsWith("PROD:") && it.isNotBlank() }.joinToString("; ") else "",
            sv, listOf(
                Triple("✔  Zapisz", zielony) {
                    val n = eN.text.toString().trim()
                    val u = eU.text.toString().trim().uppercase().replace(" ", "")
                    val pr = eP.text.toString().trim().replace(";", ",").replace("|", " ")
                    val odczyt2 = (odczyt.split(";").map { it.trim() }.filter { it.isNotBlank() && !it.startsWith("UFI:") && !it.startsWith("PROD:") } +
                        listOfNotNull(if (u.replace("-", "").length == 16) "UFI:$u" else null, if (pr.isNotBlank()) "PROD:$pr" else null)).joinToString("; ")
                    val juz = takiSamChem(n, u)
                    if (juz != null) {
                        val gdzie = wydzialyProduktuChem(juz.id)
                        okno("Ta substancja jest już w spisie", juz.nazwa + "\nJest na: " + (if (gdzie.isEmpty()) "(bez wydziału)" else gdzie.joinToString(", ")) +
                            (if (u.replace("-", "").length == 16 && ufiChem[u.replace("-", "")] == juz.id) "\nTen sam UFI - to na pewno ten produkt." else ""), null, listOf(
                                Triple("✔  To ten - zapisz zdjęcia przy nim", zielony) { zapiszRozpoznaneChem(plik, Triple(juz.id, kod, juz.nazwa), odczyt2) },
                                Triple("To inny produkt - dodaj nowy", Color.rgb(106, 27, 154)) { zapiszRozpoznaneChem(plik, Triple(if (n.isEmpty()) -1 else 0, kod, n), odczyt2) },
                                Triple("Wróć", szary) { nowyProduktChem(plik, kod, n, odczyt2) }))
                    } else zapiszRozpoznaneChem(plik, Triple(if (n.isEmpty()) -1 else 0, kod, n), odczyt2)
                },
                Triple("Wróć", szary) { wrocWybor?.invoke() ?: wyborProduktuChem(plik, kod, "", nazwa) }))
    }

    private fun zapiszRozpoznaneChem(plik: File, cel: Triple<Int, String, String>, odczyt: String) {
        zapisKarty?.let { it(cel); return }
        zapiszZdjecieChem(cel, { plik.inputStream() }, "E", odczyt) { plik.delete() }
        dalejSerii?.let { nSeriiRecz++; it(); return }
        AlertDialog.Builder(this)
            .setTitle("Zapisano: " + cel.third.ifBlank { "do przypisania" })
            .setPositiveButton("Następne zdjęcie") { _, _ -> zdjecieRozpoznaj() }
            .setNegativeButton("Koniec", null)
            .show()
    }

    // ------------------------------------------------------------------
    //  SERIE ZDJĘĆ (nowoczesne okna):
    //   substancja: wydział -> aparat / galeria -> kolejne zdjęcia tego samego produktu -> Zakończ = zapis (1 produkt)
    //   karta charakterystyki: strony po kolei -> jeden plik karty na komputerze
    // ------------------------------------------------------------------
    private var kodSerii = ""
    private var ostatniKodSerii = ""
    private var wrocWybor: (() -> Unit)? = null

    // okno w nowoczesnym stylu: tytuł, opis, treść, kolorowe przyciski na całą szerokość
    private fun okno(tytul: String, opis: String?, tresc: View?, przyciski: List<Triple<String, Int, () -> Unit>>,
                     anuluj: (() -> Unit)? = null): AlertDialog {
        val kol = LinearLayout(this)
        kol.orientation = LinearLayout.VERTICAL
        kol.setPadding(dp(20), dp(20), dp(20), dp(16))
        val tlo = GradientDrawable()
        tlo.cornerRadius = dp(22).toFloat()
        tlo.setColor(Color.WHITE)
        kol.background = tlo
        kol.addView(tekst(tytul, 21f, Color.rgb(74, 20, 140), true))
        if (!opis.isNullOrBlank()) {
            val o = tekst(opis, 15f, szary)
            o.setPadding(0, dp(6), 0, dp(4))
            kol.addView(o)
        }
        if (tresc != null) {
            val p = LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, LinearLayout.LayoutParams.WRAP_CONTENT)
            p.topMargin = dp(10)
            kol.addView(tresc, p)
        }
        val d = AlertDialog.Builder(this).setView(kol).setCancelable(anuluj != null).create()
        for ((t, k, a) in przyciski) {
            val b = przycisk(t, k, 17f) { d.dismiss(); a() }
            val p = LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, dp(58))
            p.topMargin = dp(8)
            kol.addView(b, p)
        }
        if (anuluj != null) d.setOnCancelListener { anuluj() }
        d.window?.setBackgroundDrawable(android.graphics.drawable.ColorDrawable(Color.TRANSPARENT))
        d.show()
        return d
    }

    private val koloryWydz = intArrayOf(Color.rgb(21, 101, 192), Color.rgb(0, 121, 107), Color.rgb(106, 27, 154), Color.rgb(230, 81, 0),
        Color.rgb(46, 125, 50), Color.rgb(173, 20, 87), Color.rgb(69, 90, 100), Color.rgb(198, 40, 40))

    private fun startSeriiSubstancji(galeria: Boolean = false) {
        zakonczSerie()
        wybierzWydzialSerii(galeria)
    }

    // 1. wydział (kafelki, wszystkie wydziały z komputera)
    private fun wybierzWydzialSerii(galeria: Boolean = false) {
        val wsz = wszystkieWydzChem.ifEmpty { wydzialyChem.map { Pair(it, "") } }
        val siatka = LinearLayout(this)
        siatka.orientation = LinearLayout.VERTICAL
        var d: AlertDialog? = null
        fun wybrano(kod: String) {
            d?.dismiss()
            kodSerii = kod
            if (kod != "-") ostatniKodSerii = kod
            trybSerii = 1
            typZdjeciaChem = "E"
            if (galeria) otworzGalerieSerii() else zrodloSerii()
        }
        fun kafel(t: String, kolor: Int, akcja: () -> Unit): Button {
            val b = przycisk(t, kolor, 15f) { akcja() }
            b.minHeight = dp(70)
            return b
        }
        if (ostatniKodSerii.isNotEmpty()) {
            val nz = wsz.firstOrNull { it.first == ostatniKodSerii }?.second ?: ""
            val b = kafel("↻  Ten sam: $ostatniKodSerii" + if (nz.isNotBlank()) "  -  $nz" else "", Color.rgb(74, 20, 140)) { wybrano(ostatniKodSerii) }
            siatka.addView(b, LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, LinearLayout.LayoutParams.WRAP_CONTENT))
        }
        var i = 0
        while (i < wsz.size) {
            val w = wiersz()
            for (j in 0..1) {
                if (i + j < wsz.size) {
                    val (k, n) = wsz[i + j]
                    w.addView(kafel(k + if (n.isNotBlank()) "\n" + n else "", koloryWydz[(i + j) % koloryWydz.size]) { wybrano(k) }, lp(1f, if (j == 1) 6 else 0))
                } else w.addView(View(this), lp(1f, 6))
            }
            val p = LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, LinearLayout.LayoutParams.WRAP_CONTENT)
            p.topMargin = dp(6)
            siatka.addView(w, p)
            i += 2
        }
        val w2 = wiersz()
        w2.addView(kafel("✎  Inny - wpiszę kod", Color.rgb(96, 125, 139)) {
            d?.dismiss()
            val e = EditText(this)
            e.hint = "Kod wydziału, np. DH"
            e.inputType = InputType.TYPE_CLASS_TEXT or InputType.TYPE_TEXT_FLAG_CAP_CHARACTERS
            okno("Kod wydziału", null, e, listOf(
                Triple("OK", zielony) { val k = e.text.toString().trim(); if (k.isEmpty()) wybierzWydzialSerii(galeria) else wybrano(k) },
                Triple("Wróć", szary) { wybierzWydzialSerii(galeria) }))
        }, lp(1f))
        w2.addView(kafel("Nie wiem /\nbez wydziału", Color.rgb(120, 144, 156)) { wybrano("-") }, lp(1f, 6))
        val p2 = LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, LinearLayout.LayoutParams.WRAP_CONTENT)
        p2.topMargin = dp(10)
        siatka.addView(w2, p2)
        val sv = ScrollView(this)
        sv.addView(siatka)
        sv.layoutParams = LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, (resources.displayMetrics.heightPixels * 0.6).toInt())
        val ramka = LinearLayout(this)
        ramka.addView(sv, LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, (resources.displayMetrics.heightPixels * 0.6).toInt()))
        d = okno("Z jakiego wydziału?", "Najpierw wydział, potem zdjęcia jednego produktu.", ramka,
            listOf(Triple("Anuluj", szary) { zakonczSerie() }))
    }

    // 2. aparat albo galeria
    private fun zrodloSerii() {
        okno("Zdjęcie produktu" + if (kodSerii != "-") "  ($kodSerii)" else "",
            "Zrób zdjęcie etykiety albo wybierz zdjęcia z galerii (kilka zdjęć = ten sam produkt).", null, listOf(
                Triple("📷  Zrób zdjęcie", Color.rgb(106, 27, 154)) { zrobZdjecieChem() },
                Triple("🖼  Z galerii", Color.rgb(0, 121, 107)) { otworzGalerieSerii() },
                Triple("Anuluj", szary) { zakonczSerie() }))
    }

    private fun otworzGalerieSerii() {
        galeriaSerii.launch(PickVisualMediaRequest(ActivityResultContracts.PickVisualMedia.ImageOnly))
    }

    // cel = produkt z listy "bez kart"; null = produkt rozpozna z karty
    private fun startSeriiKarty(cel: Triple<Int, String, String>?, galeria: Boolean = false) {
        zakonczSerie()
        trybSerii = if (cel != null) 2 else 3
        kartaCel = cel
        typZdjeciaChem = "K"
        if (galeria) {
            Toast.makeText(this, "Wybierz strony karty po kolei (1. strona z nazwą produktu)", Toast.LENGTH_LONG).show()
            otworzGalerieSerii()
            return
        }
        okno("Karta charakterystyki", (if (cel != null) cel.third + "\n" else "") + "Zrób zdjęcia stron po kolei (1. strona z nazwą produktu) albo wybierz je z galerii.", null, listOf(
            Triple("📷  Zrób zdjęcie strony 1", Color.rgb(198, 40, 40)) { zrobZdjecieChem() },
            Triple("🖼  Z galerii", Color.rgb(0, 121, 107)) { otworzGalerieSerii() },
            Triple("Anuluj", szary) { zakonczSerie() }))
    }

    private fun zakonczSerie() {
        for (z in seriaChem) if (!z.zrobione) z.plik.delete()      // zrobione - zapisywane w tle, plik kasuje zapis
        seriaChem.clear()
        trybSerii = 0
        kartaCel = null
        dalejSerii = null
        zapisKarty = null
        wrocWybor = null
    }

    private fun dodajDoSerii(f: File, pytaj: Boolean = true) {
        val kopia = if (f.name.startsWith("seria_")) f else File(cacheDir, "seria_${System.currentTimeMillis()}.jpg")
        if (kopia != f && !f.renameTo(kopia)) { f.copyTo(kopia, true); f.delete() }
        val z = ZdjSerii(kopia)
        seriaChem.add(z)
        ton?.startTone(ToneGenerator.TONE_PROP_BEEP, 120)
        // napis czytany od razu w tle (substancja - każde zdjęcie, karta - pierwsze 2 strony)
        if (trybSerii == 1 || (trybSerii == 3 && seriaChem.size <= 2)) czytajNapis(z) else z.gotowe = true
        if (pytaj) pytajSerie()
    }

    private fun czytajNapis(z: ZdjSerii) {
        watekKamery.execute {
            fun wynik(w: com.google.mlkit.vision.text.Text) {
                z.tekst = w.text
                z.nazwa = w.textBlocks.flatMap { it.lines }.filter { l -> l.text.count { it.isLetter() } >= 3 }
                    .maxByOrNull { it.boundingBox?.height() ?: 0 }?.text?.trim() ?: ""
            }
            // 1. próba: pełne zdjęcie z pliku (ML Kit sam obraca wg EXIF); 2. próba: pomniejszona bitmapa
            fun proba2() {
                watekKamery.execute {
                    val bmp = try { wczytajObraz({ z.plik.inputStream() }, 1600) } catch (e: Exception) { null }
                    if (bmp == null) { z.gotowe = true; return@execute }
                    rozpoznawanie.process(InputImage.fromBitmap(bmp, 0))
                        .addOnSuccessListener { w -> wynik(w); z.gotowe = true }
                        .addOnFailureListener { z.gotowe = true }
                }
            }
            try {
                rozpoznawanie.process(InputImage.fromFilePath(this, Uri.fromFile(z.plik)))
                    .addOnSuccessListener { w -> wynik(w); if (z.tekst.isBlank()) proba2() else z.gotowe = true }
                    .addOnFailureListener { proba2() }
            } catch (e: Exception) { proba2() }
        }
    }

    // po każdym zdjęciu: miniatury + kolejne / galeria / zakończ / usuń ostatnie
    private fun pytajSerie() {
        val n = seriaChem.size
        val karta = trybSerii != 1
        val pas = LinearLayout(this)
        pas.orientation = LinearLayout.HORIZONTAL
        for (z in seriaChem) {
            val iv = ImageView(this)
            iv.scaleType = ImageView.ScaleType.CENTER_CROP
            try { iv.setImageBitmap(wczytajObraz({ z.plik.inputStream() }, 300)) } catch (e: Exception) {}
            val p = LinearLayout.LayoutParams(dp(84), dp(110))
            p.rightMargin = dp(6)
            pas.addView(iv, p)
        }
        val hs = HorizontalScrollView(this)
        hs.addView(pas)
        okno(if (karta) "Karta - stron: $n" else "Produkt - zdjęć: $n" + if (kodSerii != "-") "  ($kodSerii)" else "",
            if (karta) "Następna strona tej samej karty albo zakończ." else "Kolejne zdjęcie TEGO SAMEGO produktu albo zakończ - zapisze się samo.",
            hs, listOf(
                Triple(if (karta) "📷  Następna strona" else "📷  Kolejne zdjęcie", Color.rgb(106, 27, 154)) { zrobZdjecieChem() },
                Triple("🖼  Dodaj z galerii", Color.rgb(0, 121, 107)) { otworzGalerieSerii() },
                Triple("✔  Zakończ - zapisz", zielony) { koniecSerii() },
                Triple("✖  Usuń ostatnie", Color.rgb(120, 144, 156)) {
                    seriaChem.removeLastOrNull()?.plik?.delete()
                    if (seriaChem.isEmpty()) { if (karta) zakonczSerie() else zrodloSerii() } else pytajSerie()
                }))
    }

    private fun koniecSerii() {
        if (seriaChem.isEmpty()) { zakonczSerie(); return }
        when (trybSerii) {
            1 -> zakonczProdukt()
            2 -> kartaCel?.let { zapiszStronyKarty(it) } ?: zakonczSerie()
            else -> rozpoznajKarte()
        }
    }

    // wszystkie zdjęcia = jeden produkt: napis z wszystkich zdjęć -> produkt ze spisu (pewny - sam), inaczej jedno pytanie
    private fun zakonczProdukt() {
        if (!seriaChem.all { it.gotowe }) {
            Toast.makeText(this, "Czytam etykietę...", Toast.LENGTH_SHORT).show()
            Handler(Looper.getMainLooper()).postDelayed({ zakonczProdukt() }, 600)
            return
        }
        val kod = kodSerii.ifBlank { "-" }
        val tekst = seriaChem.joinToString("\n") { it.tekst }
        val nazwa = seriaChem.map { it.nazwa }.firstOrNull { it.isNotBlank() } ?: ""
        val kand = if (tekst.isNotBlank()) dopasujChem(tekst, kod) else emptyList()
        val odczyt = if (tekst.isNotBlank()) odczytEtykiety(tekst) else ""
        val pewny = kand.isNotEmpty() && (kand[0].third >= 2.0 || (kand[0].third >= 1.0 && (kand.size < 2 || kand[1].third < 1.0)))
        if (pewny) {
            wynikSprawdzeniaChem(Triple(kand[0].first, kod, kand[0].second), kod, tekst, nazwa, odczyt, kand)
            return
        }
        wyborProduktuSerii(kod, tekst, nazwa, odczyt, kand, false)
    }

    // produkt rozpoznany na pewno: jest na tym wydziale / jest na innym (dopisz) - z miniaturą
    private fun wynikSprawdzeniaChem(cel: Triple<Int, String, String>, kod: String, tekst: String, nazwa: String, odczyt: String,
                                    kand: List<Triple<Int, String, Double>>) {
        if (kod == "-") { zapiszSerieProduktu(cel, odczyt); return }
        val gdzie = wydzialyProduktuChem(cel.first)
        val p = listaChem.firstOrNull { it.id == cel.first }
        val maZdj = listaChem.any { it.id == cel.first && it.maZdj }
        val iv = ImageView(this)
        iv.adjustViewBounds = true
        iv.maxHeight = dp(170)
        try { iv.setImageBitmap(wczytajObraz({ seriaChem.first().plik.inputStream() }, 600)) } catch (e: Exception) {}
        val inny = Triple("❓  To inny produkt...", Color.rgb(96, 125, 139)) { wyborProduktuSerii(kod, tekst, nazwa, odczyt, kand, false) }
        val usun = Triple("✖  Nie zapisuj (usuń zdjęcia)", Color.rgb(120, 144, 156)) { zakonczSerie() }
        val stanKarty = if (p != null && brakKarty(p)) "\nKarta: " + p.stan.lowercase() + " - możesz od razu zrobić zdjęcie karty (Braki na wydziale)." else ""
        if (gdzie.contains(kod)) {
            okno("✔  Jest już w spisie na $kod", cel.third + (if (gdzie.size > 1) "\nTakże na: " + gdzie.filter { it != kod }.joinToString(", ") else "") +
                "\n" + (if (maZdj) "Zdjęcie etykiety już jest w bazie." else "W bazie nie ma jeszcze zdjęcia etykiety - zapisz je.") + stanKarty,
                iv, listOf(
                    Triple(if (maZdj) "📷  Zapisz zdjęcia mimo to" else "📷  Zapisz zdjęcia przy produkcie", zielony) { zapiszSerieProduktu(cel, odczyt) },
                    usun, inny))
        } else {
            okno("Jest w spisie - na innym wydziale", cel.third + "\nJest na: " + (if (gdzie.isEmpty()) "(bez wydziału)" else gdzie.joinToString(", ")) +
                "\nNie ma go jeszcze na $kod.", iv, listOf(
                    Triple("✔  Dopisz do $kod (ze zdjęciami)", zielony) { zapiszSerieProduktu(cel, odczyt) },
                    inny, usun))
        }
    }

    // wybór produktu (substancja albo karta) - nowoczesne okno z miniaturą
    private fun wyborProduktuSerii(kod: String, tekst: String, nazwa: String, odczyt: String,
                                   kand: List<Triple<Int, String, Double>>, karta: Boolean) {
        val zapisz: (Triple<Int, String, String>) -> Unit = { cel ->
            if (karta) zapiszStronyKarty(Triple(cel.first, cel.second.ifBlank { "-" }, cel.third)) else zapiszSerieProduktu(cel, odczyt)
        }
        zapisKarty = zapisz
        wrocWybor = { wyborProduktuSerii(kod, tekst, nazwa, odczyt, kand, karta) }
        val plik = seriaChem.first().plik
        val iv = ImageView(this)
        iv.adjustViewBounds = true
        iv.maxHeight = dp(180)
        try { iv.setImageBitmap(wczytajObraz({ plik.inputStream() }, 600)) } catch (e: Exception) {}
        val przyc = mutableListOf<Triple<String, Int, () -> Unit>>()
        val nowyP = Triple("✎  " + (if (kand.isEmpty() && !karta) "Dodaj jako NOWĄ substancję" else "Nowy produkt") + if (nazwa.isNotBlank()) ": " + nazwa.take(30) else "",
            Color.rgb(106, 27, 154)) { nowyProduktChem(plik, kod, nazwa, odczyt) }
        if (kand.isEmpty()) przyc.add(nowyP)
        for (k in kand) {
            val gdzie = wydzialyProduktuChem(k.first)
            val jest = gdzie.contains(kod)
            przyc.add(Triple((if (jest || kod == "-") "✔  " else "+  ") + k.second.take(36) +
                (if (gdzie.isNotEmpty()) "\n(jest na: " + gdzie.joinToString(", ") + (if (!jest && kod != "-") " - dopisz $kod)" else ")") else ""),
                Color.rgb(21, 101, 192)) { zapisz(Triple(k.first, kod, k.second)) })
        }
        przyc.add(Triple("🔎  Wybierz z całego spisu", Color.rgb(0, 121, 107)) { wybierzZeSpisuChem(plik, kod, odczyt) })
        if (kand.isNotEmpty()) przyc.add(nowyP)
        if (!karta) przyc.add(Triple("⏳  Nie wiem - przypiszę na komputerze", pomaranczowy) { zapisz(Triple(-1, kod, nazwa)) })
        przyc.add(Triple("✖  Usuń zdjęcia", Color.rgb(120, 144, 156)) { zakonczSerie() })
        val tyt = when {
            tekst.isBlank() -> "Nie odczytano napisu"
            kand.isEmpty() && !karta -> "Nie ma w spisie - nowa substancja"
            kand.isEmpty() -> "Nie ma w spisie"
            else -> "Który to produkt?"
        }
        okno(tyt, (if (nazwa.isNotBlank()) "Odczytano: $nazwa\n" else "") + (if (odczyt.isNotBlank() && !karta) "Z etykiety: $odczyt" else ""), iv, przyc)
    }

    // zapis wszystkich zdjęć serii przy jednym produkcie
    private fun zapiszSerieProduktu(cel: Triple<Int, String, String>, odczyt: String) {
        val pliki = seriaChem.map { it.plik }.filter { it.exists() }
        seriaChem.forEach { it.zrobione = true }
        seriaChem.clear()
        zapisKarty = null
        wrocWybor = null
        for (f in pliki) zapiszZdjecieChem(cel, { f.inputStream() }, "E", odczyt) { f.delete() }
        val kod = cel.second
        trybSerii = 0
        val polacz = tloWidziane() || komputerWidziany()
        okno("✔  Zapisano", (if (cel.first == -1) "Do przypisania na komputerze" else cel.third.ifBlank { "nowy produkt" }) +
            "\nZdjęć: ${pliki.size}" + (if (kod != "-") ", wydział $kod" else "") +
            "\n" + (if (polacz) "Program BHP otwarty - trafi do bazy za chwilę." else "Trafi do bazy sam, gdy otworzysz Program BHP."),
            null, listOf(
                Triple("📷  Następny produkt", Color.rgb(106, 27, 154)) { startSeriiSubstancji() },
                Triple("Gotowe", szary) {}))
    }

    // karta znanego produktu - wszystkie strony jako jedna seria (komputer złoży je w PDF karty)
    private fun zapiszStronyKarty(cel: Triple<Int, String, String>) {
        val pliki = seriaChem.map { it.plik }.filter { it.exists() }
        val seria = System.currentTimeMillis().toString()
        val n = pliki.size
        seriaChem.forEach { it.zrobione = true }
        seriaChem.clear()
        trybSerii = 0
        zapisKarty = null
        wrocWybor = null
        pliki.forEachIndexed { i, f ->
            zapiszZdjecieChem(cel, { f.inputStream() }, "K", "SERIA:$seria STRONA:${i + 1}/$n") { f.delete() }
        }
        okno("✔  Karta zapisana", cel.third.ifBlank { "nowy produkt" } + "\nStron: $n - komputer złoży je w jeden plik karty i zapisze w bazie.",
            null, listOf(Triple("OK", zielony) {}))
    }

    // karta bez wskazanego produktu - nazwa z 1. strony karty
    private fun rozpoznajKarte() {
        if (!seriaChem.take(2).all { it.gotowe }) {
            Toast.makeText(this, "Czytam kartę...", Toast.LENGTH_SHORT).show()
            Handler(Looper.getMainLooper()).postDelayed({ rozpoznajKarte() }, 600)
            return
        }
        val tekst = seriaChem.take(2).joinToString("\n") { it.tekst }
        val m = Regex("""(?i)(nazwa handlowa|nazwa produktu|identyfikator produktu|product name)[^\n]*\n?\s*[:.-]?\s*([^\n]{3,60})""").find(tekst)
        val nazwa = m?.groupValues?.get(2)?.trim()?.trimStart(':', '-', ' ') ?: seriaChem.first().nazwa
        val kod = (if (trybChem == 1) wydzialChem() else "").ifBlank { "-" }
        val kand = if (tekst.isNotBlank()) dopasujChem(tekst, kod) else emptyList()
        wyborProduktuSerii(kod, tekst, nazwa, "", kand, true)
    }

    // ------------------------------------------------------------------
    //  WYNIKI Z KOMPUTERA (co zrobił ze zdjęciami)
    // ------------------------------------------------------------------
    private fun wynikiChem(): List<String> {
        val f = File(folderChem, "wyniki.txt")
        return if (f.exists()) f.readLines(Charsets.UTF_8).filter { it.isNotBlank() } else emptyList()
    }

    private fun pokazOstatnieWynikiChem() {
        if (!::tWynikiChem.isInitialized) return
        val w = wynikiChem().take(2)
        tWynikiChem.text = if (w.isEmpty()) "" else w.joinToString("\n") + "   (dotknij - więcej)"
        tWynikiChem.visibility = if (w.isEmpty()) View.GONE else View.VISIBLE
    }

    private fun pokazWynikiChem() {
        val w = wynikiChem()
        if (w.isEmpty()) return
        AlertDialog.Builder(this).setTitle("Zapisane w bazie").setMessage(w.take(40).joinToString("\n"))
            .setPositiveButton("Zamknij", null).show()
    }

    // serwer: POST /chemia_wyniki - linie tekstu, najnowsze na górze (zostaje 60)
    // serwer: POST /chemia_prosba "id|kod wydziału|nazwa" - Program BHP (okno produktu) prosi o zdjęcie etykiety
    override fun chemiaProsba(tekst: String): String {
        val p = tekst.trim().split("|")
        val id = p.getOrNull(0)?.trim()?.toIntOrNull() ?: return "BLAD|brak id produktu"
        if (id <= 0) return "BLAD|zły produkt"
        val kod = polskie(p.getOrElse(1) { "-" }.trim()).ifEmpty { "-" }
        val nazwa = polskie(p.getOrElse(2) { "" }.trim())
        runOnUiThread { prosbaZdjeciaChem(id, kod, nazwa) }
        return "OK"
    }

    private fun prosbaZdjeciaChem(id: Int, kod: String, nazwa: String) {
        if (trybSerii != 0) {
            Toast.makeText(this, "Najpierw zakończ serię zdjęć - potem kliknij jeszcze raz w komputerze", Toast.LENGTH_LONG).show()
            return
        }
        try { oknoProsbyChem?.dismiss() } catch (e: Exception) {}
        ton?.startTone(ToneGenerator.TONE_PROP_BEEP2, 400)
        val opcje = arrayOf("\uD83D\uDCF7  Zrób zdjęcie etykiety", "\uD83D\uDDBC  Wybierz z galerii (kilka)")
        oknoProsbyChem = AlertDialog.Builder(this)
            .setTitle("Program BHP prosi o zdjęcie:\n$nazwa")
            .setItems(opcje) { _, k ->
                celZdjecia = Triple(id, kod, nazwa)
                typZdjeciaChem = "E"
                if (k == 0) {
                    zProsbyChem = true
                    zrobZdjecieChem()
                } else {
                    zProsbyChem = false
                    galeriaChem.launch(PickVisualMediaRequest(ActivityResultContracts.PickVisualMedia.ImageOnly))
                }
            }
            .setNegativeButton("Anuluj", null)
            .create()
        oknoProsbyChem?.show()
    }

    override fun chemiaWyniki(tekst: String) {
        val godz = java.text.SimpleDateFormat("HH:mm", java.util.Locale.getDefault()).format(java.util.Date())
        val nowe = tekst.replace("\r", "").split("\n").filter { it.isNotBlank() }.map { "$godz  " + polskie(it.trim()) }
        if (nowe.isEmpty()) return
        val wsz = (nowe + wynikiChem()).take(60)
        try { File(folderChem, "wyniki.txt").writeText(wsz.joinToString("\n"), Charsets.UTF_8) } catch (e: Exception) {}
        runOnUiThread {
            pokazOstatnieWynikiChem()
            if (tryb == "CHEMIA") {
                Toast.makeText(this, "✔ W bazie: " + nowe.first().substringAfter("  "), Toast.LENGTH_LONG).show()
                ton?.startTone(ToneGenerator.TONE_PROP_BEEP2, 200)
            }
        }
    }

    // serwer: GET /stan - Program BHP odpytuje w tle i decyduje, co wysłać / zabrać
    //  "STAN|tryb|wersja spisu chemii|zdjęć chemii|wersja listy maszyn|połączeń maszyn|wersja spraw wypadkowych|zdjęć wypadków"
    override fun stan(): String {
        ostatnieTlo = SystemClock.elapsedRealtime()
        runOnUiThread { pokazStan() }
        return "STAN|$tryb|$wersjaListyChem|${zdjeciaChem().size}|$wersjaListyM|${powiazaniaMasz().size}|$wersjaSprawWyp|${plikiZdjec().size}" +
            "|${idListyKom.ifBlank { "0" }}|${licznikOcenKom()}|${wersjaKon.ifBlank { "0" }}|${ileOdpKon()}" +
            "|${idListyZap.ifBlank { "0" }}|${licznikDecZap()}|${wersjaAud.ifBlank { "0" }}|${ileGotowychAud()}" +
            "|${wersjaWsk.ifBlank { "0" }}"
    }

    private fun zrobZdjecieChem() {
        if (ContextCompat.checkSelfPermission(this, Manifest.permission.CAMERA) != PackageManager.PERMISSION_GRANTED) {
            prosbaKameraChem.launch(Manifest.permission.CAMERA)
            return
        }
        try {
            val f = File(cacheDir, "aparat_chemia.jpg")
            if (f.exists()) f.delete()
            plikAparatu = f
            val uri = FileProvider.getUriForFile(this, "$packageName.pliki", f)
            aparatChem.launch(uri)
        } catch (e: Exception) {
            Toast.makeText(this, "Nie udało się otworzyć aparatu: ${e.message}", Toast.LENGTH_LONG).show()
        }
    }

    private fun zapiszZdjecieChem(cel: Triple<Int, String, String>, otworz: () -> java.io.InputStream?, typ: String = "E", odczyt: String = "", potem: () -> Unit) {
        watekKamery.execute {
            var ok = false
            try {
                val bmp = wczytajObraz(otworz, 1800)
                if (bmp != null) {
                    val nr = (zdjeciaChem().maxOfOrNull { it.first } ?: 0) + 1
                    FileOutputStream(File(folderChem, "ch_$nr.jpg")).use { bmp.compress(Bitmap.CompressFormat.JPEG, 85, it) }
                    File(folderChem, "ch_$nr.txt").writeText("${cel.first}|${cel.second}|${cel.third.replace("|", " ")}|$typ|${odczyt.replace("|", " ").replace("\n", " ")}", Charsets.UTF_8)
                    ok = true
                }
            } catch (e: Exception) {
            }
            potem()
            runOnUiThread {
                if (ok) ton?.startTone(ToneGenerator.TONE_PROP_BEEP, 120)
                else Toast.makeText(this, "Nie udało się zapisać zdjęcia", Toast.LENGTH_LONG).show()
                if (tryb == "CHEMIA") ustawWydzialyChem()
            }
        }
    }

    private fun podgladZdjecChem(id: Int, kod: String) {
        val pliki = zdjeciaChem().filter { val o = opisZdjeciaChem(it.first); o.getOrNull(0) == id.toString() && o.getOrNull(1) == kod }
        if (pliki.isEmpty()) return
        val kol = LinearLayout(this)
        kol.orientation = LinearLayout.VERTICAL
        for ((_, f) in pliki) {
            val iv = ImageView(this)
            iv.adjustViewBounds = true
            iv.scaleType = ImageView.ScaleType.FIT_CENTER
            try { iv.setImageBitmap(wczytajObraz({ f.inputStream() }, 1200)) } catch (e: Exception) {}
            val p = LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, LinearLayout.LayoutParams.WRAP_CONTENT)
            p.bottomMargin = dp(8)
            kol.addView(iv, p)
        }
        val sv = ScrollView(this)
        sv.addView(kol)
        AlertDialog.Builder(this).setView(sv).setPositiveButton("Zamknij", null).show()
    }

    private fun usunZdjecieChem(nr: Int) {
        File(folderChem, "ch_$nr.jpg").delete()
        File(folderChem, "ch_$nr.txt").delete()
    }

    // serwer: GET /chemia_zdjecia
    override fun chemiaZdjecia(): String {
        val l = zdjeciaChem()
        return "CHZ|" + l.size + l.joinToString("") {
            val o = opisZdjeciaChem(it.first)
            "\n${it.first}|${o.getOrElse(0) { "0" }}|${naKomputer(o.getOrElse(1) { "" })}|${naKomputer(o.getOrElse(2) { "" })}|${o.getOrElse(3) { "E" }}|${naKomputer(o.getOrElse(4) { "" })}"
        }
    }

    // serwer: GET /chemia_zdjecie?nr=N
    override fun chemiaZdjecie(nr: Int): ByteArray? {
        val f = File(folderChem, "ch_$nr.jpg")
        return if (f.exists()) f.readBytes() else null
    }

    // serwer: POST /chemia_odebrane "nr,nr" - komputer zapisał zdjęcia
    override fun chemiaOdebrane(tekst: String) {
        val wysl = wyslaneChem().toMutableSet()
        for (t in tekst.split(",")) {
            val nr = t.trim().toIntOrNull() ?: continue
            val o = opisZdjeciaChem(nr)
            if ((o.getOrNull(0)?.toIntOrNull() ?: 0) > 0) wysl.add("${o[0]}|${o.getOrElse(1) { "" }}")
            usunZdjecieChem(nr)
        }
        try { File(folderChem, "wyslane.txt").writeText(wysl.joinToString("\n"), Charsets.UTF_8) } catch (e: Exception) {}
        runOnUiThread {
            if (tryb == "CHEMIA") {
                ustawWydzialyChem()
                Toast.makeText(this, "✔ Komputer pobrał zdjęcia etykiet", Toast.LENGTH_LONG).show()
                ton?.startTone(ToneGenerator.TONE_PROP_BEEP2, 300)
            }
        }
    }

    // ------------------------------------------------------------------
    //  MASZYNY - POMIARY
    //  POST /maszyny: "MSL|data" + linie "Z|idZ|kod|nazwa|typ|nr inw|idM|opis maszyny|poza"
    //                                 i "M|idM|kod|nr inw|nr wewn|nazwa|typ|miejsce"
    //  GET /maszyny_powiazania -> "MSP|n" + linie "idZ|P|idM" / "idZ|R|idM,idM" / "idZ|X|"
    //  POST /maszyny_odebrane "idZ,idZ" - komputer zapisał
    // ------------------------------------------------------------------
    private fun zbudujMaszyny() {
        ekranMasz = LinearLayout(this)
        ekranMasz.orientation = LinearLayout.VERTICAL
        ekranMasz.setPadding(dp(12), dp(12), dp(12), dp(12))
        ekranMasz.setBackgroundColor(Color.rgb(245, 248, 252))
        val grafit = Color.rgb(69, 90, 100)

        val w1 = wiersz()
        w1.addView(przycisk("\u2190 Maszyny", szary) { pokazMaszynyMenu() })
        w1.addView(tekst("  Maszyny - pomiary", 22f, grafit, true), lp(1f))
        w1.addView(przycisk("Zakończ", czerwony) { zakoncz() })
        ekranMasz.addView(w1)
        tKomputerMasz = tekst("", 13f, szary)
        tKomputerMasz.setPadding(0, dp(6), 0, dp(4))
        ekranMasz.addView(tKomputerMasz)

        val w2 = wiersz()
        w2.addView(tekst("Wydział: ", 16f, szary, true))
        spWydzMasz = Spinner(this)
        w2.addView(spWydzMasz, lp(1f))
        bTylkoMasz = przycisk("Do połączenia", pomaranczowy, 13f) {
            wszystkieMasz = !wszystkieMasz
            pokazListeMasz()
        }
        w2.addView(bTylkoMasz, lp(1f, 6))
        ekranMasz.addView(w2)
        spWydzMasz.onItemSelectedListener = object : AdapterView.OnItemSelectedListener {
            override fun onItemSelected(parent: AdapterView<*>?, view: View?, position: Int, id: Long) = pokazListeMasz()
            override fun onNothingSelected(parent: AdapterView<*>?) {}
        }
        tStanMasz = tekst("", 14f, szary, true)
        tStanMasz.gravity = Gravity.CENTER
        tStanMasz.setPadding(0, dp(6), 0, dp(6))
        ekranMasz.addView(tStanMasz)
        val przew = ScrollView(this)
        listaMaszWidok = LinearLayout(this)
        listaMaszWidok.orientation = LinearLayout.VERTICAL
        przew.addView(listaMaszWidok)
        ekranMasz.addView(przew, LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, 0, 1f))
        wczytajListeMaszZPliku()
    }

    // ---- menu Maszyny: pomiary (dopasowanie maszyn) i kontrola maszyny
    private lateinit var ekranMaszMenu: LinearLayout
    private lateinit var tKomputerMaszMenu: TextView

    private fun zbudujMaszynyMenu() {
        val kolor = Color.rgb(69, 90, 100)
        ekranMaszMenu = LinearLayout(this)
        ekranMaszMenu.orientation = LinearLayout.VERTICAL
        ekranMaszMenu.setPadding(dp(18), dp(18), dp(18), dp(18))
        ekranMaszMenu.setBackgroundColor(Color.rgb(245, 248, 252))
        val w1 = wiersz()
        w1.addView(przycisk("\u2190 Menu", szary) { pokazStart() })
        w1.addView(tekst("  Maszyny", 24f, kolor, true), lp(1f))
        w1.addView(przycisk("Zakończ", czerwony) { zakoncz() })
        ekranMaszMenu.addView(w1)
        tKomputerMaszMenu = tekst("", 14f, szary)
        tKomputerMaszMenu.setPadding(0, dp(10), 0, dp(4))
        ekranMaszMenu.addView(tKomputerMaszMenu)
        ekranMaszMenu.addView(przycisk("Pomiary - dopasowanie maszyn\n(kod maszyny do pomiaru)", kolor, 20f) { pokazMaszyny() }, lpWysoki(14))
        ekranMaszMenu.addView(przycisk("Kontrola maszyny\n(wstępna, okresowa, specjalna)", Color.rgb(0, 121, 107), 20f) { pokazKontrole() }, lpWysoki(12))
    }

    private fun pokazMaszynyMenu() {
        zatrzymajKamere()
        tryb = "MASZYNY_MENU"
        setContentView(ekranMaszMenu)
        val pol = tloWidziane() || komputerWidziany()
        tKomputerMaszMenu.text = if (pol) "\u2714 Program BHP otwarty - dane wymieniają się same" else "Program BHP zamknięty / brak połączenia - zmiany poczekają w telefonie"
        tKomputerMaszMenu.setTextColor(if (pol) zielony else pomaranczowy)
        pokazStan()
    }

    private fun pokazMaszyny() {
        zatrzymajKamere()
        tryb = "MASZYNY"
        setContentView(ekranMasz)
        ustawWydzialyMasz()
        pokazStan()
    }

    private fun wczytajListeMaszZPliku() {
        val f = File(folderMasz, "lista.txt")
        if (f.exists()) try { przetworzListeMasz(f.readText(Charsets.UTF_8)) } catch (e: Exception) {}
    }

    private fun przetworzListeMasz(tekst: String) {
        val linie = tekst.replace("\r", "").split("\n")
        if (linie.isEmpty() || !linie[0].startsWith("MSL|")) return
        val z = mutableListOf<ZrodloM>()
        val m = mutableListOf<MaszynaK>()
        for (l in linie.drop(1)) {
            val p = l.split("|").map { polskie(it.trim()) }
            if (p.size >= 9 && p[0] == "Z") {
                val id = p[1].toIntOrNull() ?: continue
                z.add(ZrodloM(id, p[2], p[3], p[4], p[5], p[6].toIntOrNull() ?: 0, p[7], p[8] == "1"))
            } else if (p.size >= 8 && p[0] == "M") {
                val id = p[1].toIntOrNull() ?: continue
                m.add(MaszynaK(id, p[2], p[3], p[4], p[5], p[6], p[7]))
            }
        }
        zrodlaM = z
        kartotekaM = m
        val nag = linie[0].split("|")
        dataListyM = nag.getOrElse(1) { "" }.trim()
        wersjaListyM = nag.getOrElse(2) { "" }.trim()
    }

    // serwer: POST /maszyny
    override fun maszyny(tekst: String) {
        try { File(folderMasz, "lista.txt").writeText(tekst, Charsets.UTF_8) } catch (e: Exception) {}
        przetworzListeMasz(tekst)
        try { File(folderMasz, "wyslane.txt").delete() } catch (e: Exception) {}
        runOnUiThread {
            if (tryb == "MASZYNY") ustawWydzialyMasz()
            if (tryb == "MASZYNY") Toast.makeText(this, "Lista maszyn z komputera zaktualizowana", Toast.LENGTH_SHORT).show()
        }
    }

    private fun powiazaniaMasz(): MutableMap<Int, Pair<String, String>> {
        val wyn = linkedMapOf<Int, Pair<String, String>>()
        val f = File(folderMasz, "powiazania.txt")
        if (f.exists()) for (l in f.readLines(Charsets.UTF_8)) {
            val p = l.split("|")
            val id = p.getOrNull(0)?.toIntOrNull() ?: continue
            wyn[id] = Pair(p.getOrElse(1) { "" }, p.getOrElse(2) { "" })
        }
        return wyn
    }

    private fun zapiszPowiazaniaMasz(m: Map<Int, Pair<String, String>>) {
        try {
            File(folderMasz, "powiazania.txt").writeText(m.entries.joinToString("\n") { "${it.key}|${it.value.first}|${it.value.second}" }, Charsets.UTF_8)
        } catch (e: Exception) {
        }
    }

    private fun wyslaneMasz(): Set<Int> {
        val f = File(folderMasz, "wyslane.txt")
        return if (f.exists()) f.readLines(Charsets.UTF_8).mapNotNull { it.trim().toIntOrNull() }.toSet() else emptySet()
    }

    private fun ustawWydzialyMasz() {
        val stary = spWydzMasz.selectedItem?.toString()
        val pow = powiazaniaMasz()
        val wysl = wyslaneMasz()
        wydzialyMasz = zrodlaM.map { it.kod }.distinct().sorted()
        val opisy = wydzialyMasz.map { k ->
            val n = zrodlaM.count { it.kod == k && it.idM == 0 && !it.poza && !pow.containsKey(it.id) && !wysl.contains(it.id) }
            if (n > 0) "$k  ($n do połączenia)" else k
        }
        spWydzMasz.adapter = ArrayAdapter(this, android.R.layout.simple_spinner_dropdown_item, opisy)
        val i = if (stary != null) opisy.indexOfFirst { it.substringBefore(" ") == stary.substringBefore(" ") } else -1
        if (i >= 0) spWydzMasz.setSelection(i)
        pokazListeMasz()
    }

    private fun wydzialMasz(): String {
        val i = spWydzMasz.selectedItemPosition
        return if (i in wydzialyMasz.indices) wydzialyMasz[i] else ""
    }

    private fun opisMaszyny(m: MaszynaK): String =
        listOf(m.nrInw, if (m.nrWewn.isNotBlank()) "nr ${m.nrWewn}" else "", m.nazwa, m.typ).filter { it.isNotBlank() }.joinToString("  ·  ")

    private fun pokazListeMasz() {
        if (!::listaMaszWidok.isInitialized) return
        listaMaszWidok.removeAllViews()
        bTylkoMasz.text = if (wszystkieMasz) "Pokaż: wszystkie" else "Pokaż: do połączenia"
        val kod = wydzialMasz()
        val pow = powiazaniaMasz()
        val wysl = wyslaneMasz()
        val lista = zrodlaM.filter { it.kod == kod && (wszystkieMasz || (it.idM == 0 && !it.poza && !wysl.contains(it.id))) }
            .sortedWith(compareBy({ it.idM != 0 || it.poza }, { it.nazwa.lowercase() }, { it.typ.lowercase() }))
        tStanMasz.text = when {
            zrodlaM.isEmpty() -> "Najpierw w komputerze: Maszyny w pomiarach -> \"Lista na telefon\""
            lista.isEmpty() -> "Na tym wydziale wszystko połączone" + if (pow.isNotEmpty()) "   |   przypisań do wysłania: ${pow.size}" else ""
            else -> "Dotknij maszyny z pomiarów = wskaż ją w kartotece" + if (pow.isNotEmpty()) "   |   do wysłania: ${pow.size}" else ""
        }
        tStanMasz.setTextColor(if (pow.isNotEmpty()) pomaranczowy else szary)
        for (z in lista) {
            val p = pow[z.id]
            val ramka = LinearLayout(this)
            ramka.orientation = LinearLayout.VERTICAL
            ramka.setPadding(dp(10), dp(8), dp(10), dp(8))
            val tlo = GradientDrawable()
            tlo.cornerRadius = dp(8).toFloat()
            tlo.setColor(Color.WHITE)
            tlo.setStroke(dp(2), when {
                p != null -> zielony
                wysl.contains(z.id) -> niebieski
                z.idM == 0 && !z.poza -> pomaranczowy
                else -> Color.rgb(207, 216, 220)
            })
            ramka.background = tlo
            ramka.addView(tekst(listOf(z.nazwa, z.typ).filter { it.isNotBlank() }.joinToString("  "), 16f, Color.rgb(38, 50, 56), true))
            if (z.nrInw.isNotBlank()) ramka.addView(tekst("nr inw. ze starego spisu: ${z.nrInw}", 13f, szary))
            val stan = when {
                p != null -> when (p.first) {
                    "X" -> "→ to nie maszyna z kartoteki (czeka na komputer)"
                    else -> "→ " + p.second.split(",").mapNotNull { s -> kartotekaM.firstOrNull { it.id == s.toIntOrNull() } }
                        .joinToString("; ") { opisMaszyny(it) } + "  (czeka na komputer)"
                }
                wysl.contains(z.id) -> "✔ wysłane do komputera"
                z.poza -> "nie maszyna z kartoteki"
                z.idM != 0 -> "✔ w kartotece: ${z.opisM}"
                else -> "DO POŁĄCZENIA - wskaż maszynę (nr inw. z tabliczki albo z listy)"
            }
            ramka.addView(tekst(stan, 13f, if (p != null) zielony else if (z.idM == 0 && !z.poza && !wysl.contains(z.id)) pomaranczowy else szary, true))
            ramka.setOnClickListener { menuZrodlaMasz(z) }
            val lpR = LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, LinearLayout.LayoutParams.WRAP_CONTENT)
            lpR.topMargin = dp(6)
            listaMaszWidok.addView(ramka, lpR)
        }
    }

    private fun menuZrodlaMasz(z: ZrodloM) {
        val pow = powiazaniaMasz()
        val opcje = mutableListOf("Wpisz nr inwentarzowy z tabliczki", "Wybierz z listy maszyn (jedną albo kilka)", "To nie maszyna z kartoteki")
        if (pow.containsKey(z.id)) opcje.add("Usuń przypisanie z telefonu")
        AlertDialog.Builder(this)
            .setTitle(listOf(z.nazwa, z.typ).filter { it.isNotBlank() }.joinToString("  "))
            .setItems(opcje.toTypedArray()) { _, k ->
                when (k) {
                    0 -> wpiszNrMasz(z)
                    1 -> wybierzZListyMasz(z, "")
                    2 -> przypiszMasz(z, "X", "")
                    else -> {
                        pow.remove(z.id)
                        zapiszPowiazaniaMasz(pow)
                        ustawWydzialyMasz()
                    }
                }
            }
            .setNegativeButton("Zamknij", null)
            .show()
    }

    // 517104 (stary nr) -> 5017104 (kartoteka);  porównanie bez spacji, kresek i kropek
    private fun normNr(s: String): String {
        var n = s.filter { it.isLetterOrDigit() }.uppercase()
        if (n.length == 6 && n.startsWith("51")) n = "50" + n.substring(1)
        return n
    }

    private fun wpiszNrMasz(z: ZrodloM) {
        val e = EditText(this)
        e.hint = "np. 5017104 albo 517104"
        e.inputType = InputType.TYPE_CLASS_TEXT or InputType.TYPE_TEXT_FLAG_CAP_CHARACTERS
        AlertDialog.Builder(this)
            .setTitle("Nr inwentarzowy z tabliczki")
            .setMessage("Szuka w numerach inwentarzowych i wewnętrznych całej kartoteki.")
            .setView(e)
            .setPositiveButton("Szukaj") { _, _ ->
                val nr = normNr(e.text.toString())
                if (nr.isEmpty()) return@setPositiveButton
                val trafione = kartotekaM.filter { normNr(it.nrInw) == nr || normNr(it.nrWewn) == nr }
                when (trafione.size) {
                    0 -> {
                        Toast.makeText(this, "Nie ma maszyny o numerze $nr - wybierz z listy", Toast.LENGTH_LONG).show()
                        wybierzZListyMasz(z, e.text.toString().trim())
                    }
                    1 -> {
                        val m = trafione[0]
                        AlertDialog.Builder(this)
                            .setTitle("Przypisać tę maszynę?")
                            .setMessage(opisMaszyny(m) + (if (m.kod.isNotBlank()) "\nwydział: ${m.kod}" else "") + (if (m.miejsce.isNotBlank()) "\n${m.miejsce}" else ""))
                            .setPositiveButton("Tak") { _, _ -> przypiszMasz(z, "P", m.id.toString()) }
                            .setNegativeButton("Nie", null)
                            .show()
                    }
                    else -> wybierzZListyMasz(z, e.text.toString().trim())
                }
            }
            .setNegativeButton("Anuluj", null)
            .show()
    }

    // lista kartoteki: najpierw wydział maszyny z pomiarów; szukanie po nazwie / numerach (wtedy cała kartoteka)
    private fun wybierzZListyMasz(z: ZrodloM, szukaj: String) {
        val kol = LinearLayout(this)
        kol.orientation = LinearLayout.VERTICAL
        kol.setPadding(dp(12), dp(6), dp(12), 0)
        val e = EditText(this)
        e.hint = "Szukaj: nazwa, nr inw., nr wewn."
        e.setText(szukaj)
        kol.addView(e)
        val lv = ListView(this)
        lv.choiceMode = ListView.CHOICE_MODE_MULTIPLE
        kol.addView(lv, LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, dp(420)))
        var widoczne: List<MaszynaK> = emptyList()
        val zaznaczone = mutableSetOf<Int>()
        fun odswiez() {
            val s = e.text.toString().trim().lowercase()
            val sn = normNr(s)
            widoczne = (if (s.isEmpty()) kartotekaM.filter { it.kod == z.kod } else kartotekaM.filter {
                it.nazwa.lowercase().contains(s) || it.typ.lowercase().contains(s) ||
                        (sn.isNotEmpty() && (normNr(it.nrInw).contains(sn) || normNr(it.nrWewn) == sn))
            }).sortedWith(compareBy({ it.kod != z.kod }, { it.nazwa.lowercase() }, { it.nrWewn }))
            lv.adapter = ArrayAdapter(this, android.R.layout.simple_list_item_multiple_choice,
                widoczne.map { opisMaszyny(it) + if (it.kod != z.kod && it.kod.isNotBlank()) "  [${it.kod}]" else "" })
            for (i in widoczne.indices) lv.setItemChecked(i, zaznaczone.contains(widoczne[i].id))
        }
        lv.setOnItemClickListener { _, _, pos, _ ->
            val id = widoczne[pos].id
            if (lv.isItemChecked(pos)) zaznaczone.add(id) else zaznaczone.remove(id)
        }
        e.addTextChangedListener(object : TextWatcher {
            override fun beforeTextChanged(a: CharSequence?, b: Int, c: Int, d: Int) {}
            override fun onTextChanged(a: CharSequence?, b: Int, c: Int, d: Int) {}
            override fun afterTextChanged(x: Editable?) = odswiez()
        })
        odswiez()
        AlertDialog.Builder(this)
            .setTitle("Maszyna z kartoteki dla: " + listOf(z.nazwa, z.typ).filter { it.isNotBlank() }.joinToString(" "))
            .setView(kol)
            .setPositiveButton("Przypisz zaznaczone") { _, _ ->
                when (zaznaczone.size) {
                    0 -> Toast.makeText(this, "Nic nie zaznaczono", Toast.LENGTH_SHORT).show()
                    1 -> przypiszMasz(z, "P", zaznaczone.first().toString())
                    else -> AlertDialog.Builder(this)
                        .setTitle("Rozbić na ${zaznaczone.size} maszyn?")
                        .setMessage("To jedno źródło z pomiarów (np. \"Plecionkarka nr 51-60\") zostanie zastąpione ${zaznaczone.size} maszynami z kartoteki w tych samych grupach pomiarowych.")
                        .setPositiveButton("Tak") { _, _ -> przypiszMasz(z, "R", zaznaczone.joinToString(",")) }
                        .setNegativeButton("Nie", null)
                        .show()
                }
            }
            .setNegativeButton("Anuluj", null)
            .show()
    }

    private fun przypiszMasz(z: ZrodloM, akcja: String, ids: String) {
        val pow = powiazaniaMasz()
        pow[z.id] = Pair(akcja, ids)
        zapiszPowiazaniaMasz(pow)
        ton?.startTone(ToneGenerator.TONE_PROP_BEEP, 120)
        ustawWydzialyMasz()
    }

    // serwer: GET /maszyny_powiazania
    override fun maszynyPowiazania(): String {
        val pow = powiazaniaMasz()
        return "MSP|" + pow.size + pow.entries.joinToString("") { "\n${it.key}|${it.value.first}|${it.value.second}" }
    }

    // serwer: POST /maszyny_odebrane "idZ,idZ"
    override fun maszynyOdebrane(tekst: String) {
        val pow = powiazaniaMasz()
        val wysl = wyslaneMasz().toMutableSet()
        for (t in tekst.split(",")) {
            val id = t.trim().toIntOrNull() ?: continue
            pow.remove(id)
            wysl.add(id)
        }
        zapiszPowiazaniaMasz(pow)
        try { File(folderMasz, "wyslane.txt").writeText(wysl.joinToString("\n"), Charsets.UTF_8) } catch (e: Exception) {}
        runOnUiThread {
            if (tryb == "MASZYNY") {
                ustawWydzialyMasz()
                Toast.makeText(this, "✔ Komputer zapisał połączenia maszyn", Toast.LENGTH_LONG).show()
                ton?.startTone(ToneGenerator.TONE_PROP_BEEP2, 300)
            }
        }
    }


    // ------------------------------------------------------------------
    //  KOMISJA BHP - ocena realizacji zaleceń z poprzedniego protokołu
    //  Program BHP otwarty sam wysyła punkty z ostatniego protokołu (w tle, jak chemia i maszyny),
    //  telefon pokazuje je po jednym, oceny same wracają do komputera.
    // ------------------------------------------------------------------
    private fun lpKom(waga: Float, lewy: Int = 0): LinearLayout.LayoutParams {
        val p = LinearLayout.LayoutParams(0, dp(64), waga)
        p.leftMargin = dp(lewy)
        return p
    }

    private fun zbudujKomisje() {
        val kolor = Color.rgb(173, 20, 87)
        ekranKom = LinearLayout(this)
        ekranKom.orientation = LinearLayout.VERTICAL
        ekranKom.setPadding(dp(12), dp(12), dp(12), dp(12))
        ekranKom.setBackgroundColor(Color.rgb(245, 248, 252))

        val w1 = wiersz()
        w1.addView(przycisk("\u2190 Menu", szary) { pokazStart() })
        w1.addView(tekst("  Komisja BHP", 20f, kolor, true), lp(1f))
        w1.addView(przycisk("Odśwież", niebieski) { odswiezKom() })
        val pz = LinearLayout.LayoutParams(LinearLayout.LayoutParams.WRAP_CONTENT, LinearLayout.LayoutParams.WRAP_CONTENT)
        pz.leftMargin = dp(6)
        w1.addView(przycisk("Zakończ", czerwony) { zakoncz() }, pz)
        ekranKom.addView(w1)

        tTytulKom = tekst("", 14f, szary)
        tTytulKom.setPadding(0, dp(6), 0, 0)
        ekranKom.addView(tTytulKom)
        tLicznikKom = tekst("", 18f, kolor, true)
        tLicznikKom.gravity = Gravity.CENTER
        tLicznikKom.setPadding(0, dp(6), 0, dp(6))
        ekranKom.addView(tLicznikKom)

        val karta = LinearLayout(this)
        karta.orientation = LinearLayout.VERTICAL
        karta.setPadding(dp(16), dp(14), dp(16), dp(16))
        val tlo = GradientDrawable()
        tlo.cornerRadius = dp(16).toFloat()
        tlo.setColor(Color.WHITE)
        tlo.setStroke(dp(1), Color.rgb(220, 225, 232))
        karta.background = tlo
        tEtykKom = tekst("", 15f, szary, true)
        karta.addView(tEtykKom)
        tTrescKom = tekst("", 20f, Color.rgb(33, 33, 33))
        tTrescKom.setLineSpacing(0f, 1.15f)
        tTrescKom.setPadding(0, dp(8), 0, 0)
        karta.addView(tTrescKom)
        tStatusKom = tekst("", 17f, szary, true)
        tStatusKom.setPadding(0, dp(14), 0, 0)
        karta.addView(tStatusKom)
        przewKom = ScrollView(this)
        przewKom.addView(karta)
        ekranKom.addView(przewKom, LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, 0, 1f))

        wOcenyKom = LinearLayout(this)
        wOcenyKom.orientation = LinearLayout.VERTICAL
        val w2 = wiersz()
        w2.addView(przycisk("Wykonano", zielony, 18f) { ocenKom("W") }, lpKom(1f))
        w2.addView(przycisk("Nie wykonano", czerwony, 18f) { ocenKom("N") }, lpKom(1f, 8))
        wOcenyKom.addView(w2)
        val w3 = wiersz()
        w3.addView(przycisk("W trakcie realizacji", pomaranczowy, 16f) { ocenKom("T") }, lpKom(1f))
        w3.addView(przycisk("Pomiń", szary, 18f) { ocenKom("P") }, lpKom(1f, 8))
        val p3 = LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, LinearLayout.LayoutParams.WRAP_CONTENT)
        p3.topMargin = dp(8)
        wOcenyKom.addView(w3, p3)
        val p2 = LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, LinearLayout.LayoutParams.WRAP_CONTENT)
        p2.topMargin = dp(10)
        ekranKom.addView(wOcenyKom, p2)

        wNawKom = wiersz()
        wNawKom.addView(przycisk("\u2190 Poprzedni", niebieski, 16f) { przejdzKom(-1) }, lpKom(1f))
        wNawKom.addView(przycisk("Następny \u2192", niebieski, 16f) { przejdzKom(1) }, lpKom(1f, 8))
        val p4 = LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, LinearLayout.LayoutParams.WRAP_CONTENT)
        p4.topMargin = dp(8)
        ekranKom.addView(wNawKom, p4)

        val f = File(folderKom, "lista.txt")
        if (f.exists()) try { przetworzListeKom(f.readText(Charsets.UTF_8)) } catch (e: Exception) {}
        val oc = ocenyKom()
        biezacyKom = punktyKom.indexOfFirst { !oc.containsKey(it.nr) }.let { if (it < 0) punktyKom.size else it }
    }

    private fun pokazKomisje() {
        zatrzymajKamere()
        tryb = "KOMISJA"
        setContentView(ekranKom)
        pokazPunktKom()
        pokazStan()
    }

    private fun przetworzListeKom(tekst: String) {
        val linie = tekst.replace("\r", "").split("\n")
        if (linie.isEmpty() || !linie[0].startsWith("KOM|")) return
        val nag = linie[0].split("|")
        val lst = mutableListOf<PunktKom>()
        var nr = -1
        var et = ""
        var st = ""
        val sb = StringBuilder()
        for (l in linie.drop(1) + listOf("P|-1")) {
            if (l.startsWith("P|")) {
                if (nr >= 0) lst.add(PunktKom(nr, et, sb.toString().trim(), st))
                val p = l.split("|")
                nr = p.getOrNull(1)?.trim()?.toIntOrNull() ?: -1
                et = polskie(p.getOrElse(2) { "" }.trim())
                st = p.getOrElse(3) { "" }.trim()
                sb.setLength(0)
            } else if (l.startsWith("T|")) {
                if (sb.isNotEmpty()) sb.append("\n")
                sb.append(polskie(l.substring(2)))
            }
        }
        idListyKom = nag.getOrElse(1) { "" }.trim()
        tytulKom = polskie(nag.getOrElse(2) { "" }.trim())
        punktyKom = lst
    }

    private fun ocenyKom(): MutableMap<Int, String> {
        val wyn = linkedMapOf<Int, String>()
        val f = File(folderKom, "oceny.txt")
        if (f.exists()) for (l in f.readLines(Charsets.UTF_8)) {
            val p = l.split("|")
            val nr = p.getOrNull(0)?.trim()?.toIntOrNull() ?: continue
            wyn[nr] = p.getOrElse(1) { "" }.trim()
        }
        return wyn
    }

    private fun zapiszOcenyKom(m: Map<Int, String>) {
        try {
            File(folderKom, "oceny.txt").writeText(m.entries.joinToString("\n") { "${it.key}|${it.value}" }, Charsets.UTF_8)
        } catch (e: Exception) {
        }
    }

    private fun opisOcenyKom(k: String): String = when (k) {
        "W" -> "wykonano"
        "N" -> "nie wykonano"
        "T" -> "w trakcie realizacji"
        "P" -> "pominięty"
        else -> "nie oceniono"
    }

    private fun kolorOcenyKom(k: String): Int = when (k) {
        "W" -> zielony
        "N" -> czerwony
        "T" -> pomaranczowy
        else -> szary
    }

    private fun pokazPunktKom() {
        if (!::ekranKom.isInitialized) return
        val oc = ocenyKom()
        if (punktyKom.isEmpty()) {
            tTytulKom.text = ""
            tLicznikKom.text = "Brak listy"
            tEtykKom.text = ""
            tTrescKom.text = if (idListyKom == "R") "Czekam na dane z komputera... (Program BHP otwarty, GlobalProtect włączony - przyjdą same w kilka sekund)"
                else "Lista jeszcze nie przyszła - otwórz Program BHP na komputerze (GlobalProtect włączony), punkty z ostatniego protokołu przyjdą same."
            tStatusKom.text = ""
            wOcenyKom.visibility = View.GONE
            wNawKom.visibility = View.GONE
            return
        }
        tTytulKom.text = tytulKom
        wNawKom.visibility = View.VISIBLE
        if (biezacyKom >= punktyKom.size) {
            biezacyKom = punktyKom.size
            wOcenyKom.visibility = View.GONE
            tLicznikKom.text = "Koniec listy"
            tEtykKom.text = "Ocenione: ${punktyKom.count { oc.containsKey(it.nr) }} z ${punktyKom.size}"
            tTrescKom.text = punktyKom.joinToString("\n") { "${it.etyk}:  ${opisOcenyKom(oc[it.nr] ?: "")}" }
            tStatusKom.text = if (tloWidziane() || komputerWidziany()) "\u2714 Program BHP otwarty - oceny idą do komputera same"
                else "Oceny czekają w telefonie - pójdą same po otwarciu Programu BHP"
            tStatusKom.setTextColor(zielony)
            przewKom.scrollTo(0, 0)
            return
        }
        if (biezacyKom < 0) biezacyKom = 0
        wOcenyKom.visibility = View.VISIBLE
        val p = punktyKom[biezacyKom]
        tLicznikKom.text = "Punkt ${biezacyKom + 1} z ${punktyKom.size}"
        tEtykKom.text = p.etyk
        tTrescKom.text = p.tekst
        val o = oc[p.nr]
        tStatusKom.text = when {
            o != null -> "Twoja ocena: ${opisOcenyKom(o)}"
            p.stary.isNotBlank() -> "W komputerze: ${opisOcenyKom(p.stary)}"
            else -> "Jeszcze nie oceniono"
        }
        tStatusKom.setTextColor(kolorOcenyKom(o ?: p.stary))
        przewKom.scrollTo(0, 0)
    }

    // Odśwież: kasuje oceny w telefonie i prosi komputer o listę od nowa ("R" w /stan - komputer kasuje też swoje oceny z telefonu)
    private fun odswiezKom() {
        okno("Odświeżyć dane?", "Oceny zrobione w telefonie zostaną skasowane (także te już przesłane do komputera), " +
                "a punkty przyjdą z komputera od nowa.", null,
            listOf(Triple("Odśwież", niebieski) {
                zapiszOcenyKom(emptyMap())
                try { File(folderKom, "lista.txt").delete() } catch (e: Exception) {}
                punktyKom = emptyList()
                tytulKom = ""
                idListyKom = "R"
                biezacyKom = 0
                pokazPunktKom()
                Toast.makeText(this, "Czekam na dane z komputera...", Toast.LENGTH_LONG).show()
            }, Triple("Anuluj", szary) {}), {})
    }

    private fun ocenKom(k: String) {
        if (biezacyKom !in punktyKom.indices) return
        val oc = ocenyKom()
        oc[punktyKom[biezacyKom].nr] = k
        zapiszOcenyKom(oc)
        ton?.startTone(ToneGenerator.TONE_PROP_BEEP, 120)
        biezacyKom++
        pokazPunktKom()
    }

    private fun przejdzKom(o: Int) {
        biezacyKom = (biezacyKom + o).coerceIn(0, punktyKom.size)
        pokazPunktKom()
    }

    // licznik zmian ocen (czas ostatniej oceny) - komputer pobiera oceny, gdy się zmieni
    private fun licznikOcenKom(): Long {
        val f = File(folderKom, "oceny.txt")
        return if (f.exists() && f.length() > 0) f.lastModified() / 1000 else 0
    }

    // serwer: POST /komisja  "KOM|id|tytuł" + linie "P|nr|etykieta|stary status (W/N/T/P)" i "T|wiersz treści"
    //  (wysyła Program BHP w tle, gdy w telefonie jest inna lista; nowa lista = oceny od nowa)
    override fun komisja(tekst: String) {
        val stareId = idListyKom
        try { File(folderKom, "lista.txt").writeText(tekst, Charsets.UTF_8) } catch (e: Exception) {}
        val nowa = przetworzListeKomZmiana(tekst, stareId)
        runOnUiThread {
            if (nowa) biezacyKom = 0
            if (tryb == "KOMISJA") {
                pokazPunktKom()
                if (nowa) Toast.makeText(this, "Komisja BHP: nowa lista - ${punktyKom.size} punktów", Toast.LENGTH_LONG).show()
            }
        }
    }

    private fun przetworzListeKomZmiana(tekst: String, stareId: String): Boolean {
        przetworzListeKom(tekst)
        val nowa = idListyKom != stareId
        if (nowa) zapiszOcenyKom(emptyMap())
        return nowa
    }

    // serwer: GET /komisja_oceny  -> "KOO|id|ile" + linie "nr|W/N/T/P"
    override fun komisjaOceny(): String {
        val oc = ocenyKom()
        return "KOO|$idListyKom|${oc.size}" + oc.entries.joinToString("") { "\n${it.key}|${it.value}" }
    }

    // ------------------------------------------------------------------
    //  WYPADKI - podmenu: Zdjęcia / Zapomogi (posiedzenie komisji)
    // ------------------------------------------------------------------
    private fun zbudujWypadkiMenu() {
        ekranWypMenu = LinearLayout(this)
        ekranWypMenu.orientation = LinearLayout.VERTICAL
        ekranWypMenu.setPadding(dp(18), dp(18), dp(18), dp(18))
        ekranWypMenu.setBackgroundColor(Color.rgb(245, 248, 252))
        val w1 = wiersz()
        w1.addView(przycisk("← Menu", szary) { pokazStart() })
        w1.addView(tekst("  Wypadki", 24f, czerwony, true), lp(1f))
        w1.addView(przycisk("Zakończ", czerwony) { zakoncz() })
        ekranWypMenu.addView(w1)
        ekranWypMenu.addView(przycisk("Zdjęcia z wypadku", czerwony, 22f) { pokazZdjecia() }, lpPelny(18))
        ekranWypMenu.addView(przycisk("Zapomogi - posiedzenie komisji", Color.rgb(106, 27, 154), 20f) { pokazZapomogi() }, lpPelny(12))
        ekranWypMenu.addView(przycisk("Referowanie o wypadkach - zebranie", Color.rgb(0, 105, 92), 20f) { pokazWskazniki() }, lpPelny(12))
    }

    private fun pokazWypadkiMenu() {
        zatrzymajKamere()
        tryb = "WYPMENU"
        setContentView(ekranWypMenu)
        pokazStan()
    }

    // ------------------------------------------------------------------
    //  ZAPOMOGI - podgląd protokołów na posiedzeniu komisji (do zreferowania):
    //  nr protokołu, co się wydarzyło, skutki; Poprzedni / Następny; decyzja Rozpatrzono / Przeniesiono.
    //  Program BHP otwarty sam wysyła protokoły "oczekuje" (i rozstrzygnięte w ostatniej dobie) - POST /zapomogi,
    //  decyzje czekają w telefonie i same idą do bazy (GET /zapomogi_decyzje, potem POST /zapomogi_odebrane).
    //  RODO: dane (nazwisko, skutki = dane o zdrowiu) są w telefonie tylko, dopóki protokoły czekają na komisję -
    //  pusta lista z komputera kasuje plik.
    // ------------------------------------------------------------------
    private fun zbudujZapomogi() {
        val kolor = Color.rgb(106, 27, 154)
        ekranZap = LinearLayout(this)
        ekranZap.orientation = LinearLayout.VERTICAL
        ekranZap.setPadding(dp(12), dp(12), dp(12), dp(12))
        ekranZap.setBackgroundColor(Color.rgb(245, 248, 252))

        val w1 = wiersz()
        w1.addView(przycisk("← Wypadki", szary) { pokazWypadkiMenu() })
        w1.addView(tekst("  Zapomogi", 20f, kolor, true), lp(1f))
        w1.addView(przycisk("Zakończ", czerwony) { zakoncz() })
        ekranZap.addView(w1)

        tTytulZap = tekst("", 14f, szary)
        tTytulZap.setPadding(0, dp(6), 0, 0)
        ekranZap.addView(tTytulZap)
        tLicznikZap = tekst("", 18f, kolor, true)
        tLicznikZap.gravity = Gravity.CENTER
        tLicznikZap.setPadding(0, dp(6), 0, dp(6))
        ekranZap.addView(tLicznikZap)

        val karta = LinearLayout(this)
        karta.orientation = LinearLayout.VERTICAL
        karta.setPadding(dp(16), dp(14), dp(16), dp(16))
        val tlo = GradientDrawable()
        tlo.cornerRadius = dp(16).toFloat()
        tlo.setColor(Color.WHITE)
        tlo.setStroke(dp(1), Color.rgb(220, 225, 232))
        karta.background = tlo
        tNrZap = tekst("", 24f, kolor, true)
        karta.addView(tNrZap)
        tSprawaZap = tekst("", 16f, Color.rgb(55, 71, 79), true)
        tSprawaZap.setPadding(0, dp(4), 0, 0)
        karta.addView(tSprawaZap)
        tOsobaZap = tekst("", 18f, Color.rgb(33, 33, 33), true)
        tOsobaZap.setPadding(0, dp(4), 0, 0)
        karta.addView(tOsobaZap)
        val n1 = tekst("Co się wydarzyło:", 15f, kolor, true)
        n1.setPadding(0, dp(14), 0, 0)
        karta.addView(n1)
        tOpisZap = tekst("", 18f, Color.rgb(33, 33, 33))
        tOpisZap.setLineSpacing(0f, 1.15f)
        tOpisZap.setPadding(0, dp(4), 0, 0)
        karta.addView(tOpisZap)
        val n2 = tekst("Skutki wypadku:", 15f, kolor, true)
        n2.setPadding(0, dp(14), 0, 0)
        karta.addView(n2)
        tSkutkiZap = tekst("", 18f, Color.rgb(33, 33, 33))
        tSkutkiZap.setLineSpacing(0f, 1.15f)
        tSkutkiZap.setPadding(0, dp(4), 0, 0)
        karta.addView(tSkutkiZap)
        tDniZap = tekst("", 15f, szary)
        tDniZap.setPadding(0, dp(10), 0, 0)
        karta.addView(tDniZap)
        tStatusZap = tekst("", 17f, szary, true)
        tStatusZap.setPadding(0, dp(14), 0, 0)
        karta.addView(tStatusZap)
        przewZap = ScrollView(this)
        przewZap.addView(karta)
        ekranZap.addView(przewZap, LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, 0, 1f))

        wDecZap = wiersz()
        wDecZap.addView(przycisk("Rozpatrzono", zielony, 18f) { decyzjaZap("R") }, lpKom(1f))
        wDecZap.addView(przycisk("Przeniesiono na następne posiedzenie", pomaranczowy, 15f) { decyzjaZap("P") }, lpKom(1.3f, 8))
        val p2 = LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, LinearLayout.LayoutParams.WRAP_CONTENT)
        p2.topMargin = dp(10)
        ekranZap.addView(wDecZap, p2)

        wNawZap = wiersz()
        wNawZap.addView(przycisk("← Poprzedni", niebieski, 16f) { przejdzZap(-1) }, lpKom(1f))
        wNawZap.addView(przycisk("Następny →", niebieski, 16f) { przejdzZap(1) }, lpKom(1f, 8))
        val p4 = LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, LinearLayout.LayoutParams.WRAP_CONTENT)
        p4.topMargin = dp(8)
        ekranZap.addView(wNawZap, p4)

        val f = File(folderZap, "lista.txt")
        if (f.exists()) try { przetworzListeZap(f.readText(Charsets.UTF_8)) } catch (e: Exception) {}
        biezacyZap = 0
    }

    private fun pokazZapomogi() {
        zatrzymajKamere()
        tryb = "ZAPOMOGI"
        setContentView(ekranZap)
        pokazProtZap()
        pokazStan()
    }

    // "ZAP|wersja|tytuł" + "Z|id|nr|stan O/R/P|sprawa|data wypadku|rodzaj|osoba|dni" + "S|skutki" + "T|opis"
    private fun przetworzListeZap(tekst: String) {
        val linie = tekst.replace("\r", "").split("\n")
        if (linie.isEmpty() || !linie[0].startsWith("ZAP|")) return
        val nag = linie[0].split("|")
        val lst = mutableListOf<ProtZap>()
        var akt: ProtZap? = null
        for (l in linie.drop(1)) {
            when {
                l.startsWith("Z|") -> {
                    akt?.let { lst.add(it) }
                    val p = l.split("|")
                    akt = ProtZap(p.getOrNull(1)?.trim()?.toIntOrNull() ?: 0, polskie(p.getOrElse(2) { "" }), p.getOrElse(3) { "O" }.trim(),
                        polskie(p.getOrElse(4) { "" }), p.getOrElse(5) { "" }, polskie(p.getOrElse(6) { "" }),
                        polskie(p.getOrElse(7) { "" }), p.getOrElse(8) { "" }.trim())
                }
                l.startsWith("S|") -> akt?.let { if (it.skutki.isNotEmpty()) it.skutki.append("\n"); it.skutki.append(polskie(l.substring(2))) }
                l.startsWith("T|") -> akt?.let { if (it.opis.isNotEmpty()) it.opis.append("\n"); it.opis.append(polskie(l.substring(2))) }
            }
        }
        akt?.let { lst.add(it) }
        idListyZap = nag.getOrElse(1) { "0" }.trim()
        tytulZap = polskie(nag.getOrElse(2) { "" }.trim())
        protZap = lst.filter { it.id > 0 }
    }

    private fun decyzjeZap(): MutableMap<Int, String> {
        val wyn = linkedMapOf<Int, String>()
        val f = File(folderZap, "decyzje.txt")
        if (f.exists()) for (l in f.readLines(Charsets.UTF_8)) {
            val p = l.split("|")
            val id = p.getOrNull(0)?.trim()?.toIntOrNull() ?: continue
            wyn[id] = p.getOrElse(1) { "" }.trim()
        }
        return wyn
    }

    private fun zapiszDecyzjeZap(m: Map<Int, String>) {
        try {
            val f = File(folderZap, "decyzje.txt")
            if (m.isEmpty()) f.delete() else f.writeText(m.entries.joinToString("\n") { "${it.key}|${it.value}" }, Charsets.UTF_8)
        } catch (e: Exception) {
        }
    }

    private fun opisDecyzjiZap(k: String): String = when (k) {
        "R" -> "rozpatrzona"
        "P" -> "przeniesiona na następne posiedzenie"
        else -> "czeka na decyzję komisji"
    }

    private fun pokazProtZap() {
        if (!::ekranZap.isInitialized) return
        val dec = decyzjeZap()
        if (protZap.isEmpty()) {
            tTytulZap.text = ""
            tLicznikZap.text = "Brak protokołów"
            tNrZap.text = ""
            tSprawaZap.text = ""
            tOsobaZap.text = ""
            tOpisZap.text = if (tloWidziane() || komputerWidziany()) "Nie ma protokołów zapomóg czekających na komisję."
                else "Lista jeszcze nie przyszła - otwórz Program BHP na komputerze (GlobalProtect włączony), protokoły czekające na komisję przyjdą same."
            tSkutkiZap.text = ""
            tDniZap.text = ""
            tStatusZap.text = ""
            wDecZap.visibility = View.GONE
            wNawZap.visibility = View.GONE
            return
        }
        tTytulZap.text = tytulZap
        wNawZap.visibility = View.VISIBLE
        biezacyZap = biezacyZap.coerceIn(0, protZap.size - 1)
        val p = protZap[biezacyZap]
        tLicznikZap.text = "Protokół ${biezacyZap + 1} z ${protZap.size}"
        tNrZap.text = "Protokół nr ${p.nr}"
        tSprawaZap.text = "${p.rodzaj}  ${p.sprawa}" + if (p.data.isNotBlank()) ",  wypadek ${p.data}" else ""
        tOsobaZap.text = p.osoba
        tOpisZap.text = if (p.opis.isNotBlank()) p.opis.toString() else "(brak opisu w sprawie)"
        tSkutkiZap.text = if (p.skutki.isNotBlank()) p.skutki.toString() else "(nie wpisano skutków)"
        tDniZap.text = if (p.dni.isNotBlank() && p.dni != "0") "Niezdolność do pracy wg Programu BHP: ${p.dni} dni (kadry uzupełniają na protokole)" else ""
        val d = dec[p.id]
        when {
            p.stan == "R" || p.stan == "P" -> {
                tStatusZap.text = "✔ W Programie BHP: ${opisDecyzjiZap(p.stan)}"
                tStatusZap.setTextColor(if (p.stan == "R") zielony else pomaranczowy)
                wDecZap.visibility = View.GONE
            }
            d != null -> {
                tStatusZap.text = "Twoja decyzja: ${opisDecyzjiZap(d)}" + if (tloWidziane() || komputerWidziany()) " - idzie do komputera" else " - czeka w telefonie, pójdzie po otwarciu Programu BHP"
                tStatusZap.setTextColor(if (d == "R") zielony else pomaranczowy)
                wDecZap.visibility = View.VISIBLE
            }
            else -> {
                tStatusZap.text = "Czeka na decyzję komisji"
                tStatusZap.setTextColor(szary)
                wDecZap.visibility = View.VISIBLE
            }
        }
        przewZap.scrollTo(0, 0)
    }

    private fun decyzjaZap(k: String) {
        if (biezacyZap !in protZap.indices) return
        val p = protZap[biezacyZap]
        val zapisz = {
            val dec = decyzjeZap()
            dec[p.id] = k
            zapiszDecyzjeZap(dec)
            ton?.startTone(ToneGenerator.TONE_PROP_BEEP, 120)
            if (biezacyZap < protZap.size - 1) biezacyZap++
            pokazProtZap()
        }
        if (k == "P") {
            okno("Przenieść protokół nr ${p.nr}?", "Sprawa wróci do kandydatów na następne posiedzenie (także w nowym roku), " +
                    "plik tego protokołu zostanie skasowany w komputerze.", null,
                listOf(Triple("Przeniesiono", pomaranczowy) { zapisz() }, Triple("Anuluj", szary) {}), {})
        } else {
            zapisz()
        }
    }

    private fun przejdzZap(o: Int) {
        if (protZap.isEmpty()) return
        biezacyZap = (biezacyZap + o).coerceIn(0, protZap.size - 1)
        pokazProtZap()
    }

    private fun licznikDecZap(): Long {
        val f = File(folderZap, "decyzje.txt")
        return if (f.exists() && f.length() > 0) f.lastModified() / 1000 else 0
    }

    // serwer: POST /zapomogi - lista protokołów (pusta lista = kasowanie danych w telefonie)
    override fun zapomogi(tekst: String) {
        val bylId = protZap.getOrNull(biezacyZap)?.id ?: 0
        try {
            val f = File(folderZap, "lista.txt")
            if (tekst.replace("\r", "").split("\n").drop(1).any { it.startsWith("Z|") }) f.writeText(tekst, Charsets.UTF_8) else f.delete()
        } catch (e: Exception) {
        }
        przetworzListeZap(tekst)
        runOnUiThread {
            val i = protZap.indexOfFirst { it.id == bylId }
            biezacyZap = if (i >= 0) i else 0
            if (tryb == "ZAPOMOGI") pokazProtZap()
        }
    }

    // serwer: GET /zapomogi_decyzje -> "ZAD|wersja|ile" + linie "id|R/P"
    override fun zapomogiDecyzje(): String {
        val dec = decyzjeZap()
        return "ZAD|${idListyZap.ifBlank { "0" }}|${dec.size}" + dec.entries.joinToString("") { "\n${it.key}|${it.value}" }
    }

    // serwer: POST /zapomogi_odebrane "id,id" - komputer zapisał decyzje
    override fun zapomogiOdebrane(tekst: String) {
        val dec = decyzjeZap()
        for (t in tekst.split(",")) {
            val id = t.trim().toIntOrNull() ?: continue
            dec.remove(id)
        }
        zapiszDecyzjeZap(dec)
        runOnUiThread {
            if (tryb == "ZAPOMOGI") {
                pokazProtZap()
                Toast.makeText(this, "✔ Program BHP zapisał decyzje komisji", Toast.LENGTH_SHORT).show()
            }
        }
    }

    // ------------------------------------------------------------------
    //  REFEROWANIE O WYPADKACH - raz w miesiącu na zebraniu: wypadki w poprzednim miesiącu i od początku roku.
    //  Program BHP otwarty sam wysyła dane (POST /wskazniki): data, przy pracy / w drodze, uznany / w toku / nieuznany,
    //  ciężki / śmiertelny / zbiorowy, dni niezdolności, wydział, krótki rodzaj urazu - bez nazwisk.
    //  Telefon liczy: wybrany miesiąc, od początku roku, ten sam okres roku poprzedniego, dni bez wypadku,
    //  wskaźnik częstości i gotowy tekst do odczytania.
    // ------------------------------------------------------------------
    private val miesiaceM = listOf("Styczeń", "Luty", "Marzec", "Kwiecień", "Maj", "Czerwiec", "Lipiec", "Sierpień",
        "Wrzesień", "Październik", "Listopad", "Grudzień")
    private val miesiaceMsc = listOf("styczniu", "lutym", "marcu", "kwietniu", "maju", "czerwcu", "lipcu", "sierpniu",
        "wrześniu", "październiku", "listopadzie", "grudniu")

    private fun zbudujWskazniki() {
        val kolor = Color.rgb(0, 105, 92)
        ekranWsk = LinearLayout(this)
        ekranWsk.orientation = LinearLayout.VERTICAL
        ekranWsk.setPadding(dp(12), dp(12), dp(12), dp(12))
        ekranWsk.setBackgroundColor(Color.rgb(245, 248, 252))
        val w1 = wiersz()
        w1.addView(przycisk("← Wypadki", szary) { pokazWypadkiMenu() })
        w1.addView(tekst("  Referowanie", 20f, kolor, true), lp(1f))
        w1.addView(przycisk("Zakończ", czerwony) { zakoncz() })
        ekranWsk.addView(w1)
        val w2 = wiersz()
        w2.addView(przycisk("←", niebieski, 22f) { zmienMiesWsk(-1) }, LinearLayout.LayoutParams(dp(64), dp(56)))
        tMiesWsk = tekst("", 22f, kolor, true)
        tMiesWsk.gravity = Gravity.CENTER
        w2.addView(tMiesWsk, lp(1f))
        w2.addView(przycisk("→", niebieski, 22f) { zmienMiesWsk(1) }, LinearLayout.LayoutParams(dp(64), dp(56)))
        val p2 = LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, LinearLayout.LayoutParams.WRAP_CONTENT)
        p2.topMargin = dp(10)
        ekranWsk.addView(w2, p2)
        kontWsk = LinearLayout(this)
        kontWsk.orientation = LinearLayout.VERTICAL
        kontWsk.setPadding(0, dp(6), 0, dp(12))
        przewWsk = ScrollView(this)
        przewWsk.addView(kontWsk)
        ekranWsk.addView(przewWsk, LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, 0, 1f))
        try { if (plikWsk.exists()) przetworzWsk(plikWsk.readText(Charsets.UTF_8)) } catch (e: Exception) {}
    }

    private fun pokazWskazniki() {
        zatrzymajKamere()
        tryb = "WSKAZNIKI"
        val c = java.util.Calendar.getInstance()
        c.add(java.util.Calendar.MONTH, -1)                  // domyślnie poprzedni miesiąc
        rokWsk = c.get(java.util.Calendar.YEAR)
        miesWsk = c.get(java.util.Calendar.MONTH) + 1
        setContentView(ekranWsk)
        rysujWsk()
        pokazStan()
    }

    private fun zmienMiesWsk(o: Int) {
        var m = miesWsk + o
        var r = rokWsk
        if (m < 1) { m = 12; r-- }
        if (m > 12) { m = 1; r++ }
        val dzis = java.util.Calendar.getInstance()
        val teraz = dzis.get(java.util.Calendar.YEAR) * 12 + dzis.get(java.util.Calendar.MONTH) + 1
        if (r * 12 + m > teraz) return
        if (r < dzis.get(java.util.Calendar.YEAR) - 1) return      // dane: bieżący i poprzedni rok
        rokWsk = r
        miesWsk = m
        rysujWsk()
    }

    // "WSK|wersja|stan na|rok" + "Z|rok|zatrudnionych" + "W|data|P/D|U/T/N|c|s|z|dni|wydział|uraz"
    private fun przetworzWsk(tekst: String) {
        val linie = tekst.replace("\r", "").split("\n")
        if (linie.isEmpty() || !linie[0].startsWith("WSK|")) return
        val nag = linie[0].split("|")
        val lst = mutableListOf<ZdWyp>()
        val zatr = mutableMapOf<Int, Int>()
        for (l in linie.drop(1)) {
            val p = l.split("|")
            when (p.getOrNull(0)) {
                "W" -> if (p.size >= 10 && p[1].length >= 10) lst.add(ZdWyp(p[1].take(10), p[2] == "P", p[3].trim(), p[4].trim() == "1",
                    p[5].trim() == "1", p[6].trim() == "1", p[7].trim().toIntOrNull(), polskie(p[8]), polskie(p[9])))
                "Z" -> { val r = p.getOrNull(1)?.trim()?.toIntOrNull(); val n = p.getOrNull(2)?.trim()?.toIntOrNull(); if (r != null && n != null) zatr[r] = n }
            }
        }
        zdWsk = lst.sortedBy { it.data }
        zatrWsk = zatr
        wersjaWsk = nag.getOrElse(1) { "0" }.trim()
        stanNaWsk = nag.getOrElse(2) { "" }.trim()
    }

    // serwer: POST /wskazniki - dane z Programu BHP
    override fun wskazniki(tekst: String) {
        try { plikWsk.writeText(tekst, Charsets.UTF_8) } catch (e: Exception) {}
        przetworzWsk(tekst)
        runOnUiThread { if (tryb == "WSKAZNIKI") rysujWsk() }
    }

    private fun lWyp(n: Int): String {
        val r10 = n % 10; val r100 = n % 100
        return when {
            n == 1 -> "wypadek"
            r10 in 2..4 && r100 !in 12..14 -> "wypadki"
            else -> "wypadków"
        }
    }

    private fun dataPlWsk(iso: String) = if (iso.length >= 10) "${iso.substring(8, 10)}.${iso.substring(5, 7)}.${iso.substring(0, 4)}" else iso

    private fun sekcjaWsk(tytul: String, kolor: Int): LinearLayout {
        val karta = LinearLayout(this)
        karta.orientation = LinearLayout.VERTICAL
        karta.setPadding(dp(14), dp(12), dp(14), dp(12))
        val tlo = GradientDrawable()
        tlo.cornerRadius = dp(14).toFloat()
        tlo.setColor(Color.WHITE)
        tlo.setStroke(dp(1), Color.rgb(220, 225, 232))
        karta.background = tlo
        karta.addView(tekst(tytul, 16f, kolor, true))
        val p = LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, LinearLayout.LayoutParams.WRAP_CONTENT)
        p.topMargin = dp(10)
        kontWsk.addView(karta, p)
        return karta
    }

    private fun liniaWsk(karta: LinearLayout, t: String, rozmiar: Float = 17f, kolor: Int = Color.rgb(33, 33, 33), gruby: Boolean = false) {
        val v = tekst(t, rozmiar, kolor, gruby)
        v.setPadding(0, dp(4), 0, 0)
        v.setLineSpacing(0f, 1.1f)
        karta.addView(v)
    }

    private fun rysujWsk() {
        val kolor = Color.rgb(0, 105, 92)
        tMiesWsk.text = "${miesiaceM[miesWsk - 1]} $rokWsk"
        kontWsk.removeAllViews()
        if (zdWsk.isEmpty() && wersjaWsk == "0") {
            val k = sekcjaWsk("Brak danych", czerwony)
            liniaWsk(k, "Otwórz Program BHP na komputerze (z połączonym telefonem) - dane o wypadkach przyjdą same w ciągu kilku sekund.")
            return
        }
        val mm = "%04d-%02d".format(rokWsk, miesWsk)
        val koniecMies = "$mm-31"
        val rokS = rokWsk.toString()
        val rokPopS = (rokWsk - 1).toString()
        val koniecPop = "${rokWsk - 1}-%02d-31".format(miesWsk)
        fun pracaLiczone(z: ZdWyp) = z.praca && z.flaga != "N"
        fun drogaLiczone(z: ZdWyp) = !z.praca && z.flaga != "N"
        val wMies = zdWsk.filter { it.data.startsWith(mm) }
        val wRok = zdWsk.filter { it.data.startsWith(rokS) && it.data <= koniecMies }
        val wPop = zdWsk.filter { it.data.startsWith(rokPopS) && it.data <= koniecPop }
        val pMies = wMies.filter { pracaLiczone(it) }
        val dMies = wMies.filter { drogaLiczone(it) }
        val pRok = wRok.filter { pracaLiczone(it) }
        val dRok = wRok.filter { drogaLiczone(it) }
        val nRok = wRok.count { it.praca && it.flaga == "N" }
        val tRok = pRok.count { it.flaga == "T" }
        val pPop = wPop.count { pracaLiczone(it) }
        val dPop = wPop.count { drogaLiczone(it) }
        val ciez = pRok.count { it.ciezki }; val smier = pRok.count { it.smiertelny }; val zbior = pRok.count { it.zbiorowy }
        val dniRok = pRok.mapNotNull { it.dni }.sum()

        // 1. miesiąc
        val k1 = sekcjaWsk("${miesiaceM[miesWsk - 1]} $rokWsk", kolor)
        if (pMies.isEmpty()) liniaWsk(k1, "Wypadki przy pracy: brak", 22f, zielony, true)
        else liniaWsk(k1, "Wypadki przy pracy: ${pMies.size}", 22f, czerwony, true)
        for (z in pMies) liniaWsk(k1, "• ${dataPlWsk(z.data)}  ${z.wydzial.ifBlank { "-" }}" +
            (if (z.skutek.isNotBlank()) "\n   ${z.skutek}" else "") +
            (if (z.flaga == "T") "\n   (postępowanie powypadkowe w toku)" else "") +
            (if (z.ciezki) "  CIĘŻKI" else "") + (if (z.smiertelny) "  ŚMIERTELNY" else "") + (if (z.zbiorowy) "  ZBIOROWY" else ""), 16f)
        liniaWsk(k1, "Wypadki w drodze do / z pracy: " + (if (dMies.isEmpty()) "brak" else "${dMies.size}"), 18f,
            if (dMies.isEmpty()) Color.rgb(33, 33, 33) else pomaranczowy, true)
        val nMies = wMies.count { it.praca && it.flaga == "N" }
        if (nMies > 0) liniaWsk(k1, "Zdarzenia nieuznane za wypadek przy pracy: $nMies", 15f, szary)

        // 2. od początku roku
        val ostDzien = java.util.Calendar.getInstance().let { it.set(rokWsk, miesWsk - 1, 1); it.getActualMaximum(java.util.Calendar.DAY_OF_MONTH) }
        val k2 = sekcjaWsk("Od początku roku (01.01 - %02d.%02d.%d)".format(ostDzien, miesWsk, rokWsk), kolor)
        liniaWsk(k2, "Wypadki przy pracy: ${pRok.size}" + (if (tRok > 0) "  (w tym $tRok w toku postępowania)" else ""), 20f, if (pRok.isEmpty()) zielony else czerwony, true)
        if (ciez + smier + zbior > 0) liniaWsk(k2, "w tym: ciężkie $ciez, śmiertelne $smier, zbiorowe $zbior", 16f, czerwony)
        else if (pRok.isNotEmpty()) liniaWsk(k2, "wszystkie lekkie (bez ciężkich, śmiertelnych i zbiorowych)", 15f, szary)
        liniaWsk(k2, "Wypadki w drodze do / z pracy: ${dRok.size}", 18f, Color.rgb(33, 33, 33), true)
        if (nRok > 0) liniaWsk(k2, "Zdarzenia nieuznane za wypadek przy pracy: $nRok", 15f, szary)
        if (dniRok > 0) liniaWsk(k2, "Dni niezdolności do pracy (wypadki przy pracy): $dniRok", 15f)
        val zatr = zatrWsk[rokWsk] ?: 0
        if (zatr > 0) liniaWsk(k2, "Wskaźnik częstości (narastająco): " + "%.2f".format(pRok.size * 1000.0 / zatr).replace('.', ',') +
            " na 1000 zatrudnionych (zatr. $zatr)", 15f)
        liniaWsk(k2, "Ten sam okres ${rokWsk - 1} r.: przy pracy $pPop, w drodze $dPop", 15f, szary)

        // 3. dni bez wypadku (od dziś)
        val ost = zdWsk.filter { pracaLiczone(it) }.maxByOrNull { it.data }
        val k3 = sekcjaWsk("Dni bez wypadku przy pracy", kolor)
        if (ost != null) {
            val dni = try {
                val d = java.time.LocalDate.parse(ost.data)
                java.time.temporal.ChronoUnit.DAYS.between(d, java.time.LocalDate.now())
            } catch (e: Exception) { -1L }
            liniaWsk(k3, if (dni >= 0) "$dni dni  (ostatni wypadek: ${dataPlWsk(ost.data)}, ${ost.wydzial.ifBlank { "-" }})" else "-", 18f, kolor, true)
        } else liniaWsk(k3, "Brak wypadków przy pracy w ${rokWsk - 1} i $rokWsk r.", 18f, zielony, true)

        // 4. gotowy tekst
        val sb = StringBuilder()
        sb.append("W ${miesiaceMsc[miesWsk - 1]} $rokWsk r. ")
        if (pMies.isEmpty()) sb.append("nie odnotowano wypadków przy pracy")
        else sb.append("odnotowano ${pMies.size} ${lWyp(pMies.size)} przy pracy (" + pMies.joinToString(", ") { it.wydzial.substringBefore(" - ").ifBlank { "-" } } + ")")
        sb.append(if (dMies.isEmpty()) " ani wypadków w drodze do pracy lub z pracy. " else ", a w drodze do pracy lub z pracy: ${dMies.size}. ")
        sb.append("Od początku roku odnotowano ${pRok.size} ${lWyp(pRok.size)} przy pracy")
        if (ciez + smier + zbior == 0 && pRok.isNotEmpty()) sb.append(" (wszystkie lekkie)")
        if (ciez + smier + zbior > 0) sb.append(" (w tym ciężkie: $ciez, śmiertelne: $smier, zbiorowe: $zbior)")
        sb.append(" oraz ${dRok.size} ${lWyp(dRok.size)} w drodze do pracy lub z pracy. ")
        sb.append("W tym samym okresie ${rokWsk - 1} r. było $pPop ${lWyp(pPop)} przy pracy. ")
        if (ost != null) {
            try {
                val d = java.time.LocalDate.parse(ost.data)
                val dni = java.time.temporal.ChronoUnit.DAYS.between(d, java.time.LocalDate.now())
                sb.append("Od ostatniego wypadku przy pracy minęło $dni dni.")
            } catch (e: Exception) {}
        }
        val k4 = sekcjaWsk("Do odczytania na zebraniu", kolor)
        liniaWsk(k4, sb.toString(), 18f)
        if (stanNaWsk.isNotBlank()) {
            val s = tekst("Dane z Programu BHP: $stanNaWsk", 13f, szary)
            s.setPadding(0, dp(10), 0, 0)
            kontWsk.addView(s)
        }
        przewWsk.scrollTo(0, 0)
    }

    // ------------------------------------------------------------------
    //  KONTROLA MASZYNY - pytania z bazy (lista kontrolna, zakres) po jednym na ekranie
    //  Program BHP otwarty sam wysyła kontrole w toku (POST /kontrole), odpowiedzi czekają w telefonie
    //  i same idą do bazy (GET /kontrole_odp, potem POST /kontrole_odebrane).
    // ------------------------------------------------------------------
    private fun zbudujKontrole() {
        ekranKon = LinearLayout(this)
        ekranKon.orientation = LinearLayout.VERTICAL
        ekranKon.setPadding(dp(12), dp(12), dp(12), dp(12))
        ekranKon.setBackgroundColor(Color.rgb(245, 248, 252))
        trescKon = LinearLayout(this)
        trescKon.orientation = LinearLayout.VERTICAL
        ekranKon.addView(trescKon, LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, 0, 1f))
        val f = File(folderKon, "lista.txt")
        if (f.exists()) try { przetworzListeKon(f.readText(Charsets.UTF_8)) } catch (e: Exception) {}
    }

    private fun naglowekKon(tytul: String, wstecz: String, akcja: () -> Unit) {
        val w1 = wiersz()
        w1.addView(przycisk(wstecz, szary) { akcja() })
        w1.addView(tekst("  $tytul", 20f, kolorKon, true), lp(1f))
        w1.addView(przycisk("Zakończ", czerwony) { zakoncz() })
        trescKon.addView(w1)
    }

    private fun pokazKontrole() {
        zatrzymajKamere()
        tryb = "KONTROLA"
        aktKon = null
        setContentView(ekranKon)
        pokazListeKon()
        pokazStan()
    }

    private fun pokazListeKon() {
        widokKon = "lista"
        trescKon.removeAllViews()
        aktKon = null
        naglowekKon("Kontrola maszyny", "\u2190 Maszyny") { pokazMaszynyMenu() }
        val oczek = odpowiedziKon().size
        val st = tekst(when {
            tloWidziane() || komputerWidziany() -> "✔ Program BHP otwarty - kontrole i odpowiedzi wymieniają się same"
            else -> "Program BHP zamknięty / brak połączenia - odpowiedzi poczekają w telefonie"
        } + if (oczek > 0) "\nCzeka na wysłanie: $oczek odp." else "", 14f,
            if (tloWidziane() || komputerWidziany()) zielony else pomaranczowy)
        st.setPadding(0, dp(8), 0, dp(8))
        trescKon.addView(st)
        val bNowa = przycisk("+ Nowa kontrola  /  dane maszyny", Color.rgb(0, 121, 107), 18f) { pokazMaszynyKon() }
        trescKon.addView(bNowa, LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, dp(58)))
        val przew = ScrollView(this)
        val lista = LinearLayout(this)
        lista.orientation = LinearLayout.VERTICAL
        for (z in zleceniaKon().filter { it[0] == "N" }) {
            val mz = maszynyKon.firstOrNull { it.id.toString() == z[2] }
            val t = tekst("⏳ Zakładana: ${mz?.nazwa ?: "maszyna ${z[2]}"} - ${z[3]}\n(czeka na Program BHP)", 16f, pomaranczowy, true)
            t.setPadding(0, dp(10), 0, 0)
            lista.addView(t)
        }
        if (kontroleKon.isEmpty()) {
            lista.addView(tekst(if (wersjaKon.isBlank()) "Lista kontroli jeszcze nie przyszła - otwórz Program BHP na komputerze (GlobalProtect włączony)."
                else "Nie ma kontroli w toku. Załóż kontrolę w Programie BHP (Maszyny -> Kontrola maszyny -> Nowa kontrola) - pojawi się tu sama.", 17f, szary))
        }
        for (k in kontroleKon) {
            val ile = k.pytania.size
            val odp = k.pytania.count { odpKon(it).first.isNotEmpty() }
            val b = przycisk("${k.maszyna}\n${k.opis}\nodpowiedzi: $odp z $ile", if (odp >= ile && ile > 0) zielony else kolorKon, 17f) {
                aktKon = k
                biezKon = k.pytania.indexOfFirst { odpKon(it).first.isEmpty() }.let { if (it < 0) 0 else it }
                pokazPytanieKon()
            }
            b.gravity = Gravity.START or Gravity.CENTER_VERTICAL
            val p = LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, LinearLayout.LayoutParams.WRAP_CONTENT)
            p.topMargin = dp(10)
            lista.addView(b, p)
        }
        przew.addView(lista)
        trescKon.addView(przew, LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, 0, 1f))
    }

    // odpowiedź i uwagi pytania: czekająca w telefonie, a gdy brak - z bazy
    private fun odpKon(p: PytanieKon): Pair<String, String> {
        val o = odpowiedziKon()[kluczKon(p)]
        return if (o != null) Pair(o.odp, o.uwagi) else Pair(p.odpPc, p.uwagiPc)
    }

    private fun kluczKon(p: PytanieKon) = "${p.idK}|${p.czesc}|${p.poz}"

    private fun zlaKon(p: PytanieKon, odp: String) = odp.isNotEmpty() && odp != "nie dotyczy" && odp != p.prawid

    private fun pokazPytanieKon(pokazUwagi: Boolean = false) {
        val k = aktKon ?: return pokazListeKon()
        if (k.pytania.isEmpty()) return pokazListeKon()
        biezKon = biezKon.coerceIn(0, k.pytania.size - 1)
        val p = k.pytania[biezKon]
        val (odp, uwagi) = odpKon(p)
        widokKon = "pytanie"
        trescKon.removeAllViews()
        naglowekKon(k.maszyna, "← Lista") { pokazListeKon() }
        val ileOdp = k.pytania.count { odpKon(it).first.isNotEmpty() }
        val licz = tekst("${p.kod}   |   pytanie ${biezKon + 1} z ${k.pytania.size}   |   odpowiedzi $ileOdp", 15f, kolorKon, true)
        licz.setPadding(0, dp(6), 0, dp(2))
        val wl = wiersz()
        wl.addView(licz, lp(1f))
        val mk = maszynyKon.firstOrNull { it.id == k.idM }
        if (mk != null) wl.addView(przycisk("Dane maszyny", kolorKon, 13f) { pokazMaszyneKon(mk) { pokazPytanieKon() } })
        trescKon.addView(wl)
        trescKon.addView(tekst(p.naglowek, 13f, szary))

        val karta = LinearLayout(this)
        karta.orientation = LinearLayout.VERTICAL
        karta.setPadding(dp(16), dp(14), dp(16), dp(16))
        val tlo = GradientDrawable()
        tlo.cornerRadius = dp(16).toFloat()
        tlo.setColor(Color.WHITE)
        tlo.setStroke(dp(1), Color.rgb(220, 225, 232))
        karta.background = tlo
        val tPyt = tekst(p.tresc, 21f, Color.rgb(33, 33, 33), true)
        tPyt.setLineSpacing(0f, 1.12f)
        karta.addView(tPyt)
        if (p.wskaz.isNotBlank()) {
            val tw = tekst(p.wskaz, 15f, szary)
            tw.setPadding(0, dp(10), 0, 0)
            karta.addView(tw)
        }
        val tOdp = tekst(when (odp) {
            "" -> "Bez odpowiedzi"
            else -> "Odpowiedź: ${odp.uppercase()}" + (if (zlaKon(p, odp)) "  (nieprawidłowa)" else "") +
                (if (uwagi.isNotBlank()) "\nUwagi: $uwagi" else "")
        }, 17f, when {
            odp.isEmpty() -> szary
            zlaKon(p, odp) -> czerwony
            odp == "nie dotyczy" -> szary
            else -> zielony
        }, true)
        tOdp.setPadding(0, dp(14), 0, 0)
        karta.addView(tOdp)

        // uwagi - przy złej odpowiedzi: słownik + zapisane + własna
        if (pokazUwagi && zlaKon(p, odp)) {
            val tu = tekst("Uwagi do protokołu (zaznacz jedną lub kilka):", 16f, czerwony, true)
            tu.setPadding(0, dp(16), 0, dp(4))
            karta.addView(tu)
            val zapisane = uwagi.split("; ").map { it.trim() }.filter { it.isNotEmpty() }
            val wszystkie = (p.slownik + zapisane).distinct()
            val pola = mutableListOf<CheckBox>()
            for (u in wszystkie) {
                val cb = CheckBox(this)
                cb.text = u
                cb.textSize = 17f
                cb.isChecked = zapisane.contains(u)
                cb.setPadding(dp(4), dp(8), 0, dp(8))
                karta.addView(cb)
                pola.add(cb)
            }
            val ed = EditText(this)
            ed.hint = "Własna uwaga (dopisze się do słownika)"
            ed.textSize = 17f
            ed.inputType = InputType.TYPE_CLASS_TEXT or InputType.TYPE_TEXT_FLAG_CAP_SENTENCES
            karta.addView(ed)
            val bz = przycisk("Zapisz uwagi i dalej →", niebieski, 18f) {
                val wybrane = pola.filter { it.isChecked }.map { it.text.toString() }.toMutableList()
                val wl = ed.text.toString().trim()
                if (wl.isNotEmpty() && !wybrane.contains(wl)) wybrane.add(wl)
                zapiszOdpKon(p, odp, wybrane.joinToString("; "), wl)
                przejdzKon(1)
            }
            val pz = LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, dp(58))
            pz.topMargin = dp(10)
            karta.addView(bz, pz)
        }
        val przew = ScrollView(this)
        przew.addView(karta)
        val pk = LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, 0, 1f)
        pk.topMargin = dp(6)
        trescKon.addView(przew, pk)

        // odpowiedzi
        val w2 = wiersz()
        w2.addView(przyciskOdpKon("TAK", zielony, odp == "tak") { odpowiedzKon("tak") }, lpKom(1f))
        w2.addView(przyciskOdpKon("NIE", czerwony, odp == "nie") { odpowiedzKon("nie") }, lpKom(1f, 8))
        w2.addView(przyciskOdpKon("NIE\nDOTYCZY", szary, odp == "nie dotyczy") { odpowiedzKon("nie dotyczy") }, lpKom(1f, 8))
        val p2 = LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, LinearLayout.LayoutParams.WRAP_CONTENT)
        p2.topMargin = dp(10)
        trescKon.addView(w2, p2)
        val w3 = wiersz()
        w3.addView(przycisk("← Poprzednie", niebieski, 15f) { przejdzKon(-1) }, lpKom(1f))
        w3.addView(przycisk("Bez odpowiedzi →", pomaranczowy, 15f) { nastepneBezKon() }, lpKom(1f, 8))
        w3.addView(przycisk("Następne →", niebieski, 15f) { przejdzKon(1) }, lpKom(1f, 8))
        val p3 = LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, LinearLayout.LayoutParams.WRAP_CONTENT)
        p3.topMargin = dp(8)
        trescKon.addView(w3, p3)
        przew.post { przew.scrollTo(0, 0) }
    }

    // przycisk odpowiedzi - wybrana pełnym kolorem z ptaszkiem, pozostałe przygaszone
    private fun przyciskOdpKon(t: String, kolor: Int, wybrany: Boolean, akcja: () -> Unit): Button {
        val b = przycisk(if (wybrany) "✔ $t" else t, kolor, 19f) { akcja() }
        b.alpha = if (wybrany) 1f else 0.75f
        return b
    }

    private fun odpowiedzKon(odp: String) {
        val k = aktKon ?: return
        val p = k.pytania.getOrNull(biezKon) ?: return
        val stareUwagi = odpKon(p).second
        ton?.startTone(ToneGenerator.TONE_PROP_BEEP, 100)
        if (zlaKon(p, odp)) {
            // zła odpowiedź - zostań na pytaniu i pokaż uwagi
            zapiszOdpKon(p, odp, stareUwagi, "")
            pokazPytanieKon(true)
        } else {
            zapiszOdpKon(p, odp, "", "")
            przejdzKon(1)
        }
    }

    private fun przejdzKon(o: Int) {
        val k = aktKon ?: return
        val n = biezKon + o
        if (n >= k.pytania.size) {
            Toast.makeText(this, "To było ostatnie pytanie - odpowiedzi: ${k.pytania.count { odpKon(it).first.isNotEmpty() }} z ${k.pytania.size}", Toast.LENGTH_LONG).show()
            pokazListeKon()
            return
        }
        biezKon = n.coerceAtLeast(0)
        pokazPytanieKon()
    }

    private fun nastepneBezKon() {
        val k = aktKon ?: return
        val n = k.pytania.size
        for (i in 1..n) {
            val j = (biezKon + i) % n
            if (odpKon(k.pytania[j]).first.isEmpty()) {
                biezKon = j
                pokazPytanieKon()
                return
            }
        }
        Toast.makeText(this, "Wszystkie pytania mają odpowiedź", Toast.LENGTH_LONG).show()
    }

    // ---- odpowiedzi czekające w telefonie: plik odpowiedzi.txt  "sekw|idK|czesc|poz|odp|uwagi|własna" (UTF-8)
    private fun odpowiedziKon(): LinkedHashMap<String, OdpKon> {
        val wyn = linkedMapOf<String, OdpKon>()
        val f = File(folderKon, "odpowiedzi.txt")
        if (f.exists()) for (l in f.readLines(Charsets.UTF_8)) {
            val p = l.split("|")
            if (p.size < 7) continue
            val o = OdpKon(p[0], "${p[1]}|${p[2]}|${p[3]}", p[4], p[5], p[6])
            wyn[o.klucz] = o
        }
        return wyn
    }

    private fun zapiszWszystkieOdpKon(m: Map<String, OdpKon>) {
        try {
            File(folderKon, "odpowiedzi.txt").writeText(m.values.joinToString("\n") {
                "${it.sekw}|${it.klucz}|${it.odp}|${it.uwagi}|${it.wlasna}"
            }, Charsets.UTF_8)
        } catch (e: Exception) {
        }
    }

    @Synchronized
    private fun zapiszOdpKon(p: PytanieKon, odp: String, uwagi: String, wlasna: String) {
        val m = odpowiedziKon()
        val czyste = { s: String -> s.replace("|", "/").replace("\n", " ") }
        m[kluczKon(p)] = OdpKon(System.currentTimeMillis().toString() + (m.size % 100).toString().padStart(2, '0'),
            kluczKon(p), odp, czyste(uwagi), czyste(wlasna))
        zapiszWszystkieOdpKon(m)
    }

    // ---- lista z komputera
    private fun przetworzListeKon(tekst: String) {
        val linie = tekst.replace("\r", "").split("\n")
        if (linie.isEmpty() || !linie[0].startsWith("KON|")) return
        val lista = mutableListOf<KontrolaKon>()
        val masz = mutableListOf<MaszynaKon>()
        val prz = mutableListOf<Pair<String, String>>()
        val wyd = mutableListOf<Pair<String, String>>()
        var k: KontrolaKon? = null
        var b: BudowaPytKon? = null
        fun zamknij() {
            val bb = b ?: return
            k?.pytania?.add(PytanieKon(bb.idK, bb.czesc, bb.poz, bb.kod, bb.prawid, bb.nagl, bb.tresc.toString().trim(),
                bb.wskaz.toString().trim(), bb.slownik.toList(), bb.odp, bb.uwagi))
            b = null
        }
        for (l in linie.drop(1)) {
            val p = l.split("|")
            when (p[0]) {
                "K" -> {
                    zamknij()
                    k = KontrolaKon(p.getOrElse(1) { "0" }.toIntOrNull() ?: 0, polskie(p.getOrElse(2) { "" }), polskie(p.getOrElse(3) { "" }), mutableListOf(),
                        p.getOrElse(4) { "0" }.toIntOrNull() ?: 0)
                    lista.add(k!!)
                }
                "P" -> {
                    zamknij()
                    b = BudowaPytKon(p.getOrElse(1) { "0" }.toIntOrNull() ?: 0, p.getOrElse(2) { "" }, p.getOrElse(3) { "0" }.toIntOrNull() ?: 0,
                        p.getOrElse(4) { "" }, p.getOrElse(5) { "tak" }, polskie(p.getOrElse(6) { "" }), polskie(p.getOrElse(7) { "" }))
                }
                "T" -> b?.let { if (it.tresc.isNotEmpty()) it.tresc.append("\n"); it.tresc.append(polskie(l.substring(2))) }
                "W" -> b?.let { if (it.wskaz.isNotEmpty()) it.wskaz.append("\n"); it.wskaz.append(polskie(l.substring(2))) }
                "S" -> b?.slownik?.add(polskie(l.substring(2)))
                "U" -> b?.let { it.uwagi = polskie(l.substring(2)) }
                "M" -> masz.add(MaszynaKon(p.getOrElse(1) { "0" }.toIntOrNull() ?: 0, polskie(p.getOrElse(2) { "" }), polskie(p.getOrElse(3) { "" }),
                    polskie(p.getOrElse(4) { "" }), polskie(p.getOrElse(5) { "" }), polskie(p.getOrElse(6) { "" }), polskie(p.getOrElse(7) { "" }),
                    p.getOrElse(8) { "" }, polskie(p.getOrElse(9) { "" }), polskie(p.getOrElse(10) { "" }), polskie(p.getOrElse(11) { "" }),
                    polskie(p.getOrElse(12) { "" })))
                "R" -> prz.add(Pair(polskie(p.getOrElse(1) { "" }), polskie(p.getOrElse(2) { "" })))
                "D" -> wyd.add(Pair(polskie(p.getOrElse(1) { "" }), polskie(p.getOrElse(2) { "" })))
            }
        }
        zamknij()
        wersjaKon = linie[0].substring(4).trim()
        kontroleKon = lista
        maszynyKon = masz
        przyczynyKon = prz
        wydzialyKon = wyd
        nalozZmianyKon()
    }

    // serwer: POST /kontrole  (wysyła Program BHP w tle, gdy lista w telefonie jest inna)
    override fun kontrole(tekst: String) {
        try { File(folderKon, "lista.txt").writeText(tekst, Charsets.UTF_8) } catch (e: Exception) {}
        przetworzListeKon(tekst)
        runOnUiThread {
            if (tryb == "KONTROLA" && (widokKon == "lista" || widokKon == "pytanie")) {
                val a = aktKon
                if (a == null) {
                    pokazListeKon()
                } else {
                    val nowa = kontroleKon.firstOrNull { it.id == a.id }
                    if (nowa == null) {
                        pokazListeKon()
                    } else {
                        // to samo pytanie co przed odświeżeniem (lista mogła się zmienić)
                        val klucz = a.pytania.getOrNull(biezKon)?.let { kluczKon(it) }
                        aktKon = nowa
                        val i = nowa.pytania.indexOfFirst { kluczKon(it) == klucz }
                        if (i >= 0) biezKon = i
                        // nie przerywaj wpisywania uwag - odśwież tylko widok bez panelu uwag
                        if (trescKon.findFocus() !is EditText) pokazPytanieKon()
                    }
                }
            }
        }
    }

    // serwer: GET /kontrole_odp  -> "KOD|ile" + linie "sekw|idK|czesc|poz|odp|uwagi|własna" (polskie litery jako ~a)
    override fun kontroleOdp(): String {
        val m = odpowiedziKon()
        val z = zleceniaKon()
        return "KOD|${m.size + z.size}" + m.values.joinToString("") {
            "\n${it.sekw}|${it.klucz}|${it.odp}|${doKomputera(it.uwagi)}|${doKomputera(it.wlasna)}"
        } + z.joinToString("") { "\n${it[0]}|${it[1]}|${it[2]}|${doKomputera(it[3])}|${doKomputera(it[4])}" }
    }

    // serwer: POST /kontrole_odebrane  "sekw,sekw,..." - zapisane w bazie, usuń z telefonu
    @Synchronized
    override fun kontroleOdebrane(tekst: String) {
        val zap = tekst.split(",").map { it.trim() }.filter { it.isNotEmpty() }.toSet()
        if (zap.isEmpty()) return
        val m = odpowiedziKon()
        val zostaja = m.filterValues { !zap.contains(it.sekw) }
        zapiszWszystkieOdpKon(zostaja)
        val z = zleceniaKon()
        if (z.any { zap.contains(it[1]) }) zapiszZleceniaKon(z.filter { !zap.contains(it[1]) })
    }

    private fun ileOdpKon(): Int = try { odpowiedziKon().size + zleceniaKon().size } catch (e: Exception) { 0 }

    // ---- MASZYNY: nowa kontrola z telefonu i zmiana danych maszyny (zlecenia czekają w telefonie jak odpowiedzi)
    //  plik zlecenia.txt:  "N|sekw|idM|przyczyna|data ISO"  (nowa kontrola)   "E|sekw|idM|pole|wartość"  (zmiana danych maszyny)
    private fun zleceniaKon(): MutableList<List<String>> {
        val wyn = mutableListOf<List<String>>()
        val f = File(folderKon, "zlecenia.txt")
        if (f.exists()) for (l in f.readLines(Charsets.UTF_8)) {
            val p = l.split("|")
            if (p.size >= 5 && (p[0] == "N" || p[0] == "E")) wyn.add(p.take(5))
        }
        return wyn
    }

    private fun zapiszZleceniaKon(lista: List<List<String>>) {
        try {
            File(folderKon, "zlecenia.txt").writeText(lista.joinToString("\n") { it.joinToString("|") }, Charsets.UTF_8)
        } catch (e: Exception) {
        }
    }

    @Synchronized
    private fun dodajZlecenieKon(rodzaj: String, idM: Int, a: String, b: String) {
        val l = zleceniaKon()
        val czyste = { s: String -> s.replace("|", "/").replace("\n", " ").replace("\r", " ") }
        // ta sama zmiana pola jeszcze niewysłana - zostaje najnowsza
        if (rodzaj == "E") l.removeAll { it[0] == "E" && it[2] == idM.toString() && it[3] == a }
        l.add(listOf(rodzaj, System.currentTimeMillis().toString() + (l.size % 100).toString().padStart(2, '0'), idM.toString(), czyste(a), czyste(b)))
        zapiszZleceniaKon(l)
    }

    // zmiany danych czekające w telefonie - nałożone na listę maszyn z komputera
    private fun nalozZmianyKon() {
        for (z in zleceniaKon()) {
            if (z[0] != "E") continue
            val m = maszynyKon.firstOrNull { it.id.toString() == z[2] } ?: continue
            ustawPoleMaszynyKon(m, z[3], z[4])
        }
    }

    private fun ustawPoleMaszynyKon(m: MaszynaKon, pole: String, w: String) {
        when (pole) {
            "nazwa" -> m.nazwa = w
            "typ" -> m.typ = w
            "producent_typ" -> m.prod = w
            "nr_wewnetrzny" -> m.nrWewn = w
            "rok_budowy" -> m.rok = w
            "lokalizacja" -> m.lokal = w
            "odpowiedzialny" -> m.odpow = w
            "uwagi" -> m.uwagi = w
            "wydzial" -> m.wydz = w
        }
    }

    // wybór maszyny: szukanie po nazwie / numerach / wydziale
    private fun pokazMaszynyKon() {
        widokKon = "maszyny"
        trescKon.removeAllViews()
        aktKon = null
        naglowekKon("Wybierz maszynę", "← Lista") { pokazListeKon() }
        val ed = EditText(this)
        ed.hint = "Szukaj: nazwa, nr inw., nr wewn., wydział"
        ed.textSize = 18f
        ed.setSingleLine()
        trescKon.addView(ed)
        val przew = ScrollView(this)
        val lista = LinearLayout(this)
        lista.orientation = LinearLayout.VERTICAL
        przew.addView(lista)
        trescKon.addView(przew, LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, 0, 1f))
        fun wypelnij(szuk: String) {
            lista.removeAllViews()
            val s = szuk.trim().lowercase()
            val pasuje = maszynyKon.filter {
                s.isEmpty() || "${it.nazwa} ${it.nrInw} ${it.nrWewn} ${it.wydz} ${it.typ}".lowercase().contains(s)
            }
            if (maszynyKon.isEmpty()) lista.addView(tekst("Lista maszyn jeszcze nie przyszła - otwórz Program BHP na komputerze.", 17f, szary))
            for (m in pasuje.take(80)) {
                val b = przycisk("${m.nazwa}\nnr inw. ${m.nrInw}" + (if (m.nrWewn.isNotBlank()) "  |  nr wewn. ${m.nrWewn}" else "") +
                    (if (m.wydz.isNotBlank()) "  |  ${m.wydz}" else "") + (if (m.ostatnia.isNotBlank()) "\nostatnia kontrola: ${m.ostatnia}" else ""),
                    kolorKon, 16f) { pokazMaszyneKon(m) { pokazMaszynyKon() } }
                b.gravity = Gravity.START or Gravity.CENTER_VERTICAL
                val p = LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, LinearLayout.LayoutParams.WRAP_CONTENT)
                p.topMargin = dp(8)
                lista.addView(b, p)
            }
            if (pasuje.size > 80) lista.addView(tekst("... i ${pasuje.size - 80} więcej - zawęź szukanie", 15f, szary))
        }
        ed.addTextChangedListener(object : android.text.TextWatcher {
            override fun afterTextChanged(e: android.text.Editable?) { wypelnij(e?.toString() ?: "") }
            override fun beforeTextChanged(s: CharSequence?, a: Int, b: Int, c: Int) {}
            override fun onTextChanged(s: CharSequence?, a: Int, b: Int, c: Int) {}
        })
        wypelnij("")
    }

    // dane maszyny (do poprawy) + założenie nowej kontroli
    private fun pokazMaszyneKon(m: MaszynaKon, wroc: () -> Unit) {
        widokKon = "maszyna"
        trescKon.removeAllViews()
        naglowekKon("Maszyna", "← Wstecz") { wroc() }
        val przew = ScrollView(this)
        val k = LinearLayout(this)
        k.orientation = LinearLayout.VERTICAL
        k.setPadding(0, dp(6), 0, dp(12))
        k.addView(tekst("nr inw. ${m.nrInw}", 15f, szary, true))
        val pola = linkedMapOf<String, EditText>()
        fun pole(etyk: String, klucz: String, wart: String, liczba: Boolean = false) {
            val t = tekst(etyk, 14f, kolorKon, true)
            t.setPadding(0, dp(10), 0, 0)
            k.addView(t)
            val e = EditText(this)
            e.setText(wart)
            e.textSize = 18f
            e.inputType = if (liczba) InputType.TYPE_CLASS_NUMBER else InputType.TYPE_CLASS_TEXT or InputType.TYPE_TEXT_FLAG_CAP_SENTENCES
            k.addView(e)
            pola[klucz] = e
        }
        pole("Nazwa", "nazwa", m.nazwa)
        pole("Typ", "typ", m.typ)
        pole("Producent / model", "producent_typ", m.prod)
        pole("Nr wewnętrzny", "nr_wewnetrzny", m.nrWewn)
        pole("Rok budowy (produkcji)", "rok_budowy", m.rok, true)
        pole("Lokalizacja", "lokalizacja", m.lokal)
        pole("Odpowiedzialny", "odpowiedzialny", m.odpow)
        pole("Uwagi", "uwagi", m.uwagi)
        val tw = tekst("Wydział", 14f, kolorKon, true)
        tw.setPadding(0, dp(10), 0, 0)
        k.addView(tw)
        val spW = Spinner(this)
        val opW = listOf("(bez zmiany: ${m.wydz.ifBlank { "brak" }})") + wydzialyKon.map { "${it.first}  ${it.second}" }
        spW.adapter = ArrayAdapter(this, android.R.layout.simple_spinner_dropdown_item, opW)
        k.addView(spW)
        val bz = przycisk("Zapisz dane maszyny", niebieski, 18f) {
            var ile = 0
            for ((klucz, e) in pola) {
                val nowa = e.text.toString().trim()
                val stara = when (klucz) {
                    "nazwa" -> m.nazwa; "typ" -> m.typ; "producent_typ" -> m.prod; "nr_wewnetrzny" -> m.nrWewn
                    "rok_budowy" -> m.rok; "lokalizacja" -> m.lokal; "odpowiedzialny" -> m.odpow; else -> m.uwagi
                }
                if (klucz == "rok_budowy" && nowa.isNotEmpty() && (nowa.length != 4 || nowa.toIntOrNull() == null)) {
                    Toast.makeText(this, "Rok budowy wpisz 4 cyframi, np. 2015", Toast.LENGTH_LONG).show()
                    return@przycisk
                }
                if (klucz == "nazwa" && nowa.isEmpty()) {
                    Toast.makeText(this, "Nazwa maszyny nie może być pusta", Toast.LENGTH_LONG).show()
                    return@przycisk
                }
                if (nowa != stara.trim()) {
                    dodajZlecenieKon("E", m.id, klucz, nowa)
                    ustawPoleMaszynyKon(m, klucz, nowa)
                    ile++
                }
            }
            if (spW.selectedItemPosition > 0) {
                val kod = wydzialyKon[spW.selectedItemPosition - 1].first
                if (kod != m.wydz) {
                    dodajZlecenieKon("E", m.id, "wydzial", kod)
                    m.wydz = kod
                    ile++
                }
            }
            Toast.makeText(this, if (ile > 0) "Zmienione pola: $ile - pójdą do bazy same" else "Bez zmian", Toast.LENGTH_LONG).show()
            if (ile > 0) pokazMaszyneKon(m, wroc)
        }
        val pz = LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, dp(58))
        pz.topMargin = dp(12)
        k.addView(bz, pz)

        // nowa kontrola
        val tn = tekst("Nowa kontrola tej maszyny", 18f, Color.rgb(0, 121, 107), true)
        tn.setPadding(0, dp(22), 0, dp(4))
        k.addView(tn)
        if (m.ostatnia.isNotBlank()) k.addView(tekst("Ostatnia: ${m.ostatnia}", 15f,
            if (m.ostatnia.contains("przekazana")) szary else pomaranczowy))
        val tp = tekst("Przyczyna", 14f, kolorKon, true)
        tp.setPadding(0, dp(8), 0, 0)
        k.addView(tp)
        val spP = Spinner(this)
        spP.adapter = ArrayAdapter(this, android.R.layout.simple_spinner_dropdown_item,
            przyczynyKon.map { "${it.first}  (${it.second})" })
        k.addView(spP)
        val td = tekst("Data kontroli (DD.MM.RRRR)", 14f, kolorKon, true)
        td.setPadding(0, dp(8), 0, 0)
        k.addView(td)
        val edD = EditText(this)
        val c = java.util.Calendar.getInstance()
        edD.setText(String.format("%02d.%02d.%04d", c.get(java.util.Calendar.DAY_OF_MONTH), c.get(java.util.Calendar.MONTH) + 1, c.get(java.util.Calendar.YEAR)))
        edD.textSize = 18f
        poleDatyPl(edD)
        k.addView(edD)
        val bn = przycisk("Załóż kontrolę", Color.rgb(0, 121, 107), 18f) {
            if (przyczynyKon.isEmpty()) {
                Toast.makeText(this, "Brak listy przyczyn - otwórz Program BHP", Toast.LENGTH_LONG).show()
                return@przycisk
            }
            val iso = isoZPlAud(edD.text.toString())
            if (iso == null) {
                Toast.makeText(this, "Datę wpisz jako DD.MM.RRRR (same cyfry - kropki wstawią się same)", Toast.LENGTH_LONG).show()
                return@przycisk
            }
            val prz = przyczynyKon[spP.selectedItemPosition.coerceAtLeast(0)]
            val zaloz = {
                dodajZlecenieKon("N", m.id, prz.first, iso)
                Toast.makeText(this, "Kontrola założy się w Programie BHP i za kilka sekund będzie na liście", Toast.LENGTH_LONG).show()
                pokazListeKon()
            }
            if (m.ostatnia.isNotBlank() && !m.ostatnia.contains("przekazana")) {
                okno("Maszyna ma niezakończoną kontrolę", "Ostatnia: ${m.ostatnia}\nZałożyć mimo to kolejną (${prz.second})?", null,
                    listOf(Triple("Załóż", Color.rgb(0, 121, 107)) { zaloz() }, Triple("Anuluj", szary) {}), {})
            } else zaloz()
        }
        val pn = LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, dp(58))
        pn.topMargin = dp(12)
        k.addView(bn, pn)
        przew.addView(k)
        trescKon.addView(przew, LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, 0, 1f))
    }

    // polskie litery -> ~a ~c ... (jak lista z komputera, tylko w drugą stronę)
    private fun doKomputera(s: String): String {
        val z = "acelnosxzACELNOSXZ"
        val na = "ąćęłńóśźżĄĆĘŁŃÓŚŹŻ"
        val b = StringBuilder()
        for (c in s) {
            val k = na.indexOf(c)
            when {
                k >= 0 -> b.append('~').append(z[k])
                c == '|' -> b.append('/')
                c == '\n' || c == '\r' -> b.append(' ')
                c.code in 32..126 -> b.append(c)
                c == '–' || c == '—' -> b.append('-')
                c == '„' || c == '”' || c == '“' -> b.append('"')
                else -> b.append(' ')
            }
        }
        return b.toString()
    }

    // ------------------------------------------------------------------
    //  APARAT
    // ------------------------------------------------------------------
    private fun uruchomKamere() {
        if (skaner == null) {
            val opcje = BarcodeScannerOptions.Builder()
                .setBarcodeFormats(
                    Barcode.FORMAT_EAN_8, Barcode.FORMAT_EAN_13, Barcode.FORMAT_UPC_A,
                    Barcode.FORMAT_UPC_E, Barcode.FORMAT_CODE_128, Barcode.FORMAT_CODE_39,
                    Barcode.FORMAT_QR_CODE
                )
                .build()
            skaner = BarcodeScanning.getClient(opcje)
        }
        val przyszly = ProcessCameraProvider.getInstance(this)
        przyszly.addListener({
            try {
                val dostawca = przyszly.get()
                dostawcaKamery = dostawca
                if (tryb == "MENU") return@addListener
                val preview = Preview.Builder().build()
                preview.setSurfaceProvider((podgladAkt ?: podgladWyd).surfaceProvider)
                val analiza = ImageAnalysis.Builder()
                    .setBackpressureStrategy(ImageAnalysis.STRATEGY_KEEP_ONLY_LATEST)
                    .build()
                analiza.setAnalyzer(watekKamery) { proxy -> analizuj(proxy) }
                dostawca.unbindAll()
                kamera = dostawca.bindToLifecycle(this, CameraSelector.DEFAULT_BACK_CAMERA, preview, analiza)
            } catch (e: Exception) {
                tKod.text = "Błąd aparatu: ${e.message}"
                tKod.setTextColor(czerwony)
            }
        }, ContextCompat.getMainExecutor(this))
    }

    private fun zatrzymajKamere() {
        try {
            dostawcaKamery?.unbindAll()
        } catch (e: Exception) {
        }
        kamera = null
        latarka = false
        if (::bLatarka.isInitialized) bLatarka.text = "Latarka"
    }

    @androidx.annotation.OptIn(ExperimentalGetImage::class)
    private fun analizuj(proxy: ImageProxy) {
        val obrazKamery = proxy.image
        val s = skaner
        if (obrazKamery == null || s == null) {
            proxy.close()
            return
        }
        val obraz = InputImage.fromMediaImage(obrazKamery, proxy.imageInfo.rotationDegrees)
        s.process(obraz)
            .addOnSuccessListener { kody -> obsluzKody(kody) }
            .addOnCompleteListener { proxy.close() }
    }

    private fun obsluzKody(kody: List<Barcode>) {
        if (tryb == "MENU") return
        if (!naWydaniu) {
            if (oknoOtwarte) return
            if (!uzbrojony) return                   // jak w Wydaniu: kod tylko po naciśnięciu SKANUJ
            val kod = kody.firstOrNull { it.format != Barcode.FORMAT_QR_CODE && !it.rawValue.isNullOrEmpty() }?.rawValue ?: return
            ustawSkanuj(false)                        // jeden kod na jedno naciśnięcie
            kodWKadrze = kod
            ostatnioWidziany = SystemClock.elapsedRealtime()
            ostatnioWyslany = ostatnioWidziany
            kodMagazynu(kod)
            return
        }
        // QR z listą (zapasowo, gdy nie ma sieci)
        val qr = kody.firstOrNull { it.format == Barcode.FORMAT_QR_CODE && (it.rawValue ?: "").startsWith("BHP1") }
        if (qr != null) {
            val t = qr.rawValue ?: return
            if (t != listaTekst) wczytajListe(t)
            return
        }
        if (!uzbrojony) return                       // bez SKANUJ aparat tylko pokazuje obraz
        val kod = kody.firstOrNull { it.format != Barcode.FORMAT_QR_CODE && !it.rawValue.isNullOrEmpty() }?.rawValue ?: return
        ustawSkanuj(false)                            // jeden kod na jedno naciśnięcie
        kodWKadrze = kod
        ostatnioWidziany = SystemClock.elapsedRealtime()
        wyslij(kod)
    }

    private fun ustawSkanuj(tak: Boolean) {
        uzbrojony = tak
        handler.removeCallbacks(rozbroj)
        for (b in listOfNotNull(if (::bSkanuj.isInitialized) bSkanuj else null, if (::bSkanujMag.isInitialized) bSkanujMag else null)) {
            val tlo = GradientDrawable()
            tlo.cornerRadius = dp(10).toFloat()
            tlo.setColor(if (tak) pomaranczowy else niebieski)
            b.background = tlo
            b.text = if (tak) "SKANUJĘ... (dotknij = stop)" else "SKANUJ"
        }
        if (tak) handler.postDelayed(rozbroj, 6000)
    }

    private fun wyslij(kod: String) {
        ostatnioWyslany = SystemClock.elapsedRealtime()
        val polecenie = kod.startsWith("-")           // "-" cofnij ostatni, "-<kod>" cofnij tę sztukę
        if (!polecenie) ostatniWyslanyKod = kod
        val nr: Int
        synchronized(skany) {
            nr = nastepnyNr
            skany.add(Skan(nastepnyNr, kod))
            nastepnyNr++
            while (skany.size > 500) skany.removeAt(0)
        }
        if (polecenie) return
        tKod.text = kod
        tKod.setTextColor(niebieski)
        ton?.startTone(ToneGenerator.TONE_PROP_BEEP, 120)
        (podgladAkt ?: podgladWyd).performHapticFeedback(HapticFeedbackConstants.LONG_PRESS)
        if (!komputerWidziany()) {
            tWynik.text = "Komputer nie odbiera - kod czeka. Otwórz Wydanie i kliknij \"Lista na telefon\"."
            tWynik.setTextColor(czerwony)
        }
        sprawdzNaLiscie(kod, nr)
    }

    private fun ponowTenSam() {
        val k = ostatniWyslanyKod
        if (k == null) {
            Toast.makeText(this, "Najpierw zeskanuj kod", Toast.LENGTH_SHORT).show()
            return
        }
        wyslij(k)
    }

    private fun wyslijRecznie() {
        val k = eReczny.text.toString().trim()
        if (k.isEmpty()) return
        wyslij(k)
        eReczny.setText("")
    }

    private fun cofnij() {
        wyslij("-")
        val nr = cofanie.removeLastOrNull()
        if (nr != null) usunSztuke(nr)
        tWynik.text = "Cofnięto ostatni skan (też w komputerze)"
        tWynik.setTextColor(szary)
        pokazListe()
    }

    // sztuka o numerze skanu - usunięcie z listy
    private fun usunSztuke(nr: Int): Boolean {
        for (p in lista) {
            val i = p.skany.indexOfFirst { it.nr == nr }
            if (i >= 0) {
                p.skany.removeAt(i)
                p.uwaga = przelicUwage(p)
                return true
            }
        }
        return false
    }

    private fun przelicUwage(p: Pozycja): Boolean {
        val inny = p.skany.any { s ->
            p.rozmiar.isNotBlank() && p.rozmiar != "-" && s.wpis.rozmiar != "-" && !s.wpis.rozmiar.equals(p.rozmiar, ignoreCase = true)
        }
        return inny || p.skany.size > p.ilosc
    }

    // wynik z komputera: odrzucona sztuka znika z listy telefonu (lista = to, co w komputerze)
    private fun potwierdzSztuke(nr: Int, dodano: Boolean) {
        if (nr < 0) return
        if (dodano) {
            for (p in lista) p.skany.firstOrNull { it.nr == nr }?.ok = true
        } else if (usunSztuke(nr)) {
            cofanie.remove(nr)
        }
        pokazListe()
    }

    // dotknięcie pozycji na liście - wybór sztuki do cofnięcia
    private fun cofnijWybrana(p: Pozycja) {
        if (p.skany.isEmpty()) {
            Toast.makeText(this, "Ta pozycja nie ma zeskanowanych sztuk", Toast.LENGTH_SHORT).show()
            return
        }
        val opisy = p.skany.map { s ->
            (if (p.warianty.size > 1 && s.wpis.wariant < p.warianty.size) p.warianty[s.wpis.wariant] + " " else "") +
                    (if (s.wpis.rozmiar == "-") "bez rozmiaru" else "rozm. " + s.wpis.rozmiar) + "   (kod " + s.kod + ")"
        }.toTypedArray()
        AlertDialog.Builder(this)
            .setTitle("Cofnij sztukę: " + p.nazwa)
            .setItems(opisy) { _, i ->
                val s = p.skany.getOrNull(i) ?: return@setItems
                wyslij("-" + s.kod)
                p.skany.removeAt(i)
                cofanie.remove(s.nr)
                p.uwaga = przelicUwage(p)
                tWynik.text = "Cofnięto: " + opisy[i] + " (też w komputerze)"
                tWynik.setTextColor(szary)
                pokazListe()
            }
            .setNegativeButton("Anuluj", null)
            .show()
    }

    private fun przelaczLatarke() {
        val k = kamera ?: return
        latarka = !latarka
        k.cameraControl.enableTorch(latarka)
        bLatarka.text = if (latarka) "Latarka: wł." else "Latarka"
    }

    // ------------------------------------------------------------------
    //  LISTA DO WYDANIA
    //  BHP1 \n nazwa|ilosc|rozmiar|wariant0,wariant1|r195=35.0;w12=-.0;e5902...=42.1
    // ------------------------------------------------------------------
    // ------------------------------------------------------------------
    //  AUDYTY: Apteczki, Chemia, P.poż i BHP, Defibrylatory AED - jeden krok na ekranie, duży tekst
    //  Program BHP otwarty (okna audytów nie trzeba otwierać) sam wysyła obszary, pytania, wyposażenie apteczek,
    //  dane defibrylatorów i podpowiedzi ze spisu chemii (POST /audyty). Audyt w toku zapisuje się w telefonie
    //  po każdej odpowiedzi; zakończony czeka w telefonie i sam idzie do bazy (GET /audyty_odp, POST /audyty_odebrane).
    //  Pytania: OK (2 pkt) / +/- (1 pkt) / NOK (0 pkt) / nie dotyczy; przy +/- i NOK opis niezgodności.
    //  Apteczka: najpierw wyposażenie (jest / brakuje, termin) - kompletność i terminy liczą się same.
    //  Defibrylator: najpierw urządzenie (terminy elektrod, sygnalizacja) - bateria i elektrody liczą się same.
    // ------------------------------------------------------------------
    private class RodzajAud(val kod: String, val nazwa: String)
    private class ObszarAud(val id: Int, val rodzaj: String, val nazwa: String, val osoba: String, val zrobiony: String,
                            val niestd: Boolean, val model: String, val sn: String, val elDo: String, val pedDo: String)
    private class PytanieAud(val id: Int, val rodzaj: String, val nr: Int, val tresc: String, val opisyPM: List<String>,
                             val opisyNOK: List<String>, val sposob: String, val klucz: String)
    private class WypAud(val id: Int, val nazwa: String, val ilosc: Int, val jm: String, val termin: Boolean, val tylkoNiestd: Boolean)
    private class OdpAud(val ocena: String, val opis: String)
    private class WypOdp(val stan: String, val ileB: Int, val term: String, val ileT: Int, val data: String)
    private class UrzOdp(val el: String, val ped: String, val bat: Boolean, val elS: Boolean, val uszk: Boolean, val model: String, val sn: String)
    private class AudytRob(val lokId: Int, var data: String, var osoba: String, val odp: LinkedHashMap<Int, OdpAud>,
                           val wyp: LinkedHashMap<Int, WypOdp>, var urz: UrzOdp?)
    private class KrokAud(val typ: Char, val wyp: WypAud? = null, val pyt: PytanieAud? = null)   // W wyposażenie, E urządzenie, P pytanie
    private var rodzajeAud: List<RodzajAud> = emptyList()
    private var obszaryAud: List<ObszarAud> = emptyList()
    private var pytaniaAud: List<PytanieAud> = emptyList()
    private var wyposazenieAud: List<WypAud> = emptyList()
    private var podpowiedziAud: Map<Int, Map<String, Pair<Boolean, String>>> = emptyMap()   // lokId -> klucz -> (nie dotyczy, tekst)
    private var dniUsunAud = 7
    private var progKAud = 10
    private var progTAud = 6
    private var dniOstrzAud = 90
    @Volatile private var wersjaAud = ""
    private var rodzajAud = ""
    private var obszarAud: ObszarAud? = null
    private var robAud: AudytRob? = null
    private var krokiAud: List<KrokAud> = emptyList()
    private var biezAud = 0
    private var widokAud = "rodzaje"          // rodzaje / obszary / start / krok / podsumowanie
    private val kolorAud = Color.rgb(230, 81, 0)
    private val folderAud: File by lazy { File(filesDir, "audyty").apply { mkdirs() } }
    private lateinit var ekranAud: LinearLayout
    private lateinit var trescAud: LinearLayout

    private fun zbudujAudyty() {
        ekranAud = LinearLayout(this)
        ekranAud.orientation = LinearLayout.VERTICAL
        ekranAud.setPadding(dp(12), dp(12), dp(12), dp(12))
        ekranAud.setBackgroundColor(Color.rgb(245, 248, 252))
        trescAud = LinearLayout(this)
        trescAud.orientation = LinearLayout.VERTICAL
        ekranAud.addView(trescAud, LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, 0, 1f))
        val f = File(folderAud, "lista.txt")
        if (f.exists()) try { przetworzListeAud(f.readText(Charsets.UTF_8)) } catch (e: Exception) {}
    }

    private fun naglowekAud(tytul: String, wstecz: String, akcja: () -> Unit) {
        val w1 = wiersz()
        w1.addView(przycisk(wstecz, szary) { akcja() })
        w1.addView(tekst("  $tytul", 20f, kolorAud, true), lp(1f))
        w1.addView(przycisk("Zakończ", czerwony) { zakoncz() })
        trescAud.addView(w1)
    }

    private fun kolorRodzajuAud(kod: String) = when (kod) {
        "APT" -> Color.rgb(46, 125, 50)
        "CHEM" -> Color.rgb(106, 27, 154)
        "AED" -> Color.rgb(198, 40, 40)
        else -> kolorAud
    }

    private fun nazwaRodzajuAud(kod: String) = rodzajeAud.firstOrNull { it.kod == kod }?.nazwa ?: kod

    private fun pokazAudyty() {
        zatrzymajKamere()
        tryb = "AUDYT"
        setContentView(ekranAud)
        pokazRodzajeAud()
        pokazStan()
    }

    private fun stanPolaczeniaAud(): TextView {
        val oczek = gotoweAud().size
        val pol = tloWidziane() || komputerWidziany()
        val st = tekst((if (pol) "✔ Program BHP otwarty - audyty wymieniają się same"
            else "Program BHP zamknięty / brak połączenia - zakończone audyty poczekają w telefonie") +
            (if (oczek > 0) "\nCzeka na wysłanie do Programu BHP: $oczek" else ""), 14f, if (pol) zielony else pomaranczowy)
        st.setPadding(0, dp(8), 0, dp(8))
        return st
    }

    private fun pokazRodzajeAud() {
        widokAud = "rodzaje"
        trescAud.removeAllViews()
        naglowekAud("Audyty", "← Menu") { pokazStart() }
        trescAud.addView(stanPolaczeniaAud())
        if (rodzajeAud.isEmpty()) {
            trescAud.addView(tekst("Lista audytów jeszcze nie przyszła - otwórz Program BHP na komputerze (GlobalProtect włączony).", 17f, szary))
            return
        }
        val przew = ScrollView(this)
        val kol = LinearLayout(this)
        kol.orientation = LinearLayout.VERTICAL
        for (r in rodzajeAud) {
            val ile = obszaryAud.count { it.rodzaj == r.kod }
            val zrob = obszaryAud.count { it.rodzaj == r.kod && it.zrobiony.isNotBlank() }
            val wToku = obszaryAud.count { it.rodzaj == r.kod && File(folderAud, "robocze_${it.id}.txt").exists() }
            kol.addView(przycisk("${r.nazwa}\nzrobione w tym kwartale: $zrob z $ile" + (if (wToku > 0) "   |   w toku: $wToku" else ""),
                kolorRodzajuAud(r.kod), 20f) {
                rodzajAud = r.kod
                pokazObszaryAud()
            }, lpWysoki(12))
        }
        przew.addView(kol)
        trescAud.addView(przew, LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, 0, 1f))
    }

    private fun pokazObszaryAud() {
        widokAud = "obszary"
        trescAud.removeAllViews()
        val kolor = kolorRodzajuAud(rodzajAud)
        naglowekAud(nazwaRodzajuAud(rodzajAud), "← Audyty") { pokazRodzajeAud() }
        trescAud.addView(stanPolaczeniaAud())
        val lista = obszaryAud.filter { it.rodzaj == rodzajAud }
        val got = gotoweAud()
        val zrob = lista.count { it.zrobiony.isNotBlank() }
        val tk = tekst("Kwartał: zrobione $zrob z ${lista.size}.  Wybierz:", 16f, kolor, true)
        tk.setPadding(0, dp(2), 0, dp(4))
        trescAud.addView(tk)
        val przew = ScrollView(this)
        val kol = LinearLayout(this)
        kol.orientation = LinearLayout.VERTICAL
        if (lista.isEmpty()) kol.addView(tekst("Brak obszarów - otwórz Program BHP na komputerze.", 17f, szary))
        for (o in lista) {
            val rob = wczytajRobAud(o.id)
            val wyslany = got.any { it.lokId == o.id }
            val (opis, kol2) = when {
                wyslany -> Pair("⏳ zakończony w telefonie - czeka na Program BHP", niebieski)
                rob != null -> Pair("w toku: odpowiedzi ${rob.odp.size + rob.wyp.size + (if (rob.urz != null) 1 else 0)}", pomaranczowy)
                o.zrobiony.isNotBlank() -> Pair("✔ zrobiony ${dataPlAud(o.zrobiony)}", zielony)
                else -> Pair("do zrobienia w tym kwartale", Color.rgb(69, 90, 100))
            }
            val b = przycisk("${o.nazwa}\n$opis" + (if (o.osoba.isNotBlank()) "\nodpowiada: ${o.osoba}" else ""), kol2, 17f) {
                if (wyslany) {
                    okno(o.nazwa, "Ten audyt jest zakończony i czeka w telefonie na Program BHP. Pójdzie sam, gdy komputer się połączy.", null,
                        listOf(Triple("OK", szary) { }))
                } else pokazStartAud(o)
            }
            b.gravity = Gravity.START or Gravity.CENTER_VERTICAL
            val p = LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, LinearLayout.LayoutParams.WRAP_CONTENT)
            p.topMargin = dp(8)
            kol.addView(b, p)
        }
        przew.addView(kol)
        trescAud.addView(przew, LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, 0, 1f))
    }

    // kroki audytu: apteczka - wyposażenie, defibrylator - urządzenie, potem pytania oceniane ręcznie
    private fun krokiDlaAud(o: ObszarAud): List<KrokAud> {
        val k = mutableListOf<KrokAud>()
        if (o.rodzaj == "APT") for (w in wyposazenieAud) if (!w.tylkoNiestd || o.niestd) k.add(KrokAud('W', wyp = w))
        if (o.rodzaj == "AED") k.add(KrokAud('E'))
        for (p in pytaniaAud.filter { it.rodzaj == o.rodzaj && it.sposob == "RECZNE" }.sortedBy { it.nr }) k.add(KrokAud('P', pyt = p))
        return k
    }

    private fun dzisIsoAud() = java.text.SimpleDateFormat("yyyy-MM-dd", java.util.Locale.US).format(java.util.Date())

    // ekran startowy audytu: data i osoba z obszaru (do poprawy)
    private fun pokazStartAud(o: ObszarAud) {
        widokAud = "start"
        obszarAud = o
        krokiAud = krokiDlaAud(o)
        val rob = wczytajRobAud(o.id)
        val kolor = kolorRodzajuAud(o.rodzaj)
        trescAud.removeAllViews()
        naglowekAud(o.nazwa, "← Lista") { pokazObszaryAud() }
        val k = LinearLayout(this)
        k.orientation = LinearLayout.VERTICAL
        k.setPadding(dp(4), dp(10), dp(4), dp(10))
        k.addView(tekst(nazwaRodzajuAud(o.rodzaj), 18f, kolor, true))
        if (o.zrobiony.isNotBlank()) {
            val tz = tekst("Uwaga: audyt w tym kwartale już jest (${dataPlAud(o.zrobiony)}). Zapis z telefonu go zastąpi.", 16f, czerwony, true)
            tz.setPadding(0, dp(6), 0, dp(6))
            k.addView(tz)
        }
        val td = tekst("Data audytu (DD.MM.RRRR)", 15f, kolor, true)
        td.setPadding(0, dp(10), 0, 0)
        k.addView(td)
        val eData = EditText(this)
        eData.textSize = 20f
        poleDatyPl(eData)
        eData.setText(dataPlAud(rob?.data ?: dzisIsoAud()))
        k.addView(eData)
        val to = tekst("Osoba odpowiedzialna (kierownik / mistrz)", 15f, kolor, true)
        to.setPadding(0, dp(12), 0, 0)
        k.addView(to)
        val eOs = EditText(this)
        eOs.textSize = 20f
        eOs.inputType = InputType.TYPE_CLASS_TEXT or InputType.TYPE_TEXT_FLAG_CAP_WORDS
        eOs.setText(rob?.osoba ?: o.osoba)
        k.addView(eOs)
        val opisKrokow = when (o.rodzaj) {
            "APT" -> "Wyposażenie: ${krokiAud.count { it.typ == 'W' }} pozycji, potem pytania: ${krokiAud.count { it.typ == 'P' }}" +
                (if (o.niestd) "  (apteczka niestandardowa)" else "")
            "AED" -> "Defibrylator: terminy elektrod i sygnalizacja, potem pytania: ${krokiAud.count { it.typ == 'P' }}"
            else -> "Pytań: ${krokiAud.size}"
        }
        val ti = tekst(opisKrokow + (if (rob != null) "\nZapisane w telefonie: ${rob.odp.size + rob.wyp.size + (if (rob.urz != null) 1 else 0)} odpowiedzi" else ""), 15f, szary)
        ti.setPadding(0, dp(12), 0, 0)
        k.addView(ti)
        val przew = ScrollView(this)
        przew.addView(k)
        trescAud.addView(przew, LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, 0, 1f))
        val bStart = przycisk(if (rob != null) "Kontynuuj →" else "Rozpocznij →", kolor, 20f) {
            val iso = isoZPlAud(eData.text.toString())
            if (iso == null) {
                Toast.makeText(this, "Wpisz datę jako DD.MM.RRRR", Toast.LENGTH_LONG).show()
                return@przycisk
            }
            if (krokiAud.isEmpty()) {
                Toast.makeText(this, "Brak pytań - otwórz Program BHP na komputerze", Toast.LENGTH_LONG).show()
                return@przycisk
            }
            val a = rob ?: AudytRob(o.id, iso, "", linkedMapOf(), linkedMapOf(), null)
            if (rob == null) {
                // chemia: "nie dotyczy" z podpowiedzi spisu (brak żrących / łatwopalnych) - można zmienić
                val pod = podpowiedziAud[o.id]
                if (pod != null) for (kr in krokiAud) {
                    val p = kr.pyt ?: continue
                    if (pod[p.klucz]?.first == true) a.odp[p.id] = OdpAud("nie dotyczy", "")
                }
            }
            a.data = iso
            a.osoba = eOs.text.toString().trim()
            robAud = a
            zapiszRobAud(a)
            biezAud = krokiAud.indexOfFirst { !maOdpAud(a, it) }.let { if (it < 0) 0 else it }
            pokazKrokAud()
        }
        trescAud.addView(bStart, LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, dp(64)))
        if (rob != null) {
            val bUs = przycisk("Usuń zapisane odpowiedzi i zacznij od nowa", szary, 15f) {
                okno("Usunąć odpowiedzi?", "Odpowiedzi tego audytu zapisane w telefonie zostaną usunięte.", null,
                    listOf(Triple("Usuń", czerwony) { usunRobAud(o.id); pokazStartAud(o) }, Triple("Anuluj", szary) { }))
            }
            val p = LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, dp(52))
            p.topMargin = dp(8)
            trescAud.addView(bUs, p)
        }
    }

    private fun maOdpAud(a: AudytRob, k: KrokAud): Boolean = when (k.typ) {
        'W' -> a.wyp.containsKey(k.wyp!!.id)
        'E' -> a.urz != null
        else -> a.odp.containsKey(k.pyt!!.id)
    }

    // oceny pytań liczonych automatycznie (apteczka: kompletność i terminy, AED: bateria i elektrody) - jak w Programie BHP
    private fun ocenaZLiczbyAud(ile: Int, prog: Int) = if (ile == 0) "OK" else if (ile <= prog) "+/-" else "NOK"

    private fun ocenaTerminuAud(iso: String, dataAud: String): String {
        if (iso.length < 10 || dataAud.length < 10) return ""
        return try {
            val f = java.text.SimpleDateFormat("yyyy-MM-dd", java.util.Locale.US)
            val dni = ((f.parse(iso)!!.time - f.parse(dataAud)!!.time) / 86400000L).toInt()
            if (dni < 0) "NOK" else if (dni <= dniOstrzAud) "+/-" else "OK"
        } catch (e: Exception) { "" }
    }

    private fun gorszaAud(a: String, b: String): String {
        for (x in listOf("NOK", "+/-", "OK", "")) if (a == x || b == x) return x
        return ""
    }

    // (pytanie, ocena, opis) dla pytań automatycznych
    private fun autoOcenyAud(a: AudytRob, o: ObszarAud): List<Triple<PytanieAud, String, String>> {
        val wyn = mutableListOf<Triple<PytanieAud, String, String>>()
        val auto = pytaniaAud.filter { it.rodzaj == o.rodzaj && it.sposob != "RECZNE" }.sortedBy { it.nr }
        if (o.rodzaj == "APT") {
            val nBrak = a.wyp.values.count { it.stan == "brakuje" }
            val nPoT = a.wyp.values.count { it.term == "po terminie" }
            val nZT = a.wyp.keys.count { id -> wyposazenieAud.any { it.id == id && it.termin } }
            for (p in auto) when (p.sposob) {
                "KOMPLETNOSC" -> wyn.add(Triple(p, ocenaZLiczbyAud(nBrak, progKAud), if (nBrak == 0) "" else "Brakujące pozycje: $nBrak"))
                "TERMINY" -> wyn.add(if (nZT == 0) Triple(p, "nie dotyczy", "") else Triple(p, ocenaZLiczbyAud(nPoT, progTAud), if (nPoT == 0) "" else "Pozycje po terminie: $nPoT"))
            }
        } else if (o.rodzaj == "AED") {
            val u = a.urz
            for (p in auto) {
                if (u == null) { wyn.add(Triple(p, "", "")); continue }
                when (p.klucz) {
                    "AED_BATERIA" -> wyn.add(if (u.bat) Triple(p, "NOK", "Defibrylator sygnalizuje wymianę baterii - wymienić baterię.") else Triple(p, "OK", ""))
                    "AED_ELEKTRODY" -> {
                        var oc = gorszaAud(ocenaTerminuAud(u.el, a.data), ocenaTerminuAud(u.ped, a.data))
                        val op = mutableListOf<String>()
                        if (ocenaTerminuAud(u.el, a.data) == "NOK") op.add("Elektrody po terminie ważności - wymienić.")
                        if (ocenaTerminuAud(u.el, a.data) == "+/-") op.add("Zbliża się koniec ważności elektrod - zamówić nowe.")
                        if (ocenaTerminuAud(u.ped, a.data) == "NOK") op.add("Elektrody pediatryczne po terminie ważności - wymienić.")
                        if (ocenaTerminuAud(u.ped, a.data) == "+/-") op.add("Zbliża się koniec ważności elektrod pediatrycznych - zamówić nowe.")
                        if (u.elS) { oc = "NOK"; op.add("Sygnalizuje wymianę / brak elektrod - wymienić.") }
                        if (u.uszk) { oc = "NOK"; op.add("Elektrody niepodłączone lub uszkodzone opakowanie.") }
                        wyn.add(Triple(p, oc, op.joinToString(" ")))
                    }
                }
            }
        }
        return wyn
    }

    private fun punktyAud(a: AudytRob, o: ObszarAud): Pair<Int, Int> {
        var pkt = 0
        var mx = 0
        val oceny = krokiAud.mapNotNull { k -> k.pyt?.let { a.odp[it.id]?.ocena } } + autoOcenyAud(a, o).map { it.second }
        for (oc in oceny) when (oc) {
            "OK" -> { pkt += 2; mx += 2 }
            "+/-" -> { pkt += 1; mx += 2 }
            "NOK" -> mx += 2
        }
        return Pair(pkt, mx)
    }

    private fun kolorOcenyAud(oc: String) = when (oc) {
        "OK", "jest" -> zielony
        "+/-" -> pomaranczowy
        "NOK", "brakuje" -> czerwony
        else -> szary
    }

    private fun kartaAud(): LinearLayout {
        val karta = LinearLayout(this)
        karta.orientation = LinearLayout.VERTICAL
        karta.setPadding(dp(16), dp(14), dp(16), dp(16))
        val tlo = GradientDrawable()
        tlo.cornerRadius = dp(16).toFloat()
        tlo.setColor(Color.WHITE)
        tlo.setStroke(dp(1), Color.rgb(220, 225, 232))
        karta.background = tlo
        return karta
    }

    private fun nawigacjaAud() {
        val w3 = wiersz()
        w3.addView(przycisk("← Poprzednie", niebieski, 15f) { przejdzAud(-1) }, lpKom(1f))
        w3.addView(przycisk("Podsumowanie", kolorRodzajuAud(rodzajAud), 15f) { pokazPodsumowanieAud() }, lpKom(1f, 8))
        w3.addView(przycisk("Następne →", niebieski, 15f) { przejdzAud(1) }, lpKom(1f, 8))
        val p3 = LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, LinearLayout.LayoutParams.WRAP_CONTENT)
        p3.topMargin = dp(8)
        trescAud.addView(w3, p3)
    }

    private fun pokazKrokAud(opisOtwarty: Boolean = false) {
        val a = robAud ?: return pokazObszaryAud()
        val o = obszarAud ?: return pokazObszaryAud()
        if (krokiAud.isEmpty()) return pokazObszaryAud()
        biezAud = biezAud.coerceIn(0, krokiAud.size - 1)
        val k = krokiAud[biezAud]
        widokAud = "krok"
        trescAud.removeAllViews()
        naglowekAud(o.nazwa, "← Lista") { pokazObszaryAud() }
        val (pkt, mx) = punktyAud(a, o)
        val ileOdp = krokiAud.count { maOdpAud(a, it) }
        val licz = tekst("Krok ${biezAud + 1} z ${krokiAud.size}   |   gotowe $ileOdp   |   punkty $pkt / $mx", 15f, kolorRodzajuAud(o.rodzaj), true)
        licz.setPadding(0, dp(6), 0, dp(4))
        trescAud.addView(licz)
        when (k.typ) {
            'W' -> pokazWypAud(a, k.wyp!!)
            'E' -> pokazUrzAud(a, o)
            else -> pokazPytanieAud(a, o, k.pyt!!, opisOtwarty)
        }
    }

    // ---- pytanie oceniane ręcznie
    private fun pokazPytanieAud(a: AudytRob, o: ObszarAud, p: PytanieAud, opisOtwarty: Boolean) {
        val odp = a.odp[p.id]
        val karta = kartaAud()
        val tPyt = tekst(p.tresc, 23f, Color.rgb(33, 33, 33), true)
        tPyt.setLineSpacing(0f, 1.15f)
        karta.addView(tPyt)
        // chemia: podpowiedź ze spisu substancji obszaru
        val pod = podpowiedziAud[o.id]?.get(p.klucz)
        if (pod != null && pod.second.isNotBlank()) {
            val th = tekst("Ze spisu: ${pod.second}", 15f, Color.rgb(74, 20, 140))
            th.setPadding(dp(10), dp(8), dp(10), dp(8))
            val tl = GradientDrawable()
            tl.cornerRadius = dp(10).toFloat()
            tl.setColor(Color.rgb(243, 229, 245))
            th.background = tl
            val ph = LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, LinearLayout.LayoutParams.WRAP_CONTENT)
            ph.topMargin = dp(10)
            karta.addView(th, ph)
        }
        val tOdp = tekst(if (odp == null) "Bez odpowiedzi" else "Ocena: ${odp.ocena.uppercase()}" +
            (if (odp.opis.isNotBlank()) "\n${odp.opis}" else ""), 18f, if (odp == null) szary else kolorOcenyAud(odp.ocena), true)
        tOdp.setPadding(0, dp(14), 0, 0)
        karta.addView(tOdp)

        if (opisOtwarty && odp != null && (odp.ocena == "+/-" || odp.ocena == "NOK")) {
            val gotowe = if (odp.ocena == "+/-") p.opisyPM else p.opisyNOK
            val tu = tekst("Opis niezgodności - wybierz i dopisz szczegóły (np. gdzie):", 17f, czerwony, true)
            tu.setPadding(0, dp(16), 0, dp(6))
            karta.addView(tu)
            val ed = EditText(this)
            ed.textSize = 19f
            ed.minLines = 2
            ed.inputType = InputType.TYPE_CLASS_TEXT or InputType.TYPE_TEXT_FLAG_CAP_SENTENCES or InputType.TYPE_TEXT_FLAG_MULTI_LINE
            ed.setText(odp.opis)
            for (g in gotowe) {
                val bg = przycisk(g, Color.rgb(255, 243, 224), 16f) {
                    ed.setText(if (g.trimEnd().endsWith(":")) g.trimEnd() + " " else g)
                    ed.setSelection(ed.text.length)
                    ed.requestFocus()
                    val imm = getSystemService(INPUT_METHOD_SERVICE) as android.view.inputmethod.InputMethodManager
                    imm.showSoftInput(ed, android.view.inputmethod.InputMethodManager.SHOW_IMPLICIT)
                }
                bg.setTextColor(Color.rgb(62, 39, 35))
                bg.gravity = Gravity.START or Gravity.CENTER_VERTICAL
                val pg = LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, LinearLayout.LayoutParams.WRAP_CONTENT)
                pg.topMargin = dp(6)
                karta.addView(bg, pg)
            }
            val pe = LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, LinearLayout.LayoutParams.WRAP_CONTENT)
            pe.topMargin = dp(10)
            karta.addView(ed, pe)
            val bz = przycisk("Zapisz opis i dalej →", niebieski, 19f) {
                val t = ed.text.toString().replace("|", "/").replace("\n", " ").trim()
                when {
                    t.isEmpty() -> Toast.makeText(this, "Wpisz albo wybierz opis niezgodności", Toast.LENGTH_LONG).show()
                    t.endsWith(":") -> Toast.makeText(this, "Dopisz szczegóły po dwukropku (np. gdzie)", Toast.LENGTH_LONG).show()
                    else -> {
                        a.odp[p.id] = OdpAud(odp.ocena, t)
                        zapiszRobAud(a)
                        przejdzAud(1)
                    }
                }
            }
            val pz = LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, dp(60))
            pz.topMargin = dp(10)
            karta.addView(bz, pz)
        } else if (odp != null && (odp.ocena == "+/-" || odp.ocena == "NOK")) {
            val bp = przycisk("Popraw opis niezgodności", pomaranczowy, 16f) { pokazKrokAud(true) }
            val pp = LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, dp(52))
            pp.topMargin = dp(10)
            karta.addView(bp, pp)
        }
        val przew = ScrollView(this)
        przew.addView(karta)
        val pk = LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, 0, 1f)
        pk.topMargin = dp(4)
        trescAud.addView(przew, pk)

        val w1 = wiersz()
        w1.addView(przyciskOdpKon("OK", zielony, odp?.ocena == "OK") { ocenAud(p, "OK") }, lpKom(1f))
        w1.addView(przyciskOdpKon("+/-\nczęściowo", pomaranczowy, odp?.ocena == "+/-") { ocenAud(p, "+/-") }, lpKom(1f, 8))
        val p1 = LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, LinearLayout.LayoutParams.WRAP_CONTENT)
        p1.topMargin = dp(8)
        trescAud.addView(w1, p1)
        val w2 = wiersz()
        w2.addView(przyciskOdpKon("NOK", czerwony, odp?.ocena == "NOK") { ocenAud(p, "NOK") }, lpKom(1f))
        w2.addView(przyciskOdpKon("NIE\nDOTYCZY", szary, odp?.ocena == "nie dotyczy") { ocenAud(p, "nie dotyczy") }, lpKom(1f, 8))
        val p2 = LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, LinearLayout.LayoutParams.WRAP_CONTENT)
        p2.topMargin = dp(8)
        trescAud.addView(w2, p2)
        nawigacjaAud()
        przew.post { if (!opisOtwarty) przew.scrollTo(0, 0) }
    }

    private fun ocenAud(p: PytanieAud, oc: String) {
        val a = robAud ?: return
        ton?.startTone(ToneGenerator.TONE_PROP_BEEP, 100)
        val stary = a.odp[p.id]
        if (oc == "+/-" || oc == "NOK") {
            val gotowe = if (oc == "+/-") p.opisyPM else p.opisyNOK
            val opis = if (stary != null && stary.ocena == oc) stary.opis else if (gotowe.size == 1 && !gotowe[0].trimEnd().endsWith(":")) gotowe[0] else ""
            a.odp[p.id] = OdpAud(oc, opis)
            zapiszRobAud(a)
            pokazKrokAud(true)
        } else {
            a.odp[p.id] = OdpAud(oc, "")
            zapiszRobAud(a)
            przejdzAud(1)
        }
    }

    // ---- apteczka: jedna pozycja wyposażenia na ekranie
    private fun opisWypAud(w: WypAud, o: WypOdp?): String = when {
        o == null -> "Bez odpowiedzi"
        o.stan == "brakuje" -> "BRAKUJE: ${o.ileB} ${w.jm}" + (if (o.term == "po terminie") "\nPo terminie: ${o.ileT} ${w.jm} (ważne do ${dataPlAud(o.data)})"
            else if (o.term == "aktualny") "\npozostałe: termin aktualny" else "")
        o.term == "po terminie" -> "JEST, PO TERMINIE: ${o.ileT} ${w.jm} (ważne do ${dataPlAud(o.data)})"
        w.termin -> "JEST, termin aktualny"
        else -> "JEST"
    }

    private fun pokazWypAud(a: AudytRob, w: WypAud) {
        val o = a.wyp[w.id]
        val karta = kartaAud()
        karta.addView(tekst("Wyposażenie apteczki - sprawdź pozycję:", 15f, szary, true))
        val tN = tekst(w.nazwa, 24f, Color.rgb(33, 33, 33), true)
        tN.setPadding(0, dp(8), 0, 0)
        karta.addView(tN)
        karta.addView(tekst("Norma: ${w.ilosc} ${w.jm}" + (if (w.termin) "   |   ma termin ważności" else ""), 18f, Color.rgb(69, 90, 100), true))
        val tO = tekst(opisWypAud(w, o), 18f, when {
            o == null -> szary
            o.stan == "brakuje" || o.term == "po terminie" -> czerwony
            else -> zielony
        }, true)
        tO.setPadding(0, dp(14), 0, 0)
        karta.addView(tO)
        val przew = ScrollView(this)
        przew.addView(karta)
        val pk = LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, 0, 1f)
        pk.topMargin = dp(4)
        trescAud.addView(przew, pk)

        val zapisz = { odp: WypOdp ->
            a.wyp[w.id] = odp
            zapiszRobAud(a)
            ton?.startTone(ToneGenerator.TONE_PROP_BEEP, 100)
            przejdzAud(1)
        }
        val w1 = wiersz()
        w1.addView(przyciskOdpKon(if (w.termin) "JEST\ntermin OK" else "JEST", zielony, o != null && o.stan == "jest" && o.term != "po terminie") {
            zapisz(WypOdp("jest", 0, if (w.termin) "aktualny" else "", 0, ""))
        }, lpKom(1f))
        w1.addView(przyciskOdpKon("BRAKUJE\n(ile?)", czerwony, o?.stan == "brakuje") { brakujeWypAud(w, zapisz) }, lpKom(1f, 8))
        val p1 = LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, LinearLayout.LayoutParams.WRAP_CONTENT)
        p1.topMargin = dp(8)
        trescAud.addView(w1, p1)
        if (w.termin) {
            val bPo = przyciskOdpKon("JEST, ale PO TERMINIE (ile, do kiedy?)", pomaranczowy, o != null && o.stan == "jest" && o.term == "po terminie") {
                poTerminieWypAud(w, w.ilosc) { ileT, data -> zapisz(WypOdp("jest", 0, "po terminie", ileT, data)) }
            }
            val p2 = LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, dp(64))
            p2.topMargin = dp(8)
            trescAud.addView(bPo, p2)
        }
        nawigacjaAud()
    }

    private fun poleLiczbyAud(wart: Int): EditText {
        val e = EditText(this)
        e.textSize = 22f
        e.inputType = InputType.TYPE_CLASS_NUMBER
        e.setText(wart.toString())
        e.setSelectAllOnFocus(true)
        return e
    }

    private fun brakujeWypAud(w: WypAud, zapisz: (WypOdp) -> Unit) {
        val e = poleLiczbyAud(w.ilosc)
        okno("Ile brakuje?", "${w.nazwa}\nnorma: ${w.ilosc} ${w.jm}", e, listOf(
            Triple("Zapisz", czerwony) {
                val ile = e.text.toString().trim().toIntOrNull() ?: 0
                if (ile < 1 || ile > w.ilosc) {
                    Toast.makeText(this, "Wpisz od 1 do ${w.ilosc}", Toast.LENGTH_LONG).show()
                    brakujeWypAud(w, zapisz)
                } else if (!w.termin || ile >= w.ilosc) {
                    zapisz(WypOdp("brakuje", ile, "", 0, ""))
                } else {
                    val zost = w.ilosc - ile
                    okno("Pozostałe $zost ${w.jm} - termin ważności?", w.nazwa, null, listOf(
                        Triple("Aktualny", zielony) { zapisz(WypOdp("brakuje", ile, "aktualny", 0, "")) },
                        Triple("Po terminie (ile, do kiedy?)", pomaranczowy) {
                            poTerminieWypAud(w, zost) { ileT, data -> zapisz(WypOdp("brakuje", ile, "po terminie", ileT, data)) }
                        }))
                }
            }, Triple("Anuluj", szary) { }))
    }

    private fun poTerminieWypAud(w: WypAud, maks: Int, gotowe: (Int, String) -> Unit) {
        val kol = LinearLayout(this)
        kol.orientation = LinearLayout.VERTICAL
        kol.addView(tekst("Ile po terminie (najwyżej $maks):", 15f, szary, true))
        val eIle = poleLiczbyAud(maks)
        kol.addView(eIle)
        val tD = tekst("Ważne do (DD.MM.RRRR):", 15f, szary, true)
        tD.setPadding(0, dp(10), 0, 0)
        kol.addView(tD)
        val eD = EditText(this)
        eD.textSize = 22f
        poleDatyPl(eD)
        eD.hint = "np. 31.10.2026"
        kol.addView(eD)
        okno("Po terminie", w.nazwa, kol, listOf(
            Triple("Zapisz", pomaranczowy) {
                val ile = eIle.text.toString().trim().toIntOrNull() ?: 0
                val iso = isoZPlAud(eD.text.toString())
                when {
                    ile < 1 || ile > maks -> { Toast.makeText(this, "Ilość od 1 do $maks", Toast.LENGTH_LONG).show(); poTerminieWypAud(w, maks, gotowe) }
                    iso == null -> { Toast.makeText(this, "Wpisz datę ważności DD.MM.RRRR", Toast.LENGTH_LONG).show(); poTerminieWypAud(w, maks, gotowe) }
                    else -> gotowe(ile, iso)
                }
            }, Triple("Anuluj", szary) { }))
    }

    // ---- defibrylator: terminy elektrod i sygnalizacja (bateria i elektrody oceniają się same)
    private fun pokazUrzAud(a: AudytRob, o: ObszarAud) {
        val u = a.urz
        val karta = kartaAud()
        karta.addView(tekst("Defibrylator AED", 23f, Color.rgb(33, 33, 33), true))
        val eModel = EditText(this)
        eModel.textSize = 17f
        eModel.hint = "model"
        eModel.setText(u?.model ?: o.model)
        val eSn = EditText(this)
        eSn.textSize = 17f
        eSn.hint = "nr seryjny"
        eSn.setText(u?.sn ?: o.sn)
        val wm = wiersz()
        wm.addView(eModel, lp(1f))
        wm.addView(eSn, lp(1f, 8))
        karta.addView(wm)
        val t1 = tekst("Elektrody ważne do (DD.MM.RRRR):", 17f, Color.rgb(69, 90, 100), true)
        val bAparat = przycisk("Odczytaj z aparatu: model, nr seryjny, ważność elektrod", Color.rgb(0, 121, 107), 16f) { zrobZdjecieAed() }
        karta.addView(bAparat, LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, LinearLayout.LayoutParams.WRAP_CONTENT).also { it.topMargin = dp(8) })
        karta.addView(tekst("Zdjęcie tabliczki AED (z tyłu / pod klapką) albo opakowania elektrod - kod kreskowy i napisy. Można kilka zdjęć po kolei.", 13f, Color.rgb(96, 125, 139)))
        t1.setPadding(0, dp(12), 0, 0)
        karta.addView(t1)
        val eEl = EditText(this)
        eEl.textSize = 22f
        poleDatyPl(eEl)
        eEl.setText(dataPlAud(u?.el ?: o.elDo))
        karta.addView(eEl)
        val t2 = tekst("Elektrody pediatryczne ważne do (jeśli są):", 17f, Color.rgb(69, 90, 100), true)
        t2.setPadding(0, dp(8), 0, 0)
        karta.addView(t2)
        val ePed = EditText(this)
        ePed.textSize = 22f
        poleDatyPl(ePed)
        ePed.setText(dataPlAud(u?.ped ?: o.pedDo))
        karta.addView(ePed)
        celAed = { od ->
            val co = mutableListOf<String>()
            if (od.model.isNotEmpty()) { eModel.setText(od.model); co.add("model: ${od.model}") }
            if (od.sn.isNotEmpty()) { eSn.setText(od.sn); co.add("nr seryjny: ${od.sn}") }
            if (od.data.isNotEmpty()) {
                val pole = if (od.pediatryczne) ePed else eEl
                pole.setText(dataPlAud(od.data))
                co.add((if (od.pediatryczne) "elektrody pediatryczne" else "elektrody") + " ważne do ${dataPlAud(od.data)}")
            }
            AlertDialog.Builder(this)
                .setTitle(if (co.isEmpty()) "Nic nie odczytano" else "Odczytano z aparatu")
                .setMessage(if (co.isEmpty()) "Nie znalazłem modelu, numeru ani daty. Zrób zdjęcie bliżej, ostro i bez odblasku albo wpisz ręcznie."
                            else co.joinToString("\n") + "\n\nSprawdź i popraw, jeśli coś się nie zgadza." + (if (od.skad.isNotEmpty()) "\n(${od.skad})" else ""))
                .setPositiveButton("OK", null)
                .setNeutralButton("Następne zdjęcie") { _, _ -> zrobZdjecieAed() }
                .show()
        }
        // trzy pytania TAK / NIE - przycisk zmienia stan
        val stany = booleanArrayOf(u?.bat ?: false, u?.elS ?: false, u?.uszk ?: false)
        val pyt = listOf("Sygnalizuje wymianę BATERII?", "Sygnalizuje wymianę / brak ELEKTROD?", "Elektrody niepodłączone albo uszkodzone opakowanie?")
        for (i in 0..2) {
            val tp = tekst(pyt[i], 18f, Color.rgb(33, 33, 33), true)
            tp.setPadding(0, dp(14), 0, dp(4))
            karta.addView(tp)
            val b = Button(this)
            fun odswiez() {
                b.text = if (stany[i]) "TAK" else "NIE"
                val tl = GradientDrawable()
                tl.cornerRadius = dp(10).toFloat()
                tl.setColor(if (stany[i]) czerwony else zielony)
                b.background = tl
            }
            b.setTextColor(Color.WHITE)
            b.textSize = 20f
            b.isAllCaps = false
            b.setOnClickListener { stany[i] = !stany[i]; odswiez() }
            odswiez()
            karta.addView(b, LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, dp(58)))
        }
        val bz = przycisk("Zapisz i dalej →", niebieski, 19f) {
            val el = isoZPlAud(eEl.text.toString())
            val pedTxt = ePed.text.toString().trim()
            val ped = if (pedTxt.isEmpty()) "" else isoZPlAud(pedTxt)
            when {
                el == null -> Toast.makeText(this, "Wpisz datę ważności elektrod DD.MM.RRRR", Toast.LENGTH_LONG).show()
                ped == null -> Toast.makeText(this, "Błędna data elektrod pediatrycznych - popraw albo zostaw puste", Toast.LENGTH_LONG).show()
                else -> {
                    val cz = { s: String -> s.replace("|", "/").trim() }
                    a.urz = UrzOdp(el, ped, stany[0], stany[1], stany[2], cz(eModel.text.toString()), cz(eSn.text.toString()))
                    zapiszRobAud(a)
                    przejdzAud(1)
                }
            }
        }
        val pz = LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, dp(60))
        pz.topMargin = dp(16)
        karta.addView(bz, pz)
        val przew = ScrollView(this)
        przew.addView(karta)
        val pk = LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, 0, 1f)
        pk.topMargin = dp(4)
        trescAud.addView(przew, pk)
        nawigacjaAud()
    }

    private fun przejdzAud(o: Int) {
        val n = biezAud + o
        if (n >= krokiAud.size) {
            pokazPodsumowanieAud()
            return
        }
        biezAud = n.coerceAtLeast(0)
        pokazKrokAud()
    }

    // kroki bez odpowiedzi albo bez opisu niezgodności
    private fun brakiAud(a: AudytRob): List<Int> {
        val wyn = mutableListOf<Int>()
        for ((i, k) in krokiAud.withIndex()) {
            if (!maOdpAud(a, k)) { wyn.add(i); continue }
            if (k.typ == 'P') {
                val o = a.odp[k.pyt!!.id]!!
                if ((o.ocena == "+/-" || o.ocena == "NOK") && (o.opis.isBlank() || o.opis.trimEnd().endsWith(":"))) wyn.add(i)
            }
        }
        return wyn
    }

    private fun pokazPodsumowanieAud() {
        val a = robAud ?: return pokazObszaryAud()
        val o = obszarAud ?: return pokazObszaryAud()
        widokAud = "podsumowanie"
        trescAud.removeAllViews()
        naglowekAud(o.nazwa, "← Wróć") { pokazKrokAud() }
        val (pkt, mx) = punktyAud(a, o)
        val braki = brakiAud(a)
        val k = LinearLayout(this)
        k.orientation = LinearLayout.VERTICAL
        k.setPadding(dp(4), dp(8), dp(4), dp(8))
        k.addView(tekst("Podsumowanie - ${nazwaRodzajuAud(o.rodzaj)}", 22f, kolorRodzajuAud(o.rodzaj), true))
        k.addView(tekst("Data: ${dataPlAud(a.data)}   |   osoba: ${a.osoba.ifBlank { "-" }}", 16f, szary))
        val proc = if (mx > 0) pkt * 100 / mx else 0
        val tw = tekst("Wynik: $pkt / $mx" + (if (mx > 0) " ($proc%)" else ""), 24f,
            if (mx > 0 && proc >= 90) zielony else if (mx > 0 && proc >= 70) pomaranczowy else czerwony, true)
        tw.setPadding(0, dp(10), 0, dp(6))
        k.addView(tw)
        // oceny automatyczne
        for ((p, oc, op) in autoOcenyAud(a, o)) {
            val t = tekst("${p.tresc}\n→ ${if (oc.isBlank()) "uzupełnij dane" else oc.uppercase()}" + (if (op.isNotBlank()) "  ($op)" else "") +
                "   (liczone samo)", 15f, if (oc.isBlank()) szary else kolorOcenyAud(oc))
            t.setPadding(0, dp(6), 0, dp(2))
            k.addView(t)
        }
        // niezgodności: wyposażenie + pytania
        val lista = mutableListOf<Pair<Int, String>>()
        for ((i, kr) in krokiAud.withIndex()) {
            when (kr.typ) {
                'W' -> {
                    val w = kr.wyp!!
                    val od = a.wyp[w.id] ?: continue
                    if (od.stan == "brakuje" || od.term == "po terminie") lista.add(Pair(i, "${w.nazwa}: ${opisWypAud(w, od).replace("\n", ", ")}"))
                }
                'P' -> {
                    val od = a.odp[kr.pyt!!.id] ?: continue
                    if (od.ocena == "+/-" || od.ocena == "NOK") lista.add(Pair(i, "${od.ocena}: ${od.opis.ifBlank { "(brak opisu!)" }}"))
                }
            }
        }
        val tn = tekst(if (lista.isEmpty()) "Niezgodności: brak" else "Niezgodności: ${lista.size}  (termin usunięcia: $dniUsunAud dni)", 18f,
            if (lista.isEmpty()) zielony else czerwony, true)
        tn.setPadding(0, dp(10), 0, 0)
        k.addView(tn)
        for ((i, t) in lista) {
            val b = przycisk(t, Color.rgb(255, 243, 224), 16f) {
                biezAud = i
                pokazKrokAud(krokiAud[i].typ == 'P')
            }
            b.setTextColor(Color.rgb(62, 39, 35))
            b.gravity = Gravity.START or Gravity.CENTER_VERTICAL
            val pb = LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, LinearLayout.LayoutParams.WRAP_CONTENT)
            pb.topMargin = dp(6)
            k.addView(b, pb)
        }
        if (braki.isNotEmpty()) {
            val tb = tekst("Do uzupełnienia: kroki ${braki.joinToString(", ") { (it + 1).toString() }}", 17f, pomaranczowy, true)
            tb.setPadding(0, dp(12), 0, 0)
            k.addView(tb)
        }
        val przew = ScrollView(this)
        przew.addView(k)
        trescAud.addView(przew, LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, 0, 1f))

        val bezOdp = krokiAud.filter { !maOdpAud(a, it) }
        if (braki.isNotEmpty()) {
            trescAud.addView(przycisk("Przejdź do pierwszego brakującego", niebieski, 17f) {
                biezAud = braki[0]
                pokazKrokAud(krokiAud[braki[0]].typ == 'P' && maOdpAud(a, krokiAud[braki[0]]))
            }, LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, dp(56)))
            val doOk = bezOdp.filter { it.typ != 'E' }
            if (doOk.isNotEmpty()) {
                val bOk = przycisk("Pozostałe bez odpowiedzi (${doOk.size}) = OK / jest", zielony, 17f) {
                    okno("Ocenić ${doOk.size} jako OK?", "Pytania bez odpowiedzi dostaną OK, a wyposażenie: jest, termin aktualny.", null,
                        listOf(Triple("Tak", zielony) {
                            for (kr in doOk) {
                                if (kr.typ == 'W') a.wyp[kr.wyp!!.id] = WypOdp("jest", 0, if (kr.wyp.termin) "aktualny" else "", 0, "")
                                else a.odp[kr.pyt!!.id] = OdpAud("OK", "")
                            }
                            zapiszRobAud(a)
                            pokazPodsumowanieAud()
                        }, Triple("Anuluj", szary) { }))
                }
                val po = LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, dp(56))
                po.topMargin = dp(8)
                trescAud.addView(bOk, po)
            }
        } else {
            trescAud.addView(przycisk("✔ Zakończ i wyślij do Programu BHP", zielony, 19f) { zakonczAud() },
                LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, dp(64)))
        }
    }

    private val czysteAud = { s: String -> s.replace("|", "/").replace("\n", " ").replace("\r", " ") }

    // zakończony audyt -> gotowe.txt (czeka na Program BHP), roboczy usunięty
    @Synchronized
    private fun zakonczAud() {
        val a = robAud ?: return
        if (brakiAud(a).isNotEmpty()) return pokazPodsumowanieAud()
        val sekw = System.currentTimeMillis().toString()
        val sb = StringBuilder()
        sb.append("A|$sekw|${a.lokId}|${a.data}|${czysteAud(a.osoba)}\n")
        for (kr in krokiAud) {
            when (kr.typ) {
                'P' -> a.odp[kr.pyt!!.id]?.let { sb.append("O|$sekw|${kr.pyt.id}|${it.ocena}|${czysteAud(it.opis)}\n") }
                'W' -> a.wyp[kr.wyp!!.id]?.let { sb.append("W|$sekw|${kr.wyp.id}|${it.stan}|${it.ileB}|${it.term}|${it.ileT}|${it.data}\n") }
                'E' -> a.urz?.let { sb.append("E|$sekw|${it.el}|${it.ped}|${if (it.bat) 1 else 0}|${if (it.elS) 1 else 0}|${if (it.uszk) 1 else 0}|${czysteAud(it.model)}|${czysteAud(it.sn)}\n") }
            }
        }
        try {
            File(folderAud, "gotowe.txt").appendText(sb.toString(), Charsets.UTF_8)
            usunRobAud(a.lokId)
        } catch (e: Exception) {
            Toast.makeText(this, "Nie udało się zapisać: ${e.message}", Toast.LENGTH_LONG).show()
            return
        }
        robAud = null
        Toast.makeText(this, if (tloWidziane() || komputerWidziany()) "Audyt zakończony - idzie do Programu BHP"
            else "Audyt zakończony - poczeka w telefonie na Program BHP", Toast.LENGTH_LONG).show()
        pokazObszaryAud()
    }

    // ---- audyt w toku: robocze_<lokId>.txt  "H|lokId|data|osoba", "O|idPyt|ocena|opis", "W|idWyp|stan|ileB|termin|ileT|data",
    //      "E|el|ped|bat|elS|uszk|model|sn"
    private fun wczytajRobAud(lokId: Int): AudytRob? {
        val f = File(folderAud, "robocze_$lokId.txt")
        if (!f.exists()) return null
        return try {
            var a: AudytRob? = null
            for (l in f.readLines(Charsets.UTF_8)) {
                val p = l.split("|")
                when (p[0]) {
                    "H" -> a = AudytRob(lokId, p.getOrElse(2) { "" }, p.getOrElse(3) { "" }, linkedMapOf(), linkedMapOf(), null)
                    "O" -> a?.odp?.put(p.getOrElse(1) { "0" }.toIntOrNull() ?: 0, OdpAud(p.getOrElse(2) { "" }, p.getOrElse(3) { "" }))
                    "W" -> a?.wyp?.put(p.getOrElse(1) { "0" }.toIntOrNull() ?: 0, WypOdp(p.getOrElse(2) { "" }, p.getOrElse(3) { "0" }.toIntOrNull() ?: 0,
                        p.getOrElse(4) { "" }, p.getOrElse(5) { "0" }.toIntOrNull() ?: 0, p.getOrElse(6) { "" }))
                    "E" -> a?.urz = UrzOdp(p.getOrElse(1) { "" }, p.getOrElse(2) { "" }, p.getOrElse(3) { "0" } == "1", p.getOrElse(4) { "0" } == "1",
                        p.getOrElse(5) { "0" } == "1", p.getOrElse(6) { "" }, p.getOrElse(7) { "" })
                }
            }
            a
        } catch (e: Exception) { null }
    }

    private fun zapiszRobAud(a: AudytRob) {
        try {
            val sb = StringBuilder("H|${a.lokId}|${a.data}|${czysteAud(a.osoba)}\n")
            for ((id, o) in a.odp) sb.append("O|$id|${o.ocena}|${czysteAud(o.opis)}\n")
            for ((id, w) in a.wyp) sb.append("W|$id|${w.stan}|${w.ileB}|${w.term}|${w.ileT}|${w.data}\n")
            a.urz?.let { sb.append("E|${it.el}|${it.ped}|${if (it.bat) 1 else 0}|${if (it.elS) 1 else 0}|${if (it.uszk) 1 else 0}|${czysteAud(it.model)}|${czysteAud(it.sn)}\n") }
            File(folderAud, "robocze_${a.lokId}.txt").writeText(sb.toString(), Charsets.UTF_8)
        } catch (e: Exception) {
        }
    }

    private fun usunRobAud(lokId: Int) {
        try { File(folderAud, "robocze_$lokId.txt").delete() } catch (e: Exception) {}
    }

    // ---- zakończone audyty czekające na Program BHP
    private class GotowyAud(val sekw: String, val lokId: Int, val linie: MutableList<String>)

    private fun gotoweAud(): List<GotowyAud> {
        val f = File(folderAud, "gotowe.txt")
        if (!f.exists()) return emptyList()
        val wyn = linkedMapOf<String, GotowyAud>()
        try {
            for (l in f.readLines(Charsets.UTF_8)) {
                val p = l.split("|")
                if (p.size < 3) continue
                if (p[0] == "A") wyn[p[1]] = GotowyAud(p[1], p[2].toIntOrNull() ?: 0, mutableListOf(l))
                else wyn[p[1]]?.linie?.add(l)
            }
        } catch (e: Exception) {
        }
        return wyn.values.toList()
    }

    private fun ileGotowychAud(): Int = try { gotoweAud().size } catch (e: Exception) { 0 }

    private fun dataPlAud(iso: String): String =
        if (iso.length >= 10 && iso[4] == '-') "${iso.substring(8, 10)}.${iso.substring(5, 7)}.${iso.substring(0, 4)}" else iso

    // ---- AED: zdjęcie -> kod kreskowy (GS1: 17 = data ważności, 21 = nr seryjny) + rozpoznany tekst
    private fun zrobZdjecieAed() {
        if (ContextCompat.checkSelfPermission(this, Manifest.permission.CAMERA) != PackageManager.PERMISSION_GRANTED) {
            prosbaKameraAed.launch(Manifest.permission.CAMERA)
            return
        }
        try {
            val f = File(cacheDir, "aparat_aed.jpg")
            if (f.exists()) f.delete()
            plikAed = f
            aparatAed.launch(FileProvider.getUriForFile(this, "$packageName.pliki", f))
        } catch (e: Exception) {
            Toast.makeText(this, "Nie udało się otworzyć aparatu: ${e.message}", Toast.LENGTH_LONG).show()
        }
    }

    private fun odczytajZdjecieAed(f: File) {
        Toast.makeText(this, "Czytam zdjęcie...", Toast.LENGTH_SHORT).show()
        watekKamery.execute {
            val bmp = try { wczytajObraz({ f.inputStream() }, 2400) } catch (e: Exception) { null }
            if (bmp == null) {
                runOnUiThread { celAed?.invoke(OdczytAed("", "", "", false, "")) }
                return@execute
            }
            val obraz = InputImage.fromBitmap(bmp, 0)
            val kody = mutableListOf<String>()
            BarcodeScanning.getClient().process(obraz)
                .addOnSuccessListener { lista -> for (b in lista) b.rawValue?.let { if (it.isNotBlank()) kody.add(it) } }
                .addOnCompleteListener {
                    rozpoznawanie.process(obraz)
                        .addOnSuccessListener { w -> celAed?.invoke(analizujAed(kody, w.text)) }
                        .addOnFailureListener { celAed?.invoke(analizujAed(kody, "")) }
                }
        }
    }

    private fun ostatniDzienAed(r: Int, m: Int): Int {
        val c = java.util.Calendar.getInstance()
        c.set(r, m - 1, 1)
        return c.getActualMaximum(java.util.Calendar.DAY_OF_MONTH)
    }

    private fun isoAed(r: Int, m: Int, d: Int): String? {
        if (r !in 2000..2100 || m !in 1..12) return null
        val dz = if (d == 0) ostatniDzienAed(r, m) else d
        if (dz !in 1..ostatniDzienAed(r, m)) return null
        return "%04d-%02d-%02d".format(r, m, dz)
    }

    // GS1 (DataMatrix / GS1-128 na opakowaniu elektrod): 01 GTIN(14), 11/17 data RRMMDD, 10 partia, 21 nr seryjny
    private fun gs1Aed(surowy: String): Map<String, String> {
        val w = mutableMapOf<String, String>()
        var t = surowy.removePrefix("]d2").removePrefix("]C1").removePrefix("]Q3").removePrefix("\u001d")
        if (t.contains("(")) {
            Regex("\\((\\d{2,4})\\)([^(]+)").findAll(t).forEach { w[it.groupValues[1]] = it.groupValues[2].trim() }
            return w
        }
        val stale = mapOf("01" to 14, "02" to 14, "11" to 6, "13" to 6, "15" to 6, "17" to 6, "20" to 2)
        var bezp = 0
        while (t.length >= 2 && bezp++ < 12) {
            val ai = t.substring(0, 2)
            val dl = stale[ai]
            if (dl != null) {
                if (t.length < 2 + dl) break
                w[ai] = t.substring(2, 2 + dl)
                t = t.substring(2 + dl)
            } else if (ai == "10" || ai == "21") {
                val k = t.indexOf('\u001d', 2)
                w[ai] = if (k < 0) t.substring(2) else t.substring(2, k)
                t = if (k < 0) "" else t.substring(k + 1)
            } else break
            t = t.trimStart('\u001d')
        }
        return w
    }

    private fun analizujAed(kody: List<String>, tekstOcr: String): OdczytAed {
        val ocr = tekstOcr.uppercase()
        val skad = mutableListOf<String>()
        var data = ""
        var sn = ""
        // 1. kody kreskowe
        for (k in kody) {
            val jestGs1 = k.startsWith("]") || k.contains('\u001d') || k.startsWith("(") ||
                (k.length >= 18 && (k.startsWith("01") || k.startsWith("02")) && k.substring(0, 16).all { it.isDigit() })
            val g = if (jestGs1) gs1Aed(k) else emptyMap()
            val d17 = g["17"]
            if (g["17"] == null && !g["21"].isNullOrBlank() && sn.isEmpty()) { sn = g["21"]!!.trim(); skad.add("nr seryjny z kodu UDI (21)") }
            if (d17 != null && d17.length == 6 && data.isEmpty()) {
                isoAed(2000 + d17.substring(0, 2).toInt(), d17.substring(2, 4).toInt(), d17.substring(4, 6).toInt())?.let { data = it; skad.add("data z kodu GS1") }
            }
            if (g.isEmpty() && sn.isEmpty() && !k.startsWith("http", true) && k.length in 5..30 && k.all { it.isLetterOrDigit() || it == '-' }) {
                sn = k.trim(); skad.add("nr seryjny z kodu kreskowego")
            }
        }
        // GS1 przepisany w tekście: (17)280229
        if (data.isEmpty()) Regex("\\(17\\)\\s*(\\d{2})(\\d{2})(\\d{2})").find(ocr)?.let {
            isoAed(2000 + it.groupValues[1].toInt(), it.groupValues[2].toInt(), it.groupValues[3].toInt())?.let { d -> data = d; skad.add("data z napisu (17)") }
        }
        // 2. nr seryjny z napisu: SN / S/N / SERIAL NO / NR SERYJNY
        if (sn.isEmpty()) Regex("(?:\\bS\\s?/?\\s?N\\b|SERIAL\\s*(?:NO|NUMBER|#)?|NR\\.?\\s*SERYJNY|NUMER\\s*SERYJNY)\\s*[:#.]?\\s*([A-Z0-9][A-Z0-9\\-]{4,24})").find(ocr)?.let {
            sn = it.groupValues[1]; skad.add("nr seryjny z napisu")
        }
        // 3. data z napisu: przy EXP / USE BY / WAŻNE DO, inaczej najpóźniejsza data (produkcji jest wcześniej)
        if (data.isEmpty()) {
            val daty = mutableListOf<Pair<String, Boolean>>()       // iso, przy słowie "ważne"
            for (linia in ocr.split("\n")) {
                val przyExp = Regex("EXP|USE\\s*BY|BEST\\s*BEFORE|WA[ZŻ]N|U[ZŻ]Y[CĆ]\\s*DO|TERMIN|INSTALL\\s*BEFORE").containsMatchIn(linia)
                Regex("(20\\d{2})[-./ ](\\d{1,2})[-./ ](\\d{1,2})\\b").findAll(linia).forEach { m ->
                    isoAed(m.groupValues[1].toInt(), m.groupValues[2].toInt(), m.groupValues[3].toInt())?.let { daty.add(it to przyExp) } }
                Regex("\\b(\\d{1,2})[-./](\\d{1,2})[-./](20\\d{2})\\b").findAll(linia).forEach { m ->
                    isoAed(m.groupValues[3].toInt(), m.groupValues[2].toInt(), m.groupValues[1].toInt())?.let { daty.add(it to przyExp) } }
                Regex("(20\\d{2})[-./](\\d{1,2})(?![-./\\d])").findAll(linia).forEach { m ->
                    isoAed(m.groupValues[1].toInt(), m.groupValues[2].toInt(), 0)?.let { daty.add(it to przyExp) } }
                Regex("(?<![\\d./-])(\\d{1,2})[-./](20\\d{2})\\b").findAll(linia).forEach { m ->
                    isoAed(m.groupValues[2].toInt(), m.groupValues[1].toInt(), 0)?.let { daty.add(it to przyExp) } }
            }
            val wybor = daty.filter { it.second }.maxByOrNull { it.first } ?: daty.maxByOrNull { it.first }
            if (wybor != null) { data = wybor.first; skad.add(if (wybor.second) "data przy EXP / ważne do" else "najpóźniejsza data z napisu") }
        }
        // 4. model - znane defibrylatory
        val modele = listOf(
            "ZOLL\\s*AED\\s*3|AED\\s*3\\b" to "ZOLL AED 3", "AED\\s*PLUS" to "ZOLL AED Plus",
            "\\bFRX\\b|FR\\s*X\\b" to "Philips HeartStart FRx", "\\bHS1\\b" to "Philips HeartStart HS1",
            "ON\\s*SITE" to "Philips HeartStart OnSite", "\\bFR3\\b" to "Philips HeartStart FR3",
            "POWERHEART.*G5|\\bG5\\b.*AED" to "Cardiac Science Powerheart G5", "POWERHEART.*G3|\\bG3\\b.*AED" to "Cardiac Science Powerheart G3",
            "LIFELINE\\s*VIEW" to "Defibtech Lifeline VIEW", "LIFELINE\\s*AUTO" to "Defibtech Lifeline AUTO", "LIFELINE" to "Defibtech Lifeline",
            "FRED\\s*PA-?\\s*1" to "Schiller FRED PA-1", "EASYPORT" to "Schiller FRED easyport",
            "BENEHEART\\s*C1A?" to "Mindray BeneHeart C1", "BENEHEART\\s*C2" to "Mindray BeneHeart C2", "BENEHEART\\s*D1" to "Mindray BeneHeart D1",
            "LIFEPAK\\s*CR\\s*2|LIFEPAK\\s*CR2" to "LIFEPAK CR2", "LIFEPAK\\s*CR\\s*PLUS" to "LIFEPAK CR Plus",
            "LIFEPAK\\s*1000" to "LIFEPAK 1000", "LIFEPAK\\s*500" to "LIFEPAK 500",
            "PAD\\s*350\\s*P" to "HeartSine samaritan PAD 350P", "PAD\\s*360\\s*P" to "HeartSine samaritan PAD 360P",
            "PAD\\s*450\\s*P" to "HeartSine samaritan PAD 450P", "PAD\\s*500\\s*P" to "HeartSine samaritan PAD 500P",
            "HEARTSAVE" to "Primedic HeartSave", "DEFIGARD" to "Schiller Defigard", "CORPULS" to "corpuls AED", "I-?PAD\\s*(SP|NF)\\s*\\d*" to "CU Medical i-PAD")
        var model = ""
        for ((wz, nazwa) in modele) if (Regex(wz).containsMatchIn(ocr)) { model = nazwa; break }
        if (model.isNotEmpty()) skad.add("model z napisu")
        // opakowanie elektrod: wtedy nr seryjny z kodu to nie numer defibrylatora
        val elektrody = Regex("ELECTRODE|ELEKTROD|PADS|PAD-PAK|PEDI-PAK|CPR-D|STAT-PADZ").containsMatchIn(ocr)
        if (elektrody && data.isNotEmpty() && skad.any { it.startsWith("data z kodu") }) sn = ""
        val ped = Regex("PEDIATR|PAEDIATR|INFANT|CHILD|DZIEC|DZIEĆ|PEDI-PAK").containsMatchIn(ocr)
        return OdczytAed(model, sn, data, ped && data.isNotEmpty(), skad.joinToString(", "))
    }

    // pole daty DD.MM.RRRR na klawiaturze z cyframi:
    //  - same cyfry: kropki wstawiają się same (29022028 -> 29.02.2028)
    //  - kropka z klawiatury też działa (także przecinek / minus / ukośnik = kropka); "1." -> "01."
    //  - własny KeyListener: zwykły numeryczny (polska klawiatura) odrzucał kropkę - także tę wstawianą przez program
    private fun poleDatyPl(e: EditText) {
        e.inputType = InputType.TYPE_CLASS_NUMBER
        e.keyListener = object : android.text.method.NumberKeyListener() {
            override fun getAcceptedChars(): CharArray = "0123456789.,-/".toCharArray()
            override fun getInputType(): Int = InputType.TYPE_CLASS_NUMBER
        }
        e.filters = arrayOf(android.text.InputFilter.LengthFilter(10))
        if (e.hint.isNullOrEmpty()) e.hint = "DD.MM.RRRR"
        e.addTextChangedListener(object : TextWatcher {
            private var zmieniam = false
            override fun beforeTextChanged(t: CharSequence?, a: Int, b: Int, c: Int) {}
            override fun onTextChanged(t: CharSequence?, a: Int, b: Int, c: Int) {}
            override fun afterTextChanged(t: Editable?) {
                if (zmieniam || t == null) return
                val teraz = t.toString()
                val kursor = e.selectionEnd.coerceIn(0, teraz.length)
                val naKoncu = kursor >= teraz.length
                val cyfrPrzed = teraz.substring(0, kursor).count { it.isDigit() }
                val nowy = formatujDatePl(teraz)
                if (nowy == teraz) return
                zmieniam = true
                t.replace(0, t.length, nowy)
                zmieniam = false
                var poz = nowy.length
                if (!naKoncu) {
                    poz = 0
                    var n = 0
                    while (poz < nowy.length && n < cyfrPrzed) {
                        if (nowy[poz].isDigit()) n++
                        poz++
                    }
                }
                try { e.setSelection(poz.coerceIn(0, nowy.length)) } catch (_: Exception) { }
            }
        })
    }

    // dzień (2) . miesiąc (2) . rok (4); separator wpisany ręcznie dopełnia pole zerem ("1." -> "01.")
    private fun formatujDatePl(s: String): String {
        val pola = arrayOf(StringBuilder(), StringBuilder(), StringBuilder())
        val max = intArrayOf(2, 2, 4)
        var f = 0
        for (ch in s) {
            if (ch.isDigit()) {
                if (f < 2 && pola[f].length >= max[f]) f++
                if (pola[f].length < max[f]) pola[f].append(ch)
            } else if (ch == '.' || ch == ',' || ch == '-' || ch == '/') {
                if (f < 2 && pola[f].isNotEmpty() && pola[f].toString() != "0") {
                    if (pola[f].length == 1) pola[f].insert(0, '0')
                    f++
                }
            }
        }
        val sb = StringBuilder(pola[0])
        if (f >= 1) sb.append('.').append(pola[1])
        if (f >= 2) sb.append('.').append(pola[2])
        return sb.toString()
    }

    private fun isoZPlAud(s: String): String? {
        val tylkoCyfry = Regex("^\\s*(\\d{2})(\\d{2})(\\d{4})\\s*$").find(s)      // 29022028
        val m = tylkoCyfry ?: Regex("^\\s*(\\d{1,2})[.\\-/](\\d{1,2})[.\\-/](\\d{4})\\s*$").find(s) ?: return null
        val d = m.groupValues[1].toInt()
        val mm = m.groupValues[2].toInt()
        val r = m.groupValues[3].toInt()
        if (d !in 1..31 || mm !in 1..12 || r < 2000 || r > 2100) return null
        return "%04d-%02d-%02d".format(r, mm, d)
    }

    // ---- lista z komputera
    private fun przetworzListeAud(tekst: String) {
        val linie = tekst.replace("\r", "").split("\n")
        if (linie.isEmpty() || !linie[0].startsWith("AUD|")) return
        val rodz = mutableListOf<RodzajAud>()
        val obsz = mutableListOf<ObszarAud>()
        val pyt = mutableListOf<PytanieAud>()
        val wyp = mutableListOf<WypAud>()
        val pod = mutableMapOf<Int, MutableMap<String, Pair<Boolean, String>>>()
        val lista = { s: String -> s.split("^").map { polskie(it).trim() }.filter { it.isNotEmpty() } }
        for (l in linie.drop(1)) {
            val p = l.split("|")
            val n = { i: Int -> p.getOrElse(i) { "0" }.toIntOrNull() ?: 0 }
            val t = { i: Int -> polskie(p.getOrElse(i) { "" }) }
            when (p[0]) {
                "U" -> { dniUsunAud = n(1).let { if (it > 0) it else 7 }; progKAud = n(2); progTAud = n(3); dniOstrzAud = n(4).let { if (it > 0) it else 90 } }
                "R" -> rodz.add(RodzajAud(t(1), t(2)))
                "L" -> obsz.add(ObszarAud(n(1), t(2), t(3), t(4), p.getOrElse(5) { "" }, n(6) == 1, t(7), t(8), p.getOrElse(9) { "" }, p.getOrElse(10) { "" }))
                "P" -> pyt.add(PytanieAud(n(1), t(2), n(3), t(4), lista(p.getOrElse(5) { "" }), lista(p.getOrElse(6) { "" }),
                    t(7).ifBlank { "RECZNE" }, t(8)))
                "W" -> wyp.add(WypAud(n(1), t(2), n(3).let { if (it > 0) it else 1 }, t(4), n(5) == 1, n(6) == 1))
                "H" -> pod.getOrPut(n(1)) { mutableMapOf() }[t(2)] = Pair(n(3) == 1, t(4))
            }
        }
        rodzajeAud = rodz
        obszaryAud = obsz
        pytaniaAud = pyt
        wyposazenieAud = wyp
        podpowiedziAud = pod
        wersjaAud = linie[0].substring(4).trim()
    }

    // serwer: POST /audyty  (wysyła Program BHP w tle, gdy lista w telefonie jest inna)
    override fun audyty(tekst: String) {
        try { File(folderAud, "lista.txt").writeText(tekst, Charsets.UTF_8) } catch (e: Exception) {}
        przetworzListeAud(tekst)
        runOnUiThread {
            // odświeżaj tylko listy - nie przerywaj audytu w toku
            if (tryb == "AUDYT" && widokAud == "obszary") pokazObszaryAud()
            else if (tryb == "AUDYT" && widokAud == "rodzaje") pokazRodzajeAud()
        }
    }

    // serwer: GET /audyty_odp  -> "AUO|ile" + linie A / O / W / E (polskie litery jako ~a)
    override fun audytyOdp(): String {
        val g = gotoweAud()
        val sb = StringBuilder("AUO|${g.size}")
        for (a in g) for (l in a.linie) {
            val p = l.split("|")
            sb.append("\n").append(when (p[0]) {
                "A" -> "A|${p[1]}|${p.getOrElse(2) { "" }}|${p.getOrElse(3) { "" }}|${doKomputera(p.getOrElse(4) { "" })}"
                "O" -> "O|${p[1]}|${p.getOrElse(2) { "" }}|${p.getOrElse(3) { "" }}|${doKomputera(p.getOrElse(4) { "" })}"
                "E" -> p.take(7).joinToString("|") + "|${doKomputera(p.getOrElse(7) { "" })}|${doKomputera(p.getOrElse(8) { "" })}"
                else -> l
            })
        }
        return sb.toString()
    }

    // serwer: POST /audyty_odebrane  "sekw,sekw" - zapisane w bazie, usuń z telefonu
    @Synchronized
    override fun audytyOdebrane(tekst: String) {
        val zap = tekst.split(",").map { it.trim() }.filter { it.isNotEmpty() }.toSet()
        if (zap.isEmpty()) return
        val zostaja = gotoweAud().filter { !zap.contains(it.sekw) }
        try {
            File(folderAud, "gotowe.txt").writeText(zostaja.joinToString("") { a -> a.linie.joinToString("") { "$it\n" } }, Charsets.UTF_8)
        } catch (e: Exception) {
        }
        runOnUiThread { if (tryb == "AUDYT" && widokAud == "obszary") pokazObszaryAud() }
    }

    private fun polskie(s: String): String {
        val z = "acelnosxzACELNOSXZ"
        val na = "ąćęłńóśźżĄĆĘŁŃÓŚŹŻ"
        val b = StringBuilder()
        var i = 0
        while (i < s.length) {
            val c = s[i]
            if (c == '~' && i + 1 < s.length) {
                val k = z.indexOf(s[i + 1])
                if (k >= 0) {
                    b.append(na[k])
                    i += 2
                    continue
                }
            }
            b.append(c)
            i++
        }
        return b.toString()
    }

    private fun wczytajListe(tekst: String, aktualizacja: Boolean = false) {
        val nowa = mutableListOf<Pozycja>()
        try {
            for (l in tekst.split("\n").drop(1)) {
                if (l.isBlank()) continue
                val p = l.trimEnd('\r').split("|")
                if (p.size < 5) continue
                val warianty = p[3].split(",").map { polskie(it.trim()) }
                val wpisy = HashMap<String, Wpis>()
                for (w in p[4].split(";")) {
                    val r = w.indexOf('=')
                    val kropka = w.lastIndexOf('.')
                    if (r <= 0 || kropka < r) continue
                    wpisy[w.substring(0, r)] = Wpis(polskie(w.substring(r + 1, kropka)), w.substring(kropka + 1).toIntOrNull() ?: 0)
                }
                nowa.add(Pozycja(polskie(p[0]), p[1].toIntOrNull() ?: 1, polskie(p[2]), warianty, wpisy))
            }
        } catch (e: Exception) {
            tWynik.text = "Nie udało się odczytać listy: ${e.message}"
            tWynik.setTextColor(czerwony)
            return
        }
        if (aktualizacja) {
            // zeskanowane sztuki przechodzą do tej samej pozycji nowej listy (wpis wg kodu - rozmiar mógł się zmienić)
            val zostaja = mutableSetOf<Int>()
            for (st in lista) for (sz in st.skany) {
                val np = nowa.firstOrNull { it.nazwa == st.nazwa } ?: continue
                val w = klucze(sz.kod).firstNotNullOfOrNull { np.wpisy[it] } ?: sz.wpis
                val n = Sztuka(w, sz.nr, sz.kod)
                n.ok = sz.ok
                np.skany.add(n)
                zostaja.add(sz.nr)
            }
            for (np in nowa) np.uwaga = przelicUwage(np)
            val c = cofanie.filter { it in zostaja }
            cofanie.clear()
            cofanie.addAll(c)
        } else {
            cofanie.clear()
        }
        lista.clear()
        lista.addAll(nowa)
        listaTekst = tekst
        maListe = true
        ton?.startTone(ToneGenerator.TONE_PROP_BEEP2, 250)
        tKod.text = (if (aktualizacja) "Lista zaktualizowana: " else "Lista: ") + "${lista.size} poz."
        tKod.setTextColor(niebieski)
        if (aktualizacja) {
            tWynik.text = "Komputer zmienił listę - zeskanowane sztuki zostały"
            tWynik.setTextColor(niebieski)
        } else {
            tWynik.text = "Idź do magazynu i skanuj kartony"
            tWynik.setTextColor(szary)
        }
        pokazListe()
    }

    private fun klucze(kod: String): List<String> {
        val cyfry = kod.isNotEmpty() && kod.all { it.isDigit() }
        if (cyfry && kod.length == 8 && (kod.startsWith("21") || kod.startsWith("22"))) {
            val id = kod.substring(2, 7).toInt()
            return listOf((if (kod.startsWith("21")) "r" else "w") + id)
        }
        val k = if (cyfry && kod.length == 12) "0$kod" else kod
        val l = mutableListOf("e$k")
        if (k.length == 13 && k.startsWith("0")) l.add("e" + k.substring(1))
        return l
    }

    private fun sprawdzNaLiscie(kod: String, nrSkanu: Int) {
        if (lista.isEmpty()) return
        val kl = klucze(kod)
        var nr = -1
        var wpis: Wpis? = null
        for ((i, p) in lista.withIndex()) {
            for (k in kl) {
                val w = p.wpisy[k]
                if (w != null) {
                    nr = i
                    wpis = w
                    break
                }
            }
            if (wpis != null) break
        }
        if (wpis == null || nr < 0) {
            if (komputerWidziany()) {
                tWynik.text = "Nie z listy (inny rozmiar?) - czekam na komputer"
                tWynik.setTextColor(pomaranczowy)
            }
            return
        }
        val p = lista[nr]
        p.skany.add(Sztuka(wpis, nrSkanu, kod))
        cofanie.addLast(nrSkanu)
        p.uwaga = przelicUwage(p)
        pokazListe()
    }

    private fun pokazListe() {
        listaWidok.removeAllViews()
        if (lista.isEmpty()) {
            listaWidok.addView(tekst("Lista do wydania: w Programie BHP (Wydanie) wybierz pracownika i kliknij \"Lista na telefon\".", 14f, szary))
            return
        }
        var gotowe = 0
        for (p in lista) {
            val komplet = p.skany.size >= p.ilosc
            if (komplet) gotowe++
            val znak = if (komplet) "✔" else "☐"
            val roz = when {
                p.rozmiar == "-" -> ""
                p.rozmiar.isNotBlank() -> "rozm. ${p.rozmiar}"
                else -> "rozm. ?"
            }
            val sb = StringBuilder("$znak ${p.nazwa}  $roz   ${p.skany.size}/${p.ilosc}")
            if (p.skany.isNotEmpty()) {
                sb.append("\n      ")
                sb.append(p.skany.joinToString(", ") { s ->
                    (if (p.warianty.size > 1 && s.wpis.wariant < p.warianty.size) p.warianty[s.wpis.wariant] + " " else "") +
                            s.wpis.rozmiar + (if (s.ok) "" else " ?")
                })
            }
            val t = tekst(sb.toString(), 16f,
                when {
                    p.uwaga -> pomaranczowy
                    komplet -> zielony
                    else -> Color.rgb(38, 50, 56)
                }, komplet)
            t.setPadding(dp(4), dp(5), dp(4), dp(5))
            t.setOnClickListener { cofnijWybrana(p) }
            listaWidok.addView(t)
        }
        val s = tekst("Gotowe: $gotowe z ${lista.size}", 14f, if (gotowe == lista.size) zielony else szary, true)
        s.setPadding(dp(4), dp(6), dp(4), 0)
        listaWidok.addView(s)
        val h = tekst("Dotknij pozycji, żeby cofnąć wybraną sztukę.  \"?\" = komputer jeszcze nie potwierdził.", 12f, szary)
        h.setPadding(dp(4), dp(2), dp(4), 0)
        listaWidok.addView(h)
    }

    // ------------------------------------------------------------------
    //  KATALOG (z komputera):  KAT1|wersja  /  war|rozm|asortyment|wariant|rozmiar|stan|kod1,kod2
    // ------------------------------------------------------------------
    override fun katalog(tekst: String) {
        val nowy = mutableListOf<Kat>()
        var wersja = "0"
        try {
            val linie = tekst.split("\n")
            if (linie.isEmpty() || !linie[0].startsWith("KAT1")) return
            wersja = linie[0].substringAfter("|", "0").trim()
            for (l in linie.drop(1)) {
                val p = l.trimEnd('\r').split("|")
                if (p.size < 7) continue
                val kody = p[6].split(",").map { it.trim() }.filter { it.isNotEmpty() }.toMutableList()
                nowy.add(Kat(p[0].toIntOrNull() ?: continue, p[1].toIntOrNull() ?: 0, polskie(p[2]), polskie(p[3]),
                    polskie(p[4]), p[5].toIntOrNull() ?: 0, kody))
            }
        } catch (e: Exception) {
            return
        }
        runOnUiThread {
            katalog = nowy
            katWersja = wersja
            val w = wybrana
            if (w != null) {
                val nowa = katalog.firstOrNull { it.w == w.w && it.r == w.r }
                if (nowa != null) {
                    wybrana = nowa
                    pokazWybrana()
                }
            }
            pokazStan()
        }
    }

    private fun znajdzWKatalogu(kod: String): Kat? {
        val cyfry = kod.isNotEmpty() && kod.all { it.isDigit() }
        if (cyfry && kod.length == 8 && (kod.startsWith("21") || kod.startsWith("22"))) {
            val id = kod.substring(2, 7).toIntOrNull() ?: return null
            return if (kod.startsWith("21")) katalog.firstOrNull { it.r == id } else katalog.firstOrNull { it.w == id && it.r == 0 }
        }
        val k13 = if (cyfry && kod.length == 12) "0$kod" else kod
        val k12 = if (k13.length == 13 && k13.startsWith("0")) k13.substring(1) else k13
        return katalog.firstOrNull { p -> p.kody.any { it == k13 || it == k12 || it == kod } }
    }

    private fun opisKat(k: Kat): String = if (k.rozm == "-" || k.rozm.isBlank()) k.wariant else "${k.wariant}\nrozm. ${k.rozm}"

    // ------------------------------------------------------------------
    //  EKRAN MAGAZYNU: Dostawa / Inwentura / Kody
    // ------------------------------------------------------------------
    private fun zbudujMagazyn() {
        ekranMag = LinearLayout(this)
        ekranMag.orientation = LinearLayout.VERTICAL
        ekranMag.setPadding(dp(12), dp(12), dp(12), dp(12))
        ekranMag.setBackgroundColor(Color.rgb(245, 248, 252))

        val w1 = wiersz()
        bWsteczMag = przycisk("\u2190 Odzież", szary) { if (powrotDoWydania) wrocDoWydania() else pokazOdziez() }
        w1.addView(bWsteczMag)
        tTytulMag = tekst("  Dostawa", 22f, Color.rgb(93, 64, 55), true)
        w1.addView(tTytulMag, lp(1f))
        w1.addView(przycisk("Zakończ", czerwony) { zakoncz() })
        ekranMag.addView(w1)

        tKomputerMag = tekst("", 14f, szary, true)
        tKomputerMag.setPadding(0, dp(6), 0, dp(6))
        ekranMag.addView(tKomputerMag)

        podgladMag = PreviewView(this)
        podgladMag.scaleType = PreviewView.ScaleType.FILL_CENTER
        ekranMag.addView(podgladMag, LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, 0, 0.8f))

        tPozycja = tekst("Naciśnij SKANUJ i skieruj aparat na kod kartonu", 20f, szary, true)
        tPozycja.gravity = Gravity.CENTER
        tPozycja.setPadding(0, dp(8), 0, 0)
        ekranMag.addView(tPozycja)
        tStanProg = tekst("", 15f, szary)
        tStanProg.gravity = Gravity.CENTER
        ekranMag.addView(tStanProg)

        bSkanujMag = przycisk("SKANUJ", niebieski, 22f) { ustawSkanuj(!uzbrojony) }
        val lpSk = LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, dp(60))
        lpSk.topMargin = dp(6)
        ekranMag.addView(bSkanujMag, lpSk)

        wIlosc = wiersz()
        wIlosc.setPadding(0, dp(6), 0, dp(6))
        wIlosc.addView(przycisk("\u2212", Color.rgb(96, 125, 139), 24f) { zmienIlosc(-1) }, lp(0.6f))
        eIlosc = EditText(this)
        eIlosc.inputType = InputType.TYPE_CLASS_NUMBER
        eIlosc.textSize = 24f
        eIlosc.gravity = Gravity.CENTER
        eIlosc.hint = "ilość"
        wIlosc.addView(eIlosc, lp(1f, 6))
        wIlosc.addView(przycisk("+", Color.rgb(96, 125, 139), 24f) { zmienIlosc(1) }, lp(0.6f, 6))
        bAkcja = przycisk("Dodaj do dostawy", Color.rgb(46, 125, 50), 17f) { akcjaMagazynu() }
        wIlosc.addView(bAkcja, lp(1.6f, 8))
        ekranMag.addView(wIlosc)

        val w3 = wiersz()
        w3.addView(przycisk("Wybierz z listy (bez kodu)", Color.rgb(106, 27, 154)) { wybierzZListy(null) }, lp(1f))
        val bLat = przycisk("Latarka", Color.rgb(96, 125, 139)) { przelaczLatarke() }
        w3.addView(bLat, lp(0.5f, 6))
        ekranMag.addView(w3)

        tWynikMag = tekst("", 15f, szary, true)
        tWynikMag.gravity = Gravity.CENTER
        tWynikMag.setPadding(0, dp(6), 0, dp(4))
        ekranMag.addView(tWynikMag)

        val przew = ScrollView(this)
        historiaMag = LinearLayout(this)
        historiaMag.orientation = LinearLayout.VERTICAL
        przew.addView(historiaMag)
        ekranMag.addView(przew, LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, 0, 0.7f))
    }

    private lateinit var bWsteczMag: Button

    private fun pokazMagazyn(t: String) {
        bWsteczMag.text = if (powrotDoWydania && t == "INWENTURA") "\u2190 Wydanie" else "\u2190 Odzież"
        if (t != "INWENTURA") powrotDoWydania = false
        zatrzymajKamere()
        ustawSkanuj(false)
        tryb = t
        podgladAkt = podgladMag
        wybrana = null
        when (t) {
            "DOSTAWA" -> {
                tTytulMag.text = "  Dostawa"
                tTytulMag.setTextColor(Color.rgb(93, 64, 55))
                bAkcja.text = "Dodaj do dostawy"
            }
            "INWENTURA" -> {
                tTytulMag.text = "  Inwentura"
                tTytulMag.setTextColor(Color.rgb(2, 119, 189))
                bAkcja.text = "Zapisz stan"
            }
            else -> {
                tTytulMag.text = "  Kody producenta"
                tTytulMag.setTextColor(Color.rgb(239, 108, 0))
            }
        }
        wIlosc.visibility = if (t == "KODY") View.GONE else View.VISIBLE
        historiaMag.removeAllViews()
        tWynikMag.text = when (t) {
            "DOSTAWA" -> "Skanuj kartony z dostawy - pozycje dopiszą się w komputerze (Magazyn -> Dostawa)"
            "INWENTURA" -> "Skanuj karton, policz i wpisz ilość - stan zapisze się w komputerze"
            else -> "Skanuj kody z opakowań - nieznany kod przypiszesz z listy"
        }
        tWynikMag.setTextColor(szary)
        pokazWybrana()
        setContentView(ekranMag)
        wlaczKamere()
        pokazStan()
    }

    private fun pokazWybrana() {
        val k = wybrana
        if (k == null) {
            tPozycja.text = "Naciśnij SKANUJ i skieruj aparat na kod kartonu"
            tPozycja.setTextColor(szary)
            tStanProg.text = ""
            eIlosc.setText("")
            bAkcja.isEnabled = false
            return
        }
        tPozycja.text = opisKat(k)
        tPozycja.setTextColor(Color.rgb(38, 50, 56))
        tStanProg.text = "w programie: ${k.stan} szt." + if (k.kody.isNotEmpty()) "   (kod producenta: ${k.kody.size})" else ""
        bAkcja.isEnabled = true
    }

    private fun zmienIlosc(o: Int) {
        val n = (eIlosc.text.toString().toIntOrNull() ?: 0) + o
        eIlosc.setText((if (n < 0) 0 else n).toString())
    }

    private fun kodMagazynu(kod: String) {
        if (katalog.isEmpty()) {
            tWynikMag.text = "Nie ma jeszcze katalogu - w komputerze otwórz Magazyn odzieży"
            tWynikMag.setTextColor(czerwony)
            ton?.startTone(ToneGenerator.TONE_SUP_ERROR, 300)
            return
        }
        ton?.startTone(ToneGenerator.TONE_PROP_BEEP, 120)
        podgladMag.performHapticFeedback(HapticFeedbackConstants.LONG_PRESS)
        val k = znajdzWKatalogu(kod)
        if (k == null) {
            tWynikMag.text = "Nieznany kod $kod - wybierz, co to jest"
            tWynikMag.setTextColor(pomaranczowy)
            wybierzZListy(kod)
            return
        }
        ustawWybrana(k, "Kod $kod")
    }

    private fun ustawWybrana(k: Kat, skad: String) {
        wybrana = k
        pokazWybrana()
        when (tryb) {
            "DOSTAWA" -> eIlosc.setText("1")
            "INWENTURA" -> eIlosc.setText("")
        }
        if (tryb == "KODY") {
            tWynikMag.text = "$skad = ${opisKat(k).replace("\n", ", ")}"
            tWynikMag.setTextColor(zielony)
        } else {
            tWynikMag.text = if (tryb == "INWENTURA") "Policz i wpisz ilość, potem \"Zapisz stan\"" else "Popraw ilość, potem \"Dodaj do dostawy\""
            tWynikMag.setTextColor(szary)
            eIlosc.requestFocus()
            eIlosc.selectAll()
        }
    }

    private fun akcjaMagazynu() {
        val k = wybrana ?: return
        val il = eIlosc.text.toString().toIntOrNull()
        if (il == null || (tryb == "DOSTAWA" && il <= 0) || il < 0) {
            tWynikMag.text = "Wpisz ilość"
            tWynikMag.setTextColor(czerwony)
            return
        }
        val polecenie = if (tryb == "DOSTAWA") "@DOST" else "@INW"
        wyslijPolecenie("$polecenie|${k.w}|${k.r}|$il")
        val opis = opisKat(k).replace("\n", ", ")
        dodajHistorieMag(if (tryb == "DOSTAWA") "+$il  $opis" else "stan $il  $opis  (było ${k.stan})")
        if (tryb == "INWENTURA") k.stan = il
        tWynikMag.text = if (komputerWidziany()) "Wysłano - czekam na komputer ..." else "Komputer nie odbiera - wyśle się, gdy otworzysz Magazyn odzieży"
        tWynikMag.setTextColor(if (komputerWidziany()) szary else czerwony)
        wybrana = null
        pokazWybrana()
        if (tryb == "INWENTURA" && powrotDoWydania) handler.postDelayed({ if (powrotDoWydania && tryb == "INWENTURA") wrocDoWydania() }, 1500)
    }

    private fun wyslijPolecenie(tekst: String) {
        synchronized(skany) {
            skany.add(Skan(nastepnyNr, tekst))
            nastepnyNr++
            while (skany.size > 500) skany.removeAt(0)
        }
    }

    private fun dodajHistorieMag(s: String) {
        val t = tekst(s, 15f, Color.rgb(38, 50, 56))
        t.setPadding(dp(4), dp(4), dp(4), dp(4))
        historiaMag.addView(t, 0)
        while (historiaMag.childCount > 30) historiaMag.removeViewAt(historiaMag.childCount - 1)
    }

    /** wybór pozycji z katalogu: asortyment -> wariant -> rozmiar;  kod != null = przypisanie kodu */
    private fun wybierzZListy(kod: String?) {
        if (katalog.isEmpty()) {
            tWynikMag.text = "Nie ma jeszcze katalogu - w komputerze otwórz Magazyn odzieży"
            tWynikMag.setTextColor(czerwony)
            return
        }
        val uklad = LinearLayout(this)
        uklad.orientation = LinearLayout.VERTICAL
        uklad.setPadding(dp(16), dp(8), dp(16), dp(8))
        val spA = Spinner(this)
        val spW = Spinner(this)
        val spR = Spinner(this)
        uklad.addView(tekst("Asortyment", 13f, szary))
        uklad.addView(spA)
        uklad.addView(tekst("Wariant", 13f, szary))
        uklad.addView(spW)
        uklad.addView(tekst("Rozmiar", 13f, szary))
        uklad.addView(spR)

        val asorty = katalog.map { it.asort }.distinct()
        var warianty: List<String> = emptyList()
        var pozycje: List<Kat> = emptyList()
        spA.adapter = ArrayAdapter(this, android.R.layout.simple_spinner_dropdown_item, asorty)
        fun ustawRozmiary() {
            val wn = warianty.getOrNull(spW.selectedItemPosition)
            pozycje = katalog.filter { it.asort == asorty.getOrNull(spA.selectedItemPosition) && it.wariant == wn }
            spR.adapter = ArrayAdapter(this, android.R.layout.simple_spinner_dropdown_item,
                pozycje.map { (if (it.rozm == "-") "bez rozmiaru" else it.rozm) + "   (stan ${it.stan})" })
        }
        fun ustawWarianty() {
            val a = asorty.getOrNull(spA.selectedItemPosition)
            warianty = katalog.filter { it.asort == a }.map { it.wariant }.distinct()
            spW.adapter = ArrayAdapter(this, android.R.layout.simple_spinner_dropdown_item, warianty)
            ustawRozmiary()
        }
        spA.onItemSelectedListener = object : AdapterView.OnItemSelectedListener {
            override fun onItemSelected(parent: AdapterView<*>?, view: View?, position: Int, id: Long) = ustawWarianty()
            override fun onNothingSelected(parent: AdapterView<*>?) {}
        }
        spW.onItemSelectedListener = object : AdapterView.OnItemSelectedListener {
            override fun onItemSelected(parent: AdapterView<*>?, view: View?, position: Int, id: Long) = ustawRozmiary()
            override fun onNothingSelected(parent: AdapterView<*>?) {}
        }
        ustawWarianty()

        oknoOtwarte = true
        AlertDialog.Builder(this)
            .setTitle(if (kod != null) "Przypisz kod $kod do:" else "Wybierz pozycję")
            .setView(uklad)
            .setPositiveButton(if (kod != null) "Przypisz" else "Wybierz") { _, _ ->
                val k = pozycje.getOrNull(spR.selectedItemPosition)
                if (k != null) {
                    if (kod != null) {
                        wyslijPolecenie("@KOD|$kod|${k.w}|${k.r}")
                        k.kody.add(if (kod.length == 12 && kod.all { it.isDigit() }) "0$kod" else kod)
                        dodajHistorieMag("kod $kod -> ${opisKat(k).replace("\n", ", ")}")
                        ustawWybrana(k, "Kod $kod")
                    } else {
                        ustawWybrana(k, "Wybrano")
                    }
                }
            }
            .setNegativeButton("Anuluj", null)
            .setOnDismissListener {
                oknoOtwarte = false
                kodWKadrze = null
            }
            .show()
    }

    // ------------------------------------------------------------------
    //  ZAKOŃCZ - całkowicie (nie w tle)
    // ------------------------------------------------------------------
    private fun zakoncz() {
        zatrzymajKamere()
        serwer.stop()
        handler.removeCallbacksAndMessages(null)
        finishAndRemoveTask()
        Handler(Looper.getMainLooper()).postDelayed({ exitProcess(0) }, 300)
    }

    override fun onDestroy() {
        super.onDestroy()
        serwer.stop()
        watekKamery.shutdown()
        skaner?.close()
        ton?.release()
    }
}
