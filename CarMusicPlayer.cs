// CarMusicPlayer - GTA V (ScriptHookVDotNet3) + NAudio
//
// Modes
//   Mobile music (phone) : OFF at every game start. When ON, songs play anywhere (on foot, in any car,
//                          engine on or off). No car / engine connection, no cabin or distance effect.
//   Music in this car    : OFF for every new car. Each car model remembers its own
//                          ON/OFF and song in cardb.txt. Plays with engine running, FIRST PERSON view.
//   Outside car audio    : OFF at every game start. When ON, third person view and walking around outside
//                          also play, as if the sound comes from the car (engine must be running).
//
// O = play / pause.  Shift+O = open / close menu.
// Menu:  Up/Down = move, Enter = toggle/play, Left/Right = change value, Backspace = close.
using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Drawing;
using System.Globalization;
using System.IO;
using System.Reflection;
using System.Windows.Forms;
using GTA;
using GTA.Math;
using GTA.Native;
using GTA.UI;
using NAudio.Wave;
using NAudio.Wave.SampleProviders;

namespace CarMusicPlayer
{
    // Stereo effect stage: smooth gain, pan and low-pass (all targets are set from the game thread).
    class Fx : ISampleProvider
    {
        readonly ISampleProvider src;
        readonly int rate;
        public volatile float TargetGain;
        public volatile float TargetPan;
        public volatile float TargetCutoff = 20000f;
        public volatile float Master = 1f;
        public volatile bool Ended;
        float g, p, lpL, lpR, cut = 20000f;

        public Fx(ISampleProvider source) { src = source; rate = source.WaveFormat.SampleRate; }
        public WaveFormat WaveFormat { get { return src.WaveFormat; } }

        public int Read(float[] buffer, int offset, int count)
        {
            int n = src.Read(buffer, offset, count);
            if (n == 0) { Ended = true; return 0; }
            float tg = TargetGain * Master, tp = TargetPan, tc = TargetCutoff;
            cut += (tc - cut) * 0.2f;
            float a = 1f - (float)Math.Exp(-2.0 * Math.PI * cut / rate);
            for (int i = 0; i + 1 < n; i += 2)
            {
                g += (tg - g) * 0.0008f;
                p += (tp - p) * 0.0008f;
                float l = buffer[offset + i], r = buffer[offset + i + 1];
                lpL += a * (l - lpL);
                lpR += a * (r - lpR);
                float gl = p > 0f ? 1f - p : 1f;
                float gr = p < 0f ? 1f + p : 1f;
                buffer[offset + i] = lpL * g * gl;
                buffer[offset + i + 1] = lpR * g * gr;
            }
            return n;
        }
    }

    class Track : IDisposable
    {
        readonly MediaFoundationReader reader;
        readonly WaveOutEvent output;
        public readonly Fx Fx;
        public bool Paused = true;

        public Track(string path)
        {
            reader = new MediaFoundationReader(path);
            ISampleProvider sp = reader.ToSampleProvider();
            if (sp.WaveFormat.Channels == 1) sp = new MonoToStereoSampleProvider(sp);
            if (sp.WaveFormat.SampleRate != 44100) sp = new WdlResamplingSampleProvider(sp, 44100);
            Fx = new Fx(sp);
            output = new WaveOutEvent();
            output.DesiredLatency = 150;
            output.Init(new SampleToWaveProvider16(Fx));
        }
        public void Resume() { if (Paused) { output.Play(); Paused = false; } }
        public void Pause() { if (!Paused) { output.Pause(); Paused = true; } }
        public void Dispose()
        {
            try { output.Stop(); } catch { }
            try { output.Dispose(); } catch { }
            try { reader.Dispose(); } catch { }
        }
    }

    // one record of the per-car database
    class CarData
    {
        public bool On;
        public string Song = "";
    }

    public class CarMusicPlayerScript : Script
    {
        static readonly string[] Ext = { ".mp3", ".wav", ".wma", ".m4a", ".aac", ".flac", ".mp4" };
        const float OutsideRange = 40f;   // metres at which the car music fades to nothing

        string baseDir, songsDir, iniPath, carsPath, logPath;
        bool inited;
        readonly List<string> songs = new List<string>();
        Track track;
        int current = -1, cursor, failCount;
        string status = "";

        // settings (saved in MusicPlayer.ini)
        bool powerOn = true;
        bool mobileMusic = false;   // always OFF at game start
        bool outsideCar = false;    // always OFF at game start
        float volume = 0.8f;
        string lastSongFromIni = "";
        bool dirty;
        bool userPaused;            // set with the O key
        bool playing;               // true while music is audible
        int lastSavedTick;

        // per-car database (cardb.txt: modelHash <tab> 1/0 <tab> song)
        readonly Dictionary<string, CarData> cars = new Dictionary<string, CarData>();
        Vehicle musicCar;
        string activeKey;           // car whose song is currently loaded

        // menu
        bool menuOpen;
        int sel;
        const int Rows = 6;

        public CarMusicPlayerScript()
        {
            AppDomain.CurrentDomain.AssemblyResolve += ResolveAsm;
            Tick += OnTick;
            KeyDown += OnKeyDown;
            Aborted += delegate { StopTrack(); SaveIni(); SaveCars(); };
            Interval = 0;
        }

        // ---------- setup ----------
        Assembly ResolveAsm(object sender, ResolveEventArgs args)
        {
            try
            {
                string n = new AssemblyName(args.Name).Name + ".dll";
                string root = GameDir();
                foreach (string d in new[] { Path.Combine(root, "scripts"), Path.Combine(Path.Combine(root, "scripts"), "MusicPlayer") })
                {
                    string f = Path.Combine(d, n);
                    if (File.Exists(f)) return Assembly.LoadFrom(f);
                }
            }
            catch { }
            return null;
        }

        static string GameDir()
        {
            try { return Path.GetDirectoryName(Process.GetCurrentProcess().MainModule.FileName); }
            catch { return AppDomain.CurrentDomain.BaseDirectory; }
        }

        void Log(string s)
        {
            try { File.AppendAllText(logPath, DateTime.Now.ToString("HH:mm:ss") + " " + s + Environment.NewLine); } catch { }
        }

        void Init()
        {
            if (inited) return;
            inited = true;
            baseDir = Path.Combine(Path.Combine(GameDir(), "scripts"), "MusicPlayer");
            songsDir = Path.Combine(baseDir, "Songs");
            iniPath = Path.Combine(baseDir, "MusicPlayer.ini");
            carsPath = Path.Combine(baseDir, "cardb.txt");
            logPath = Path.Combine(baseDir, "MusicPlayer.log");
            try { Directory.CreateDirectory(songsDir); } catch { }
            LoadIni();
            LoadCars();
            ScanSongs();
            if (songs.Count == 0)
                Notification.Show("~y~Music player:~s~ no songs found. Put files in: " + songsDir);
            else
                Notification.Show("~g~Music player ready~s~ (" + songs.Count + " songs). O = play/pause, Shift+O = menu");
        }

        void ScanSongs()
        {
            songs.Clear();
            try
            {
                foreach (string f in Directory.GetFiles(songsDir, "*.*", SearchOption.AllDirectories))
                    if (Array.IndexOf(Ext, Path.GetExtension(f).ToLowerInvariant()) >= 0) songs.Add(f);
                songs.Sort(StringComparer.OrdinalIgnoreCase);
            }
            catch (Exception ex) { Log("scan: " + ex.Message); }
            cursor = IndexOfSong(lastSongFromIni);
            if (cursor < 0) cursor = 0;
        }

        int IndexOfSong(string name)
        {
            if (string.IsNullOrEmpty(name)) return -1;
            for (int i = 0; i < songs.Count; i++)
                if (string.Equals(Path.GetFileName(songs[i]), name, StringComparison.OrdinalIgnoreCase)) return i;
            return -1;
        }

        // ---------- ini / cars ----------
        void LoadIni()
        {
            try
            {
                if (!File.Exists(iniPath)) { dirty = true; return; }
                foreach (string raw in File.ReadAllLines(iniPath))
                {
                    string line = raw.Trim();
                    if (line.Length == 0 || line[0] == ';') continue;
                    int eq = line.IndexOf('=');
                    if (eq < 0) continue;
                    string k = line.Substring(0, eq).Trim(), v = line.Substring(eq + 1).Trim();
                    float f;
                    switch (k)
                    {
                        case "Volume":
                            if (float.TryParse(v, NumberStyles.Float, CultureInfo.InvariantCulture, out f)) volume = Clamp(f, 0f, 1f);
                            break;
                        case "Power": powerOn = v != "0"; break;
                        case "LastSong": lastSongFromIni = v; break;
                    }
                }
            }
            catch (Exception ex) { Log("ini load: " + ex.Message); }
        }

        void SaveIni()
        {
            try
            {
                File.WriteAllLines(iniPath, new[]
                {
                    "; Car Music Player settings (changed from the menu, press Shift+O)",
                    "Volume=" + volume.ToString("0.00", CultureInfo.InvariantCulture),
                    "Power=" + (powerOn ? "1" : "0"),
                    "LastSong=" + (current >= 0 && current < songs.Count ? Path.GetFileName(songs[current]) : lastSongFromIni)
                });
                dirty = false;
                lastSavedTick = Environment.TickCount;
            }
            catch (Exception ex) { Log("ini save: " + ex.Message); }
        }

        void LoadCars()
        {
            try
            {
                if (!File.Exists(carsPath)) return;
                foreach (string line in File.ReadAllLines(carsPath))
                {
                    string[] p = line.Split('\t');
                    if (p.Length != 3) continue;
                    cars[p[0]] = new CarData { On = p[1] == "1", Song = p[2] };
                }
            }
            catch (Exception ex) { Log("cars load: " + ex.Message); }
        }

        void SaveCars()
        {
            try
            {
                List<string> l = new List<string>();
                foreach (KeyValuePair<string, CarData> kv in cars)
                    l.Add(kv.Key + "\t" + (kv.Value.On ? "1" : "0") + "\t" + kv.Value.Song);
                File.WriteAllLines(carsPath, l.ToArray());
            }
            catch (Exception ex) { Log("cars save: " + ex.Message); }
        }

        static string CarKey(Vehicle v)
        {
            return v.Model.Hash.ToString();
        }

        bool CarOn(Vehicle v)
        {
            CarData c;
            return cars.TryGetValue(CarKey(v), out c) && c.On;   // unknown car = OFF
        }

        CarData DataFor(Vehicle v)
        {
            string key = CarKey(v);
            CarData c;
            if (!cars.TryGetValue(key, out c))
            {
                c = new CarData();
                int i = current >= 0 ? current : cursor;
                if (i >= 0 && i < songs.Count) c.Song = Path.GetFileName(songs[i]);
                cars[key] = c;
            }
            return c;
        }

        // when the player sits in another car, load that car's own song
        void LoadCarSong(Vehicle v)
        {
            string key = CarKey(v);
            if (key == activeKey) return;
            activeKey = key;
            CarData c;
            if (!cars.TryGetValue(key, out c)) return;   // new car: keep the last song
            int i = IndexOfSong(c.Song);
            if (i < 0) return;
            if (i != current) { StopTrack(); current = i; dirty = true; }
            cursor = i;
        }

        // save the chosen song into the car it belongs to
        void RememberSong()
        {
            if (mobileMusic || current < 0 || current >= songs.Count) return;
            Vehicle v = Game.Player.Character.CurrentVehicle;
            if (v == null && outsideCar && musicCar != null && musicCar.Exists()) v = musicCar;
            if (v == null) return;
            DataFor(v).Song = Path.GetFileName(songs[current]);
            SaveCars();
        }

        static float Clamp(float v, float lo, float hi) { return v < lo ? lo : (v > hi ? hi : v); }

        // ---------- playback ----------
        void StopTrack()
        {
            if (track != null) { track.Dispose(); track = null; }
        }

        bool StartCurrent()
        {
            if (songs.Count == 0) return false;
            for (int tries = 0; tries < songs.Count; tries++)
            {
                if (current < 0 || current >= songs.Count) current = cursor;
                try
                {
                    StopTrack();
                    track = new Track(songs[current]);
                    track.Fx.Master = volume;
                    failCount = 0;
                    cursor = current;
                    dirty = true;
                    return true;
                }
                catch (Exception ex)
                {
                    Log("cannot play " + songs[current] + ": " + ex.Message);
                    failCount++;
                    current = (current + 1) % songs.Count;
                }
            }
            Notification.Show("~r~Music player: no playable file found, player turned OFF.");
            powerOn = false; dirty = true; StopTrack();
            return false;
        }

        void PlaySongIndex(int i)
        {
            if (songs.Count == 0) return;
            userPaused = false;
            current = ((i % songs.Count) + songs.Count) % songs.Count;
            cursor = current;
            if (StartCurrent()) RememberSong();
        }

        void ChangeSong(int d)
        {
            if (songs.Count == 0) return;
            PlaySongIndex((current < 0 ? cursor : current) + d);
        }

        // ---------- main loop ----------
        void OnTick(object sender, EventArgs e)
        {
            Init();

            Ped ped = Game.Player.Character;
            if (mobileMusic) activeKey = null;
            else if (ped != null && ped.Exists() && ped.CurrentVehicle != null) LoadCarSong(ped.CurrentVehicle);

            if (menuOpen) DrawMenu();

            bool audible = false;
            float gain = 0f, pan = 0f, cut = 20000f;
            status = "";

            if (!powerOn) status = "Power OFF";
            else if (userPaused) status = "Paused (press O)";
            else if (songs.Count == 0) status = "No songs";
            else if (ped == null || !ped.Exists() || !ped.IsAlive) status = "";
            else if (mobileMusic)
            {
                // phone mode: no car, no engine, no effects
                audible = true; gain = 1f; status = "Playing (phone)";
            }
            else
            {
                Vehicle veh = ped.CurrentVehicle;
                if (veh != null)
                {
                    if (CarOn(veh))
                    {
                        musicCar = veh;
                        if (!veh.IsEngineRunning) status = "Waiting: start the engine";
                        else if (FirstPersonInCar())
                        {
                            // inside the car, first person view: clean cabin sound
                            audible = true; gain = 1f; cut = 14000f; status = "Playing";
                        }
                        else if (outsideCar)
                        {
                            // third person view with "Outside car audio" ON: it sounds as if it comes from the car (distance from the camera)
                            audible = CarSound(GameplayCamera.Position, out gain, out pan, out cut);
                            status = audible ? "Playing (from car)" : "Too far from the car";
                        }
                        else status = "Silent: first person view only";
                    }
                    else { musicCar = null; status = "Music OFF in this car"; }
                }
                else if (outsideCar && musicCar != null && musicCar.Exists() && musicCar.IsEngineRunning)
                {
                    // on foot, "Outside car audio" ON: from the car, quieter and duller the farther you walk away
                    audible = CarSound(ped.Position, out gain, out pan, out cut);
                    status = audible ? "Playing (from car)" : "Too far from the car";
                }
                else status = "Waiting: sit in a car";
            }

            playing = audible;

            if (audible)
            {
                if (track == null)
                {
                    if (current < 0) current = cursor;
                    if (!StartCurrent()) return;
                }
                track.Fx.TargetGain = gain;
                track.Fx.TargetPan = pan;
                track.Fx.TargetCutoff = cut;
                track.Fx.Master = volume;
                track.Resume();
                if (track.Fx.Ended) ChangeSong(1);
            }
            else if (track != null)
            {
                track.Pause();
            }

            if (dirty && Environment.TickCount - lastSavedTick > 3000) SaveIni();
        }

        // first person view while sitting in a vehicle (same native the DoorLock script uses: view mode 4)
        static bool FirstPersonInCar()
        {
            try { return Function.Call<int>((Hash)0xA4FF579AC0E3AAAEUL) == 4; }   // GET_FOLLOW_VEHICLE_CAM_VIEW_MODE
            catch { return false; }
        }

        // sound that comes from musicCar and is heard at "listener": volume / pan / low-pass by distance and camera direction
        bool CarSound(Vector3 listener, out float gain, out float pan, out float cut)
        {
            gain = 0f; pan = 0f; cut = 20000f;
            float dist = listener.DistanceTo(musicCar.Position);
            float t = dist / OutsideRange;
            if (t >= 1f) return false;
            float inv = 1f - t;
            gain = inv * inv;
            cut = 16000f * (float)Math.Pow(0.15, t);       // 16 kHz near -> ~2.4 kHz far
            Vector3 d = musicCar.Position - GameplayCamera.Position;
            float h = GameplayCamera.Rotation.Z * (float)Math.PI / 180f;
            float len = (float)Math.Sqrt(d.X * d.X + d.Y * d.Y);
            if (len > 0.5f)
                pan = ((d.X * (float)Math.Cos(h) + d.Y * (float)Math.Sin(h)) / len) * 0.7f * Math.Min(1f, len / 6f);
            return true;
        }

        // ---------- menu ----------
        void OnKeyDown(object sender, KeyEventArgs e)
        {
            if (!inited) return;
            if (e.KeyCode == Keys.O && !e.Alt && !e.Control)
            {
                if (!e.Shift) TogglePlay();
                else { menuOpen = !menuOpen; if (!menuOpen) { SaveIni(); SaveCars(); } }
                return;
            }
            if (!menuOpen) return;
            switch (e.KeyCode)
            {
                case Keys.Up: sel = (sel + Rows - 1) % Rows; break;
                case Keys.Down: sel = (sel + 1) % Rows; break;
                case Keys.Back: menuOpen = false; SaveIni(); SaveCars(); break;
                case Keys.Enter: Adjust(0); break;
                case Keys.Left: Adjust(-1); break;
                case Keys.Right: Adjust(1); break;
            }
        }

        // O key: pause if music is audible, otherwise turn it on
        void TogglePlay()
        {
            if (playing)
            {
                userPaused = true;
                playing = false;
                Notification.Show("Music: ~y~PAUSED");
                return;
            }
            userPaused = false;
            powerOn = true;
            dirty = true;
            Vehicle v = Game.Player.Character.CurrentVehicle;
            if (!mobileMusic && v != null && !CarOn(v))
            {
                DataFor(v).On = true;
                SaveCars();
            }
            Notification.Show("Music: ~g~ON");
        }

        void Adjust(int d)
        {
            Vehicle v = Game.Player.Character.CurrentVehicle;
            switch (sel)
            {
                case 0: mobileMusic = d == 0 ? !mobileMusic : d > 0; dirty = true; break;
                case 1: outsideCar = d == 0 ? !outsideCar : d > 0; dirty = true; break;
                case 2:
                    if (v != null)
                    {
                        CarData c = DataFor(v);
                        c.On = d == 0 ? !c.On : d > 0;
                        if (!c.On) musicCar = null;
                        SaveCars();
                    }
                    break;
                case 3:
                    if (d != 0) { volume = Clamp(volume + d * 0.05f, 0f, 1f); dirty = true; }
                    break;
                case 4:
                    if (songs.Count == 0) break;
                    if (d == 0) PlaySongIndex(cursor);
                    else cursor = ((cursor + d) % songs.Count + songs.Count) % songs.Count;
                    break;
                case 5:
                    powerOn = d == 0 ? !powerOn : d > 0; dirty = true;
                    if (!powerOn) StopTrack();
                    break;
            }
        }

        static string OnOff(bool b) { return b ? "ON" : "OFF"; }

        void DrawMenu()
        {
            Vehicle v = Game.Player.Character.CurrentVehicle;
            string song = songs.Count == 0 ? "-" : Path.GetFileNameWithoutExtension(songs[cursor]);
            if (song.Length > 28) song = song.Substring(0, 28) + "...";
            string[] rows =
            {
                "Mobile music (phone): " + OnOff(mobileMusic),
                "Outside car audio: " + OnOff(outsideCar),
                "Music in this car: " + (v == null ? "(sit in a car)" : OnOff(CarOn(v))),
                "Volume: " + (int)Math.Round(volume * 100) + "%",
                "Song: " + song + ((songs.Count > 0 && cursor == current) ? "  [now]" : ""),
                "Power: " + OnOff(powerOn)
            };
            float x = 40f, y = 140f, w = 460f, rh = 32f;
            new ContainerElement(new PointF(x, y), new SizeF(w, 70f + rows.Length * rh), Color.FromArgb(190, 0, 0, 0)).Draw();
            new TextElement("MUSIC PLAYER", new PointF(x + 14f, y + 8f), 0.55f, Color.White, GTA.UI.Font.ChaletLondon, GTA.UI.Alignment.Left).Draw();
            for (int i = 0; i < rows.Length; i++)
            {
                if (i == sel)
                    new ContainerElement(new PointF(x + 6f, y + 44f + i * rh), new SizeF(w - 12f, rh - 2f), Color.FromArgb(150, 40, 110, 200)).Draw();
                new TextElement(rows[i], new PointF(x + 14f, y + 46f + i * rh), 0.40f, Color.White, GTA.UI.Font.ChaletLondon, GTA.UI.Alignment.Left).Draw();
            }
            new TextElement(status.Length > 0 ? status : "Up/Down  Enter  Left/Right  Back=close",
                new PointF(x + 14f, y + 48f + rows.Length * rh), 0.32f, Color.LightGray, GTA.UI.Font.ChaletLondon, GTA.UI.Alignment.Left).Draw();
        }
    }
}
