// Sample playback using the GM DLS bank on this Windows installation.
let audioContext=null,musicBus=null,sfxBus=null,musicEnabled=true,musicTimer=null;
let trackName=null,trackStart=0,noteIndex=0,bankReady=false;
let musicVolume=.55,effectsVolume=.65;
const sampleBuffers=new Map(),effectBuffers=new Map();
function bytes64(s){
  const raw=atob(s),bytes=new Uint8Array(raw.length);
  for(let i=0;i<raw.length;i++)bytes[i]=raw.charCodeAt(i);
  return bytes.buffer;
}
function startAudio(){
  const AudioContextClass=window.AudioContext||window.webkitAudioContext;
  if(!AudioContextClass)return;
  if(!audioContext){
    audioContext=new AudioContextClass();
    musicBus=audioContext.createGain();musicBus.connect(audioContext.destination);
    sfxBus=audioContext.createGain();sfxBus.connect(audioContext.destination);setAudioLevels();
    const jobs=Object.entries(window.SOUNDBANK.samples).map(async ([id,data])=>{
      const buffer=await audioContext.decodeAudioData(bytes64(data));sampleBuffers.set(id,buffer);
    });
    const effects=["sword","pain","critical","miss","deku","enemyPop","enemyKill","linkAttack","dekuPain","dekuCritical"];
    for(const name of effects){
      const b=window.EFFECTS[name];if(!b)continue;
      jobs.push(audioContext.decodeAudioData(bytes64(b)).then(buf=>effectBuffers.set(name,buf)));
    }
    Promise.all(jobs).then(()=>{
      bankReady=true;trackStart=audioContext.currentTime+.08;noteIndex=0;
    }).catch(e=>console.warn("No se pudo cargar el banco de sonido",e));
    musicTimer=setInterval(scheduleMusic,80);
  }
  audioContext.resume().catch(()=>{});
}
function setAudioLevels(){
  if(!audioContext)return;
  musicBus.gain.value=musicEnabled?musicVolume*.5:0;
  sfxBus.gain.value=effectsVolume;
}
function playEffect(name,rate=1){
  if(!audioContext||!effectBuffers.has(name))return;
  const source=audioContext.createBufferSource();
  source.buffer=effectBuffers.get(name);source.playbackRate.value=rate;
  source.connect(sfxBus);source.onended=()=>source.disconnect();source.start();
}
function playNote(note,when){
  const [start,duration,pitch,velocity,program,channel,level=1,pan=0,bend=0]=note;
  const selected=0;
  const key=channel===9?"d0":"p"+selected;
  const regions=window.SOUNDBANK.instruments[key];if(!regions)return;
  const candidates=regions.filter(r=>pitch>=r[0]&&pitch<=r[1]);
  const region=candidates.find(r=>velocity>=r[2]&&velocity<=r[3])||candidates[0]||regions[0];
  const [lo,hi,vl,vh,id,root,fine,loop]=region;
  const buffer=sampleBuffers.get(String(id));if(!buffer)return;
  const c=audioContext,source=c.createBufferSource(),gain=c.createGain();
  source.buffer=buffer;source.playbackRate.value=channel===9?1:Math.pow(2,(pitch-root-fine/100+bend)/12);
  if(loop){
    const rate=window.SOUNDBANK.rates[String(id)];
    source.loop=true;source.loopStart=loop[0]/rate;source.loopEnd=Math.min(buffer.duration,(loop[0]+loop[1])/rate);
    if(source.loopEnd<=source.loopStart)source.loop=false;
  }
  const end=when+Math.max(.035,duration),volume=Math.max(.0001,velocity/127*.55*level);
  gain.gain.setValueAtTime(.0001,when);
  gain.gain.exponentialRampToValueAtTime(volume,when+.009);
  gain.gain.setValueAtTime(volume*.85,Math.max(when+.01,end-.02));
  gain.gain.exponentialRampToValueAtTime(.0001,end+.09);
  source.connect(gain);
  const panner=c.createStereoPanner?c.createStereoPanner():null;
  if(panner){panner.pan.value=Math.max(-1,Math.min(1,pan));gain.connect(panner);panner.connect(musicBus);}
  else gain.connect(musicBus);
  source.onended=()=>{source.disconnect();gain.disconnect();if(panner)panner.disconnect();};
  source.start(when);source.stop(end+.1);
}
function scheduleMusic(){
  if(!audioContext||audioContext.state!=="running"||!bankReady||!musicEnabled||!trackName)return;
  const track=window.MUSIC.tracks[trackName];if(!track||!track.duration)return;
  const now=audioContext.currentTime;
  if(now>trackStart+track.duration){
    trackStart+=Math.max(1,Math.floor((now-trackStart)/track.duration))*track.duration;noteIndex=0;
  }
  while(noteIndex<track.notes.length&&trackStart+track.notes[noteIndex][0]<now+.22){
    const n=track.notes[noteIndex++],when=trackStart+n[0];
    if(when>=now-.03)playNote(n,Math.max(now+.005,when));
  }
}
function switchMusic(mapId){
  const name=window.MUSIC.maps[String(mapId)]||null;
  if(name===trackName)return;
  trackName=name;noteIndex=0;
  if(audioContext){
    musicBus.disconnect();musicBus=audioContext.createGain();musicBus.connect(audioContext.destination);
    setAudioLevels();trackStart=audioContext.currentTime+.08;
  }
}
function toggleMusic(){
  musicEnabled=!musicEnabled;
  if(audioContext){
    musicBus.disconnect();musicBus=audioContext.createGain();musicBus.connect(audioContext.destination);
    setAudioLevels();trackStart=audioContext.currentTime+.08;noteIndex=0;
  }
  return musicEnabled;
}
