"use strict";
const A=window.ATLAS, rules=window.RULES, M=992, TILE=32;
const canvas=document.getElementById("game"), ctx=canvas.getContext("2d");
const el=id=>document.getElementById(id);
const dirs=[[0,-1],[0,1],[-1,0],[1,0]];
const names=["N","S","O","E"];
const images=new Map(), imageUse=new Map(), keys=new Set(), actors=[];
let animationAtlas=null;
let scene=229, x=0,y=0,spawnX=0,spawnY=0, facing=1,zoom=2,scale=2,VW=480,VH=270;
let hp=80, shownHP=-1,sim=0,last=0,phase=0,walking=false,attackAt=-100,hitDone=true;
let stamina=1,sprinting=false,staminaExhausted=false,exhaustionBlink=0;
let staminaRecoveryDelay=0,sprintRequested=false;
const staminaWheels=3;
const sprintSpeedRatio=8.1/5.55;
let attackQueued=false,debug=false,showMap=true,idle=0,regen=0,transition=null,lastPortal="";
let playing=false,stickId=null,stickX=0,stickY=0,stickDX=0,stickDY=0;
let rockImage,legacyAttackImage,playerImage,playerShadow,deathImage,enemyImages={},godMode=false;
let defeatEffect="enemyKill";
let playerInv=0,knockX=0,knockY=0,knockTime=0,damageTexts=[],lastMapId=null;
const combatLegend=document.createElement("div");
combatLegend.hidden=true;
combatLegend.style.cssText="position:fixed;left:8px;bottom:52px;z-index:20;pointer-events:none;background:#211b29e8;color:white;padding:8px 10px;border-radius:5px;font:12px/1.45 monospace";
combatLegend.innerHTML='<b>F3 · Colisiones</b><br><span style="color:#ff7777">■</span> Terreno bloqueado<br><span style="color:#ffb347">■</span> Bloqueo solo NPC<br><span style="color:#37d2ff">■</span> Visión enemiga<br><span style="color:#ff5080">■</span> Ataque enemigo<br><span style="color:#ffdc46">■</span> Contacto<br><span style="color:#50ff78">■</span> Ataque de Link<br><span style="color:white">□</span> Cuerpo de Link';
const debugPosition=document.createElement('div');
combatLegend.firstElementChild.after(debugPosition);
document.body.appendChild(combatLegend);
function resize(){
  const dpr=window.devicePixelRatio||1;
  scale=Math.max(1,Math.round(zoom*dpr));
  document.documentElement.style.setProperty("--game-pixel",scale/dpr+"px");
  sizeCanvas();
}
function sizeCanvas(){
  const dpr=window.devicePixelRatio||1;
  VW=Math.max(1,Math.min(M,Math.floor(innerWidth*dpr/scale)));
  VH=Math.max(1,Math.min(M,Math.floor(innerHeight*dpr/scale)));
  canvas.width=VW*scale;canvas.height=VH*scale;
  canvas.style.width=canvas.width/dpr+"px";canvas.style.height=canvas.height/dpr+"px";
  canvas.style.transform="";
  const r=canvas.getBoundingClientRect();
  canvas.style.transform="translate("+((Math.round(r.left*dpr)-r.left*dpr)/dpr)+"px,"+((Math.round(r.top*dpr)-r.top*dpr)/dpr)+"px)";
}
addEventListener("resize",resize);resize();
function load(path){return new Promise((resolve,reject)=>{const im=new Image();im.onload=()=>resolve(im);im.onerror=()=>reject(Error(path));im.src=path;});}
function composeTileAnimation(base,cells,atlas){
  const frames=[];
  for(let phase=0;phase<2;phase++){
    const layers=base.map(image=>{
      const c=document.createElement("canvas");c.width=M;c.height=M;
      c.getContext("2d").drawImage(image,0,0);return c;
    });
    const contexts=layers.map(c=>c.getContext("2d"));
    for(const [tile,index] of cells){
      const dx=tile%31*32,dy=Math.floor(tile/31)*32;
      const sx=index%32*64,sy=Math.floor(index/32)*64+phase*32;
      for(let layer=0;layer<2;layer++){
        const c=contexts[layer];c.clearRect(dx,dy,32,32);
        c.drawImage(atlas,sx+layer*32,sy,32,32,dx,dy,32,32);
      }
    }
    frames.push(layers);
  }
  frames[0].alternate=frames[1];return frames[0];
}
function ensureMap(id){
  imageUse.set(id,performance.now());
  if(!images.has(id)){
    const cells=window.TILE_ANIMATIONS[id];
    const revision=id===229?"?v=bridge229":"?v=grass2";
    const base=Promise.all([load("assets/worldmaps/low"+id+".png"+revision),load("assets/worldmaps/high"+id+".png")]);
    if(cells&&!animationAtlas)animationAtlas=load("assets/tile-animations.png?v=grass2");
    const p=cells?Promise.all([base,animationAtlas]).then(([layers,atlas])=>composeTileAnimation(layers,cells,atlas)):base;
    p.then(pair=>{p.resolved=pair;});images.set(id,p);
  }
  return images.get(id);
}
function pruneMaps(){
  if(images.size<=12)return;
  const candidates=[...images.keys()].filter(id=>images.get(id).resolved)
    .sort((a,b)=>imageUse.get(a)-imageUse.get(b));
  for(const id of candidates){
    if(images.size<=12)break;
    if(performance.now()-imageUse.get(id)<5000)continue;
    images.delete(id);imageUse.delete(id);
  }
}
function origin(id,sc){
  return [0,0];
}
function locate(px,py,sc=scene){
  if(px<0||py<0||px>=M||py>=M||!A.maps[sc])return null;
  return {id:Number(sc),map:A.maps[sc],lx:px,ly:py,ox:0,oy:0};
}
function linked(a,b){return Object.values(A.maps[a].links).includes(Number(b));}
function stand(px,py,sc=scene){
  const center=locate(px,py,sc);if(!center)return false;
  for(const dx of [-7,7])for(const dy of [-6,6]){
    const q=locate(px+dx,py+dy,sc);
    if(!q||(q.id!==center.id&&!linked(center.id,q.id)))return false;
    const tx=Math.floor(q.lx/TILE),ty=Math.floor(q.ly/TILE);
    if(q.map.blocked[ty*31+tx])return false;
  }
  return true;
}
const npcTerrain=new Map();
function npcStand(px,py,id=scene){
  if(!stand(px,py,id))return false;
  if(!npcTerrain.has(id))npcTerrain.set(id,new Set(A.maps[id].npcBlocked));
  const blocked=npcTerrain.get(id);
  for(const dx of [-7,0,7])for(const dy of [-6,0,6]){
    const p=locate(px+dx,py+dy,id);
    if(!p||blocked.has(Math.floor(p.ly/32)*31+Math.floor(p.lx/32)))return false;
  }
  return true;
}
function nearestFree(sc,px,py){
  if(stand(px,py,sc))return [px,py];
  for(let r=4;r<=128;r+=4)for(let i=0;i<16;i++){
    const a=i*Math.PI/8,qx=px+Math.cos(a)*r,qy=py+Math.sin(a)*r;
    if(stand(qx,qy,sc))return [qx,qy];
  }
  return null;
}
function targetPosition(id,tx,ty){
  const sc=Number(id),[ox,oy]=origin(id,sc);
  const px=ox+tx*TILE+16,py=oy+ty*TILE+16;
  let p=godMode? [px,py]:nearestFree(sc,px,py);
  if(!p){
    let best=Infinity;
    for(let j=0;j<31;j++)for(let i=0;i<31;i++){
      const qx=ox+i*32+16,qy=oy+j*32+16,d=Math.hypot(qx-px,qy-py);
      if(d<best&&stand(qx,qy,sc)){best=d;p=[qx,qy];}
    }
  }
  return p?{sc,x:p[0],y:p[1],id:Number(id)}:null;
}
function portalTo(id,tx,ty){
  if(transition)return;
  const dest=targetPosition(id,tx,ty);if(!dest)return;
  transition={dest,time:0,ready:false,failed:false};
  ensureMap(id).then(()=>{if(transition)transition.ready=true;}).catch(()=>{if(transition)transition.failed=true;});
}
function updateTransition(dt){
  if(!transition)return false;
  const f=el("fade");f.style.display="grid";transition.time+=dt;
  if(transition.failed){transition=null;f.style.display="none";return false;}
 if(transition.time>=.12&&!transition.ready)transition.time=.12;
 f.style.opacity=String(Math.max(0,Math.min(1,transition.time/.12,(.24-transition.time)/.12)));
 if(transition.time>=.12&&!transition.arrived&&transition.reset){
   const saved=transition;reset();transition=saved;transition.arrived=true;f.style.display="grid";
 }else if(transition.time>=.12&&!transition.arrived){
    const d=transition.dest;rocks.length=0;scene=d.sc;x=d.x;y=d.y;transition.arrived=true;ensureActors(scene);
    lastPortal=portalKey();idle=0;regen=0;switchMusic(d.id);resize();
  }
 if(transition.time>=.24){transition=null;f.style.display="none";}
  return true;
}
function portalKey(){
  const p=locate(x,y);return p?p.id+":"+Math.floor(p.lx/32)+":"+Math.floor(p.ly/32):"";
}
function checkWarp(){
  const p=locate(x,y);if(!p)return;
  const key=portalKey();if(key===lastPortal)return;lastPortal=key;
  const w=p.map.warps.find(w=>w.x===Math.floor(p.lx/32)&&w.y===Math.floor(p.ly/32));
  if(w)portalTo(w.to,w.tx,w.ty);
}
function moveAxis(dx,dy){
  if(!dx&&!dy)return;
  if(stand(x+dx,y+dy)){x+=dx;y+=dy;checkWarp();return;}
  const p=locate(x,y);if(!p)return;
  let d=null;
  if(dx<0&&p.lx<12)d="O";if(dx>0&&p.lx>M-12)d="E";
  if(dy<0&&p.ly<12)d="N";if(dy>0&&p.ly>M-12)d="S";
  if(d&&p.map.exits[d]){
    const tx=d==="O"?30:d==="E"?0:Math.floor(p.lx/32);
    const ty=d==="N"?30:d==="S"?0:Math.floor(p.ly/32);
    portalTo(p.map.exits[d],tx,ty);
  }
}
function direction(dx,dy,old){return !dx&&!dy?old:Math.abs(dx)>Math.abs(dy)?(dx<0?2:3):(dy<0?0:1);}
const populated=new Set();
function addActor(px,py,type,id){
  actors.push({x:px,y:py,homeX:px,homeY:py,scene:id,type,hp:type===1?12:16,
    dir:1,phase:0,moving:false,attack:-100,dead:0,turn:0,patrol:0,aggro:0,inv:0,kx:0,ky:0,kt:0});
}
function ensureActors(id){
  if(populated.has(id))return;
  populated.add(id);
  const m=A.maps[id],types=m.npcs;if(!types.length)return;
  const count=Math.min(4,Math.max(1,Math.round(types.length/3)));
  let placed=0;
  for(let tries=0;tries<150&&placed<count;tries++){
    const tx=2+Math.floor(Math.random()*27),ty=2+Math.floor(Math.random()*27);
    const px=tx*32+16,py=ty*32+16;
    if(!npcStand(px,py,id)||(id===229&&Math.hypot(px-spawnX,py-spawnY)<180))continue;
    if(actors.some(a=>a.scene===id&&Math.hypot(a.x-px,a.y-py)<48))continue;
    if(m.warps.some(w=>w.x===tx&&w.y===ty))continue;
    addActor(px,py,types[Math.floor(Math.random()*types.length)],id);placed++;
  }
}
function makeActors(){actors.length=0;populated.clear();ensureActors(scene);}
function reset(){
  rocks.length=0;
  stamina=1;sprinting=false;staminaExhausted=false;exhaustionBlink=0;
  staminaRecoveryDelay=0;sprintRequested=false;
  scene=229;x=spawnX;y=spawnY;hp=80;shownHP=-1;facing=1;phase=0;attackAt=-100;hitDone=true;
  idle=0;regen=0;attackQueued=false;keys.clear();transition=null;lastPortal=portalKey();
  playerInv=0;knockTime=0;damageTexts=[];lastMapId=null;
  el("fade").style.display="none";makeActors();updateHearts();switchMusic(229);resize();
}
function requestReset(){
  if(transition)return;
  transition={dest:{id:229},time:0,ready:false,failed:false,reset:true};
  ensureMap(229).then(()=>{if(transition&&transition.reset)transition.ready=true;})
    .catch(()=>{if(transition&&transition.reset)transition.failed=true;});
}
function updateHearts(){
  if(hp===shownHP)return;shownHP=hp;
  el("hud").setAttribute("aria-label","Vida "+hp+" de 80");
  el("hud").innerHTML=Array.from({length:20},(_,i)=>'<span class="heart'+(i>=Math.ceil(hp/4)?' empty':i===Math.ceil(hp/4)-1?' active':'')+'" aria-hidden="true"></span>').join("");
}
function attackSound(){playEffect("sword");}
function actorSolid(px,py,ignore=null){
  return actors.some(a=>a!==ignore&&a.scene===scene&&a.hp>0&&Math.hypot(a.x-px,a.y-py)<16);
}
function playerCanMove(px,py){
  if(!godMode&&!stand(px,py))return false;
  if(godMode){
    const a=locate(x,y),b=locate(px,py);
    if(!a||!b||(a.id!==b.id&&!linked(a.id,b.id)))return false;
  }
  return godMode||!actorSolid(px,py);
}
function numberAt(px,py,value,enemy){
  damageTexts.push({x:px,y:py,value,enemy,at:sim});
}
function hurtPlayer(a){
  if(playerInv>0||godMode)return false;
  hp=Math.max(0,hp-4);playerInv=.8;idle=0;regen=0;
  const dx=x-a.x,dy=y-a.y,len=Math.hypot(dx,dy)||1;
  knockX=dx/len;knockY=dy/len;knockTime=.16;
  numberAt(x,y-28,4,false);playEffect("pain");return true;
}
const rocks=[];
const rockRange=7*TILE,rockSpeed=180,breakDistance=4*TILE;
const mouthOffsets=[[0,-14],[0,-3],[-9,-10],[9,-10]];
function shootRock(actor){
  const [offsetX,offsetY]=mouthOffsets[actor.dir];
  const startX=actor.x+offsetX,startY=actor.y+offsetY;
  const dx=x-startX,dy=y-10-startY;
  const distance=Math.hypot(dx,dy)||1;
  rocks.push({x:startX,y:startY,vx:dx/distance*rockSpeed,vy:dy/distance*rockSpeed,
    traveled:0,fragments:[]});
}
function moveRocks(dt){
  let damaged=false;
  for(let i=rocks.length-1;i>=0;i--){
    const rock=rocks[i];
    const previous=rock.traveled;
    rock.traveled+=rockSpeed*dt;
    rock.x+=rock.vx*dt;rock.y+=rock.vy*dt;
    const hit=Math.abs(rock.x-x)<=10&&Math.abs(rock.y-(y-10))<=10;
    if(hit||rock.traveled>=rockRange||!locate(rock.x,rock.y)||!stand(rock.x,rock.y+10)){
      if(hit)damaged=hurtPlayer(rock)||damaged;
      rocks.splice(i,1);
      continue;
    }
    for(const fragment of rock.fragments){
      fragment.x+=fragment.vx*dt;fragment.y+=fragment.vy*dt;
      fragment.life-=dt;
    }
    rock.fragments=rock.fragments.filter(fragment=>fragment.life>0);
    for(const distance of [breakDistance,breakDistance+TILE]){
      if(previous>=distance||rock.traveled<distance)continue;
      const side=distance===breakDistance?1:-1;
      const elapsed=(rock.traveled-distance)/rockSpeed;
      const vx=rock.vx*.35-rock.vy*.09*side,vy=rock.vy*.35+rock.vx*.09*side;
      rock.fragments.push({x:rock.x+(vx-rock.vx)*elapsed,y:rock.y+(vy-rock.vy)*elapsed,
        vx,vy,life:.32-elapsed});
    }
  }
  return damaged;
}
function drawRock(rock){
  for(const fragment of rock.fragments){
    const size=Math.max(1,Math.ceil(3*fragment.life/.32));
    ctx.drawImage(rockImage,2,2,3,3,Math.round(fragment.x-size/2),Math.round(fragment.y-size/2),size,size);
  }
  const progress=Math.max(0,(rock.traveled-breakDistance)/(rockRange-breakDistance));
  const width=Math.max(1,Math.ceil(8*(1-progress)));
  const height=Math.max(1,Math.ceil(7*(1-progress)));
  ctx.drawImage(rockImage,Math.round(rock.x-width/2),Math.round(rock.y-height/2),width,height);
}
const octorokSightRange=268.8, chuchuDetectionRange=190.4;
function sight(a,dx,dy,dist){
  if(dist>octorokSightRange)return false;
  const d=dirs[a.dir];
  if(dx*d[0]+dy*d[1]<dist*.65)return false;
  for(let t=16;t<dist;t+=16)if(!stand(a.x+dx*t/dist,a.y+dy*t/dist,scene))return false;
  return true;
}
function movePlayer(dx,dy){
  if(!dx&&!dy)return;
  if(playerCanMove(x+dx,y+dy)){
    if(godMode){x+=dx;y+=dy;checkWarp();}else moveAxis(dx,dy);
    return;
  }
  const a=actors.find(a=>a.scene===scene&&a.hp>0&&Math.hypot(a.x-(x+dx),a.y-(y+dy))<16);
  if(a)hurtPlayer(a);
  else moveAxis(dx,dy);
}
function update(dt){
  sim+=dt;playerInv=Math.max(0,playerInv-dt);
  damageTexts=damageTexts.filter(n=>sim-n.at<.9);
  if(updateTransition(dt))return;
  let dx=Number(keys.has("KeyD")||keys.has("ArrowRight"))-Number(keys.has("KeyA")||keys.has("ArrowLeft"))+stickDX;
  let dy=Number(keys.has("KeyS")||keys.has("ArrowDown"))-Number(keys.has("KeyW")||keys.has("ArrowUp"))+stickDY;
  const len=Math.hypot(dx,dy),wantsSprint=touchRunning()||keys.has("ShiftLeft")||keys.has("ShiftRight");
  sprinting=wantsSprint&&len>0&&!staminaExhausted;
  exhaustionBlink=Math.max(0,exhaustionBlink-dt);
  if(sprinting){
    if(!sprintRequested)stamina=Math.max(0,stamina-.02/staminaWheels);
    stamina=Math.max(0,stamina-.3/staminaWheels*dt);
    staminaRecoveryDelay=10/30;
    if(stamina===0){
      staminaExhausted=true;exhaustionBlink=1.5;sprinting=false;
      staminaRecoveryDelay=1;
    }
  }else{
    const recoveryTime=Math.max(0,dt-staminaRecoveryDelay);
    staminaRecoveryDelay=Math.max(0,staminaRecoveryDelay-dt);
    stamina=Math.min(1,stamina+.3*recoveryTime);
    if(stamina===1)staminaExhausted=false;
  }
  sprintRequested=wantsSprint&&len>0;
  facing=direction(dx,dy,facing);
  const speed=sprinting?rules.walkSpeed*sprintSpeedRatio:staminaExhausted?rules.walkSpeed*12/16:rules.walkSpeed;
  if(len>0){const mag=Math.min(1,len);dx=dx/len*speed*dt*mag;dy=dy/len*speed*dt*mag;}
  const ox=x,oy=y;
  if(knockTime>0){
    const k=160*Math.min(dt,knockTime);knockTime-=dt;
    if(playerCanMove(x+knockX*k,y))x+=knockX*k;
    if(playerCanMove(x,y+knockY*k))y+=knockY*k;
  }else{movePlayer(dx,0);if(!transition)movePlayer(0,dy);}
  walking=x!==ox||y!==oy;phase=walking?phase+dt*(sprinting?sprintSpeedRatio:staminaExhausted?12/16:1):0;
  const wants=attackQueued||keys.has("Space")||keys.has("ControlLeft")||keys.has("ControlRight");
  if(wants&&sim-attackAt>=rules.attackCooldown){attackAt=sim;hitDone=false;attackQueued=false;attackSound();}
  if(sim-attackAt>=rules.attackCooldown)attackQueued=false;
  if(!hitDone&&sim-attackAt>=rules.hitDelay){
    hitDone=true;let best=null,dist=rules.attackRange;
    for(const a of actors){
      if(a.scene!==scene||a.hp<=0)continue;
      const ex=a.x-x,ey=a.y-y,d=Math.hypot(ex,ey),v=dirs[facing];
      if(d<dist&&ex*v[0]+ey*v[1]>=-8){best=a;dist=d;}
    }
    if(best&&best.inv<=0){
      best.hp=Math.max(0,best.hp-4);best.inv=.15;best.aggro=godMode?0:3;
      const ex=best.x-x,ey=best.y-y,len=Math.hypot(ex,ey)||1;
      best.kx=ex/len;best.ky=ey/len;best.kt=.12;
      numberAt(best.x,best.y-30,4,true);
      if(!best.hp){best.dead=sim+20;best.deathAt=sim;playEffect(defeatEffect);}
    }
  }
  let damaged=moveRocks(dt);
  for(const a of actors){
    if(a.scene!==scene)continue;
    a.inv=Math.max(0,a.inv-dt);
    if(a.hp<=0){
      if(sim>=a.dead){a.hp=a.type===1?12:16;a.x=a.homeX;a.y=a.homeY;a.aggro=0;a.inv=0;}
      continue;
    }
    const ex=x-a.x,ey=y-a.y,dist=Math.hypot(ex,ey);
    if(dist>700){a.moving=false;continue;}
    a.aggro=Math.max(0,a.aggro-dt);
    if(godMode)a.aggro=0;
    const sees=!godMode&&(a.type===1?(dist>0&&sight(a,ex,ey,dist)):dist<chuchuDetectionRange);
    if(sees)a.aggro=3;
    let vx=0,vy=0;
    const ranged=a.type===1&&a.aggro>0&&dist<=rockRange&&dist>=30&&sight(a,ex,ey,dist);
    if(a.aggro>0&&dist>22&&!ranged){vx=ex/dist;vy=ey/dist;}
    else if(a.aggro<=0){
      a.turn-=dt;if(a.turn<=0){a.patrol=Math.floor(Math.random()*5);a.turn=.5+Math.random()*1.5;}
      if(a.patrol<4)[vx,vy]=dirs[a.patrol];
    }
    a.dir=(ranged||dist<30)&&a.aggro>0?direction(ex,ey,a.dir):direction(vx,vy,a.dir);
    const ax=a.x,ay=a.y,step=rules.enemySpeed*dt;
      if(a.kt>0){
      const k=150*Math.min(dt,a.kt);a.kt-=dt;vx=a.kx;vy=a.ky;
      if(npcStand(a.x+vx*k,a.y,scene)&&!actorSolid(a.x+vx*k,a.y,a)&&Math.hypot(a.x+vx*k-x,a.y-y)>16)a.x+=vx*k;
      if(npcStand(a.x,a.y+vy*k,scene)&&!actorSolid(a.x,a.y+vy*k,a)&&Math.hypot(a.x-x,a.y+vy*k-y)>16)a.y+=vy*k;
    }else{
      if(npcStand(a.x+vx*step,a.y,scene)&&!actorSolid(a.x+vx*step,a.y,a)&&Math.hypot(a.x+vx*step-x,a.y-y)>16)a.x+=vx*step;
      if(npcStand(a.x,a.y+vy*step,scene)&&!actorSolid(a.x,a.y+vy*step,a)&&Math.hypot(a.x-x,a.y+vy*step-y)>16)a.y+=vy*step;
    }
    a.moving=ax!==a.x||ay!==a.y;a.phase=a.moving?a.phase+dt:0;
    if(ranged&&sim-a.attack>=rules.enemyCooldown&&a.kt<=0){
      a.attack=sim;shootRock(a);
    }else if(a.aggro>0&&dist<30&&sim-a.attack>=rules.enemyCooldown&&playerInv<=0){a.attack=sim;damaged=hurtPlayer(a)||damaged;}
    else if(dist<16&&playerInv<=0)damaged=hurtPlayer(a)||damaged;
  }
  if(hp<=0){rocks.length=0;scene=229;x=spawnX;y=spawnY;hp=80;lastPortal=portalKey();idle=0;regen=0;playerInv=1;switchMusic(229);resize();}
  if(walking||wants||sim-attackAt<rules.attackActive||damaged){idle=0;regen=0;}
  else if(hp<80){idle+=dt;if(idle>=3){regen+=dt;if(regen>=2){hp=Math.min(80,hp+4);regen=0;}}}
  updateHearts();
}
function cameraPosition(){
  // Use the same world-pixel rounding as the sprite. Clamp only at map edges.
  return [
    Math.max(0,Math.min(M-VW,Math.round(x)-Math.floor(VW/2))),
    Math.max(0,Math.min(M-VH,Math.round(y)-Math.floor(VH/2)))
  ];
}
function sprite(im,px,py,dir,anim){
  ctx.drawImage(im,(dir*3+anim)*32,0,32,32,Math.round(px)-16,Math.round(py)-28,32,32);
}
function drawLink(px,py,dir,frame){
  ctx.drawImage(playerImage,(dir*11+frame)*32,0,32,32,Math.round(px)-16,Math.round(py)-28+(dir===0?0:1),32,32);
}
function debugCircle(px,py,r,fill,stroke){
  ctx.beginPath();ctx.arc(px,py,r,0,Math.PI*2);
  ctx.fillStyle=fill;ctx.strokeStyle=stroke;ctx.fill();ctx.stroke();
}
function drawCombatDebug(cx,cy){
  const positionLabel=`Mapa ${scene} · Casilla X:Y ${Math.floor(x/TILE)}:${Math.floor(y/TILE)}`;
  if(debugPosition.textContent!==positionLabel)debugPosition.textContent=positionLabel;
  ctx.save();ctx.lineWidth=1;
  for(const a of actors){
    const range=a.type===1?octorokSightRange:chuchuDetectionRange;
    if(a.scene!==scene||a.hp<=0||a.x<cx-range||a.y<cy-range||a.x>cx+VW+range||a.y>cy+VH+range)continue;
    if(a.type===1){
      const d=dirs[a.dir],angle=Math.atan2(d[1],d[0]),half=Math.acos(.65);
      if(!a.debugSight||a.debugSight.dir!==a.dir||a.debugSight.scene!==scene||
        sim-a.debugSight.at>.15||Math.hypot(a.x-a.debugSight.x,a.y-a.debugSight.y)>8){
        const points=[];
        for(let i=0;i<=32;i++){
          const t=angle-half+2*half*i/32,dx=Math.cos(t),dy=Math.sin(t);
          let reach=16;
          for(;reach<=octorokSightRange;reach+=16)if(!stand(a.x+dx*reach,a.y+dy*reach,scene))break;
          reach=Math.min(octorokSightRange,reach);points.push([a.x+dx*reach,a.y+dy*reach]);
        }
        a.debugSight={dir:a.dir,scene,at:sim,x:a.x,y:a.y,points};
      }
      ctx.beginPath();ctx.moveTo(a.x,a.y);
      for(const [px,py] of a.debugSight.points)ctx.lineTo(px,py);
      ctx.closePath();ctx.fillStyle="rgba(55,210,255,.12)";ctx.strokeStyle="#37d2ff";ctx.fill();ctx.stroke();
    }else{
      debugCircle(a.x,a.y,chuchuDetectionRange,"rgba(55,210,255,.07)","#37d2ff");
    }
    debugCircle(a.x,a.y,30,"rgba(255,80,125,.13)","#ff5080");
    debugCircle(a.x,a.y,16,"rgba(255,220,70,.13)","#ffdc46");
  }
  const d=dirs[facing],angle=Math.atan2(d[1],d[0]),half=Math.acos(-8/rules.attackRange);
  ctx.beginPath();ctx.arc(x,y,rules.attackRange,angle-half,angle+half);
  ctx.closePath();ctx.fillStyle=sim-attackAt<rules.attackActive?"rgba(80,255,120,.35)":"rgba(80,255,120,.10)";
  ctx.strokeStyle="#50ff78";ctx.fill();ctx.stroke();
  ctx.strokeStyle="#ffffff";ctx.strokeRect(x-7,y-6,14,12);ctx.restore();
}
function outlined(text,px,py,color="#fff",fontSize=18){
  ctx.font=fontSize+'px Fixedsys, "Lucida Console", monospace';ctx.textAlign="center";ctx.textBaseline="bottom";
  ctx.fillStyle="#000";
  for(const [dx,dy] of [[-1,0],[1,0],[0,-1],[0,1]])ctx.fillText(text,Math.round(px)+dx,Math.round(py)+dy);
  ctx.fillStyle=color;ctx.fillText(text,Math.round(px),Math.round(py));
}
function draw(){
  const [cx,cy]=cameraPosition();
  ctx.setTransform(1,0,0,1,0,0);ctx.fillStyle="#17151c";ctx.fillRect(0,0,canvas.width,canvas.height);
  ctx.imageSmoothingEnabled=false;
  ctx.setTransform(scale,0,0,scale,-Math.round(cx)*scale,-Math.round(cy)*scale);
  const ids=[scene],visible=[];
  for(const id of ids){
    const [ox,oy]=origin(id,scene);
    if(ox+M<cx||oy+M<cy||ox>cx+VW||oy>cy+VH)continue;
    const pair=images.get(id)||ensureMap(id);
    imageUse.set(id,performance.now());
    if(!pair.resolved)continue;
    const layers=pair.resolved.alternate&&Math.floor(sim/.25)%2?pair.resolved.alternate:pair.resolved;
    visible.push({id,ox,oy,pair:layers});
    ctx.drawImage(layers[0],ox,oy);
  }
  const drawn=[{y,draw:()=>{
    ctx.save();if(playerInv>0&&Math.floor(sim*12)%2===0)ctx.globalAlpha=.32;
    ctx.drawImage(playerShadow,Math.round(x)-11,Math.round(y)-26,22,30);
    if(sim-attackAt<rules.attackActive)sprite(legacyAttackImage,x,y,facing,2);
    else drawLink(x,y,facing,walking?1+Math.floor(phase*16)%10:0);
    ctx.restore();
  }}];
  for(const a of actors){
    if(a.scene!==scene||a.x<cx-32||a.y<cy-32||a.x>cx+VW+32||a.y>cy+VH+32)continue;
    if(a.hp<=0&&(a.deathAt===undefined||sim-a.deathAt>=13*.051))continue;
    drawn.push({y:a.y,draw:()=>{
      ctx.save();
      if(a.hp<=0){
        const frame=Math.min(12,Math.floor((sim-a.deathAt)/.051));
        ctx.drawImage(deathImage,frame*32,0,32,32,Math.round(a.x)-16,Math.round(a.y)-28,32,32);
      }else{
        if(a.inv>0&&Math.floor(sim*24)%2===0)ctx.globalAlpha=.3;
        sprite(enemyImages[a.type],a.x,a.y,a.dir,sim-a.attack<.5?2:a.moving?Math.floor(a.phase*8)%2:0);
      }
      ctx.restore();
    }});
  }
  for(const rock of rocks){
    drawRock(rock);
  }
  drawn.sort((a,b)=>a.y-b.y).forEach(a=>a.draw());
  for(const v of visible){
    ctx.drawImage(v.pair[1],v.ox,v.oy);
    if(debug){
      const map=A.maps[v.id];
      ctx.fillStyle="rgba(255,40,30,.28)";
      for(let n=0;n<961;n++)if(map.blocked[n])
        ctx.fillRect(v.ox+n%31*32,v.oy+Math.floor(n/31)*32,32,32);
      ctx.fillStyle="rgba(255,165,40,.35)";
      for(const n of map.npcBlocked)if(!map.blocked[n])
        ctx.fillRect(v.ox+n%31*32,v.oy+Math.floor(n/31)*32,32,32);
    }
  }
  if(debug)drawCombatDebug(cx,cy);
  for(const a of actors){
    if(a.scene!==scene||a.hp<=0||a.x<cx-32||a.y<cy-32||a.x>cx+VW+32||a.y>cy+VH+32)continue;
    ctx.fillStyle="#17121c";ctx.fillRect(Math.round(a.x)-15,Math.round(a.y)-34,30,5);
    ctx.fillStyle="#d75b55";ctx.fillRect(Math.round(a.x)-14,Math.round(a.y)-33,28*a.hp/(a.type===1?12:16),3);
    outlined(a.type===1?"Octorok":"Chuchu verde",a.x,a.y-36,"#fff",9);
  }
  for(const n of damageTexts){
    const age=sim-n.at;ctx.save();ctx.globalAlpha=Math.max(0,1-age/.9);
    outlined(String(n.value),n.x,n.y-24*age,n.enemy?"#fff":"#ff7777");ctx.restore();
  }
  if(stamina<1||sprinting){
    const sx=Math.round(x)-13,sy=Math.round(y)-29;
    ctx.save();
    if(exhaustionBlink>0&&Math.floor(sim*12)%2===0)ctx.globalAlpha=.32;
    ctx.save();
    ctx.beginPath();ctx.arc(sx,sy,6,0,Math.PI*2);ctx.clip();
    ctx.shadowColor="rgba(0,0,0,.38)";ctx.shadowBlur=3;
    ctx.fillStyle="rgba(0,0,0,.22)";
    ctx.beginPath();ctx.arc(sx,sy,4.8,0,Math.PI*2);ctx.fill();
    ctx.restore();
    const low=stamina<=.1||staminaExhausted;
    if(low)ctx.globalAlpha*=.65+.35*Math.sin(sim*18);
    for(let ring=0;ring<staminaWheels;ring++){
      const radius=[2,3.5,4.5][ring],fill=Math.max(0,Math.min(1,stamina*staminaWheels-ring));
      if(fill>0){
        ctx.lineWidth=ring===0?2:1;
        ctx.beginPath();ctx.arc(sx,sy,radius,-Math.PI/2,-Math.PI/2+Math.PI*2*fill);
        ctx.strokeStyle=low?"#ff4545":"#65ef59";ctx.stroke();
      }
    }
    ctx.restore();
  }
  const here=locate(x,y);
  if(here&&lastMapId!==here.id){
    lastMapId=here.id;el("info").textContent=here.map.name;
    el("mapStatus").textContent="Mapa "+here.id+" · "+here.map.name;
    switchMusic(here.id);
  }
}
function frame(t){
  const dt=Math.min((t-(last||t))/1000,.05);last=t;
  if(playing){update(dt);draw();drawMini();}
  requestAnimationFrame(frame);
}
setInterval(pruneMaps,5000);
const mini=el("miniCanvas"),miniCtx=mini.getContext("2d");
const miniBase=document.createElement("canvas");miniBase.width=155;miniBase.height=155;
const baseCtx=miniBase.getContext("2d");let miniId=null;
function drawMini(){
  if(!showMap)return;
  const p=locate(x,y);if(!p)return;
  if(miniId!==p.id){
    miniId=p.id;
    for(let n=0;n<961;n++){
      baseCtx.fillStyle=p.map.blocked[n]?"#35283f":"#b09ac3";
      baseCtx.fillRect(n%31*5,Math.floor(n/31)*5,5,5);
    }
  }
  miniCtx.drawImage(miniBase,0,0);
  miniCtx.fillStyle="#f6e9ae";miniCtx.beginPath();
  miniCtx.arc(p.lx/32*5,p.ly/32*5,3.5,0,Math.PI*2);miniCtx.fill();
}
el("miniCollapse").onclick=()=>{
  const collapsed=el("mini").classList.toggle("collapsed");
  el("miniCollapse").innerHTML=collapsed?'<svg viewBox="0 0 24 24" width="18" height="18" aria-hidden="true"><path d="M3 6l6-3 6 3 6-3v15l-6 3-6-3-6 3z M9 3v15 M15 6v15" fill="none" stroke="currentColor" stroke-width="2" stroke-linejoin="round"/></svg>':"−";
  el("miniCollapse").setAttribute("aria-expanded",String(!collapsed));
  el("miniCollapse").setAttribute("aria-label",collapsed?"Desplegar minimapa":"Minimizar minimapa");
};
function setZoom(value){
  zoom=Math.max(1,Math.min(4,value));
  el("zoomCycle").textContent="×"+zoom;
  el("zoomCycle").setAttribute("aria-label","Escala actual ×"+zoom+". Cambiar escala");
  resize();
}
el("zoomCycle").onclick=()=>{setZoom(zoom%4+1);el("zoomCycle").blur();};
el("gear").onclick=()=>{
  el("panel").hidden=!el("panel").hidden;
  el("gear").setAttribute("aria-expanded",String(!el("panel").hidden));el("gear").blur();
};
for(const id of ["settingsHelp","coverHelp"]){
  el(id).onclick=()=>el("helpDialog").showModal();
}
el("closeHelp").onclick=()=>el("helpDialog").close();
el("musicVolume").oninput=e=>{musicVolume=Number(e.target.value)/100;setAudioLevels();};
el("effectsVolume").oninput=e=>{effectsVolume=Number(e.target.value)/100;setAudioLevels();};
for(const id of window.MAP_PICKER_IDS){
  const b=document.createElement("button");b.type="button";
  const name=A.maps[id].name;
  b.setAttribute("aria-label",id+" · "+name);
  const preview=()=>{el("pickerName").textContent=name;};
  b.addEventListener("pointerenter",preview);
  b.addEventListener("focus",preview);
  b.addEventListener("pointerdown",preview);
  b.onclick=()=>{
    el("mapPicker").close();el("panel").hidden=true;
    el("gear").setAttribute("aria-expanded","false");portalTo(id,15,15);
  };
  el("pickerGrid").appendChild(b);
}
function setGodMode(on){
  godMode=on;el("god").checked=on;
  el("mini").classList.toggle("god",on);
  if(on){playerInv=0;knockTime=0;for(const a of actors)a.aggro=0;}
  if(!on&&!stand(x,y)){
    const p=locate(x,y);
    if(p){const dest=targetPosition(p.id,Math.floor(p.lx/32),Math.floor(p.ly/32));if(dest){x=dest.x;y=dest.y;}}
  }
  lastMapId=null;
}
el("god").onchange=e=>setGodMode(e.target.checked);
el("openPicker").onclick=()=>{
  el("pickerName").textContent=A.maps[scene].name;
  el("mapPicker").showModal();
};
el("closePicker").onclick=()=>el("mapPicker").close();
mini.addEventListener("pointerdown",e=>{
  if(!godMode)return;
  const p=locate(x,y);if(!p)return;
  const r=mini.getBoundingClientRect();
 const tx=Math.max(0,Math.min(30,Math.floor((e.clientX-r.left)/r.width*31)));
 const ty=Math.max(0,Math.min(30,Math.floor((e.clientY-r.top)/r.height*31)));
  portalTo(p.id,tx,ty);e.preventDefault();e.stopPropagation();
});
async function enterFullscreen(){
  try{
    if(document.fullscreenElement||document.webkitFullscreenElement)return;
    if(document.documentElement.requestFullscreen)await document.documentElement.requestFullscreen();
    else if(document.documentElement.webkitRequestFullscreen)await document.documentElement.webkitRequestFullscreen();
  }catch(e){console.warn("Pantalla completa no disponible",e);}
}
async function fullscreen(){
  try{
    if(document.fullscreenElement)await document.exitFullscreen();
    else if(document.webkitFullscreenElement&&document.webkitExitFullscreen)document.webkitExitFullscreen();
    else await enterFullscreen();
  }catch(e){console.warn(e);}
}
el("fullscreen").onclick=()=>{fullscreen();el("fullscreen").blur();};
el("coverFullscreen").onclick=()=>{fullscreen();el("coverFullscreen").blur();};
document.addEventListener("fullscreenchange",resize);

function toggleMap(){
  showMap=!showMap;el("mini").hidden=!showMap;el("mapToggle").setAttribute("aria-pressed",String(showMap));
}
el("mapToggle").onclick=()=>{toggleMap();el("mapToggle").blur();};
el("musicToggle").onclick=()=>{
  el("musicToggle").setAttribute("aria-pressed",String(toggleMusic()));el("musicToggle").blur();
};
el("reset").onclick=()=>{if(playing){el("panel").hidden=true;el("gear").setAttribute("aria-expanded","false");requestReset();}el("reset").blur();};
const used=new Set(["KeyW","KeyA","KeyS","KeyD","ArrowUp","ArrowDown","ArrowLeft","ArrowRight",
  "KeyR","KeyF","KeyM","Escape","F3","Space","ControlLeft","ControlRight","ShiftLeft","ShiftRight","Digit1","Digit2","Digit3","Digit4"]);
addEventListener("keydown",e=>{
  if(el("helpDialog").open||el("mapPicker").open)return;
  if(!playing||e.target instanceof HTMLSelectElement||e.target instanceof HTMLButtonElement)return;
  if(!used.has(e.code)||e.altKey||e.metaKey||(e.ctrlKey&&!["ControlLeft","ControlRight","Space"].includes(e.code)))return;
  e.preventDefault();keys.add(e.code);
  if(e.repeat)return;
  if(e.code==="KeyR"&&!e.repeat)requestReset();
  if(e.code==="Escape"){el("panel").hidden=true;el("gear").setAttribute("aria-expanded","false");}
  if(e.code==="KeyF")fullscreen();
  if(e.code==="KeyM")toggleMap();
  if(e.code==="F3"&&!e.repeat){debug=!debug;combatLegend.hidden=!debug;}
 if(/^Digit[1-4]$/.test(e.code))setZoom(Number(e.code.slice(-1)));
});
addEventListener("keyup",e=>keys.delete(e.code));
const touches=new Map();
function touchRunning(){
  if(stickId===null)return false;
  for(const [id,touch] of touches){
    if(id!==stickId&&!touch.moved&&performance.now()-touch.time>=300)return true;
  }
  return false;
}
function hideStick(){
  stickId=null;stickDX=0;stickDY=0;el("stick").hidden=true;
}
addEventListener("blur",()=>{keys.clear();touches.clear();hideStick();});
const stage=el("stage");
function preventGameGesture(event){
  if(playing&&event.cancelable)event.preventDefault();
}
stage.addEventListener("touchstart",preventGameGesture,{passive:false});
stage.addEventListener("touchmove",preventGameGesture,{passive:false});
stage.addEventListener("contextmenu",preventGameGesture);
stage.addEventListener("selectstart",preventGameGesture);
stage.addEventListener("dragstart",preventGameGesture);
stage.addEventListener("pointerdown",e=>{
  if(!playing)return;
  if(e.pointerType==="mouse"){if(e.button===0)attackQueued=true;return;}
  touches.set(e.pointerId,{x:e.clientX,y:e.clientY,time:performance.now(),moved:false,lower:e.clientY>=innerHeight*.5});
  stage.setPointerCapture(e.pointerId);
});
stage.addEventListener("pointermove",e=>{
  const touch=touches.get(e.pointerId);if(!touch)return;
  const dx=e.clientX-touch.x,dy=e.clientY-touch.y,dist=Math.hypot(dx,dy);
  if(dist>9)touch.moved=true;
  if(stickId===null&&touch.lower&&touch.moved){
    stickId=e.pointerId;
    const stick=el("stick");stick.style.left=touch.x+"px";stick.style.top=touch.y+"px";stick.hidden=false;
  }
  if(stickId!==e.pointerId)return;
  const len=Math.min(32,dist),ux=dist?dx/dist:0,uy=dist?dy/dist:0;
  stickDX=dist>=8?ux:0;
  stickDY=dist>=8?uy:0;
  el("knob").style.transform="translate("+ux*len+"px,"+uy*len+"px)";
});
function endTouch(e){
  const touch=touches.get(e.pointerId);if(!touch)return;
  touches.delete(e.pointerId);
  if(e.type==="pointerup"&&!touch.moved&&performance.now()-touch.time<300)attackQueued=true;
  if(e.pointerId===stickId)hideStick();
}
for(const event of ["pointerup","pointercancel","lostpointercapture"])stage.addEventListener(event,endTouch);
el("play").onclick=()=>{
  enterFullscreen();
  startAudio();
  playing=true;el("cover").hidden=true;reset();last=0;el("play").blur();
};
const initialMaps=[229];
Promise.all([
  ...initialMaps.map(ensureMap),
  load("assets/link-custom.png"),
  load("assets/link-shadow.png"),
  load("assets/enemy-directions.png"),
  load("assets/chuchu-directions.png"),
  load("assets/npc-death.png"),load("assets/player-directions.png"),load("assets/octorok-rock.png")
]).then(result=>{
  playerImage=result[initialMaps.length];playerShadow=result[initialMaps.length+1];
  enemyImages[1]=result[initialMaps.length+2];enemyImages[2]=result[initialMaps.length+3];
  deathImage=result[initialMaps.length+4];legacyAttackImage=result[initialMaps.length+5];
  rockImage=result[initialMaps.length+6];
  const [ox,oy]=origin(229,229),p=nearestFree(229,ox+368,oy+428);
  [spawnX,spawnY]=p||[ox+496,oy+496];
  el("play").disabled=false;el("play").textContent="Jugar";
  el("info").textContent=A.maps[229].name;
  requestAnimationFrame(frame);
}).catch(err=>{el("play").textContent="Error al cargar";el("info").textContent=err.message;});
