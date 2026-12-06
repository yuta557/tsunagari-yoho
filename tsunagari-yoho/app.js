'use strict';
{
/* ---------- 小さな道具 ---------- */
const $=s=>document.querySelector(s);
const esc=v=>String(v).replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const fmt=m=>{m=((Math.round(m)%1440)+1440)%1440;return Math.floor(m/60)+':'+String(m%60).padStart(2,'0')};
const fmt2=m=>{m=((Math.round(m)%1440)+1440)%1440;return String(Math.floor(m/60)).padStart(2,'0')+':'+String(m%60).padStart(2,'0')};
const toM=v=>{const [h,mi]=(v||'0:0').split(':').map(Number);return h*60+mi};
const durTxt=min=>min<0.9?`約${Math.max(10,Math.round(min*6)*10)}秒`:`約${Math.round(min)}分`;
const distTxt=m=>m<1000?`${Math.max(10,Math.round(m/10)*10)} m`:`${(m/1000).toFixed(1)} km`;
const sleep=ms=>new Promise(r=>setTimeout(r,ms));
const dist=(a,b)=>{const kx=Math.cos((a[0]+b[0])/2*Math.PI/180)*111320;return Math.hypot((a[1]-b[1])*kx,(a[0]-b[0])*110540)};
const bearing=(a,b)=>Math.atan2((b[1]-a[1])*Math.cos(a[0]*Math.PI/180),b[0]-a[0])*180/Math.PI;
const clockNow=()=>{const n=new Date();return n.getHours()*60+n.getMinutes()+n.getSeconds()/60};
const today=()=>{const n=new Date();return`${n.getFullYear()}-${n.getMonth()+1}-${n.getDate()}`};
const LV={ok:'安定',warn:'不安定',bad:'止まりそう',na:'測定データなし'};
const MC={ok:'#2fb37f',warn:'#f5a531',bad:'#e8502f',na:'#9aa8ba',acc:'#1b74dc',ink:'#12305c'};
const rname=i=>'ルート'+'ABCDEFGH'[i];
// 所要時間の直し。道順サービス（OSRM）の時間は、一般道が速すぎ（信号や交差点をほとんど数えない）、高速道路が遅すぎる。
// Googleマップの「渋滞なし」の時間と8本の道（宇治→奈良、宇治→神戸、品川→横浜、京都→大津、大阪→堺、名古屋→豊田、倉敷→藤沢など）でくらべ、
// 「一般道は時速32kmを上限にする」「高速道路・自動車専用道路は時間を0.85倍にする」と、ずれが平均1割ほどに収まった（2026年12月4日に確認）。今の渋滞は入らない
const GEN_CAP=32,EXP_F=.85;
const isExpress=s=>/高速|自動車道/.test(s.name)||/^[EC]\d+[A-Z]?$/.test(s.ref)||(/バイパス|道路$|新道$|ハイウェイ/.test(s.name)&&!/^(国道|県道|府道|都道|道道|市道)/.test(s.name));
// 電波の棒：安定は4本、不安定は3本、止まりそうは1本
const bars=l=>`<span class="bars ${l}" aria-hidden="true">${[1,2,3,4].map(k=>`<i${k<=({ok:4,warn:3,bad:1}[l]||0)?' class="on"':''}></i>`).join('')}</span>`;

/* ---------- 保存しておく予定 ---------- */
function defaults(){
const now=Math.floor(clockNow());let dep=Math.ceil((now+5)/5)*5;
if(dep>21*60||dep<5*60)dep=620;
return{day:today(),from:'品川駅',to:'横浜駅',fromLL:null,depart:dep,deadline:dep+90,dlSet:false,tunnel:'std',toll:true,voice:false,
meetings:[{n:'A社との商談',s:dep+10,e:dep+40,pr:'高',imp:true},{n:'チームの確認',s:dep+45,e:dep+55,pr:'中',imp:false}]};
}
let st;
try{st=JSON.parse(localStorage.getItem('tsunagari-nav-v1'))}catch(e){}
if(!st||!Array.isArray(st.meetings))st=defaults();
if(st.day!==today()){const d=defaults();Object.assign(st,{day:d.day,depart:d.depart,deadline:d.deadline,dlSet:false,meetings:d.meetings})}
delete st.allow;
// 会議の優先順位（高・中・低）。前の「重要」の印は「高」として引きつぐ。imp は「高」かどうか（道順探しでも使う）
for(const m of st.meetings){if(!m.pr)m.pr=m.imp?'高':'中';m.imp=m.pr==='高'}
const PW={高:3,中:1,低:.4},prk=m=>m.pr==='高'?2:m.pr==='低'?0:1,prTag=m=>`<em class="pr p${prk(m)}">優先 ${m.pr||'中'}</em>`;
const save=()=>{try{localStorage.setItem('tsunagari-nav-v1',JSON.stringify(st))}catch(e){}};

let routes=[],all=[],Tfast=0,sel=0,meta=null,gen=0,userPicked=false,dest=null,calOut=null,hot=null,labels=[],scr=null,hitLine=null;
const TUNZOOM=13;   // トンネルの点線は、地図をここまで拡大したときだけ（引いた地図では、ただの切れ目に見えるので実線にする）
const shardCache={},shardWait={},geoCache={},estCache=new Map();
let shardSet=null;
const nav={on:false,sim:false,watch:null,timer:null,lock:null,i:0,tp:0,d:0,off:0,lastRe:0,lastAlt:0,follow:true,simT:0,speed:12,tick:0,alt:null,pos:null,show:null,brg:0,acc:0,busy:false,done:false,alerted:new Set(),spoken:new Set()};
const clock=()=>nav.sim?st.depart+nav.simT/60:clockNow();

/* ---------- 地図 ---------- */
const map=L.map('map',{zoomControl:false,attributionControl:false}).setView([35.55,139.68],11);
L.control.zoom({position:'bottomright'}).addTo(map);
L.control.attribution({position:'bottomleft',prefix:false}).addTo(map);
const GSI='<a href="https://maps.gsi.go.jp/development/ichiran.html">地理院タイル</a>',OSMC=' / 道順 © <a href="https://www.openstreetmap.org/copyright">OpenStreetMap</a> contributors';
const bases={std:L.tileLayer('https://cyberjapandata.gsi.go.jp/xyz/pale/{z}/{x}/{y}.png',{maxZoom:19,maxNativeZoom:18,attribution:GSI+OSMC}),
photo:L.tileLayer('https://cyberjapandata.gsi.go.jp/xyz/seamlessphoto/{z}/{x}/{y}.jpg',{maxZoom:19,maxNativeZoom:18,attribution:GSI+'（全国最新写真）'+OSMC})};
// Googleの地図が使えるときは Google（地図／航空写真）、使えない・1日の上限を超えたときは地理院地図。
// Googleの道順や場所の候補は Googleの地図の上でしか見せられない決まりなので、Googleの地図が出ているときだけ使う（TsGoogle.active）
const GG=window.TsGoogle||{active:false,loadMaps:async()=>false,layer:async()=>null,routes:async()=>null,times:async()=>null,suggest:async()=>null,placeLL:async()=>null,legs:async()=>null,can:()=>false};
const gLayers={};let gTried=null,baseSeq=0;
async function setBase(k){
if(!bases[k])k='std';
const my=++baseSeq;st.base=k;
$('#baseMap').setAttribute('aria-pressed',k==='std');$('#basePhoto').setAttribute('aria-pressed',k==='photo');
if(!gTried)gTried=GG.loadMaps().then(ok=>{GG.active=ok;return ok});
const ok=await gTried;if(my!==baseSeq)return;
const t=k==='photo'?'hybrid':'roadmap';
if(ok&&!gLayers[t])gLayers[t]=await GG.layer(t,OSMC.replace(/^ \/ /,''));
if(my!==baseSeq)return;
for(const b in bases)map.removeLayer(bases[b]);for(const g in gLayers)if(gLayers[g])map.removeLayer(gLayers[g]);
if(ok&&gLayers[t]){gLayers[t].addTo(map);GG.active=true}
else{GG.active=false;bases[k].addTo(map)}
$('#map').classList.toggle('gmap',!!(ok&&gLayers[t]));   // Googleのロゴと重ならないように、出典の表示をずらす
}
window.__tsOnGoogleFail=()=>{gTried=Promise.resolve(false);GG.active=false;setBase(st.base)};
setBase(st.base);
if(window.ResizeObserver)new ResizeObserver(()=>map.invalidateSize({pan:false})).observe($('#map'));
let labT=0;
// 拡大・縮小のたびに色分けを描き直す。描き直した線が上に来てしまうので、押すための線と印（出発・会議の点）を上に戻す
map.on('zoomend',()=>{if(!routes.length)return;drawSegs();sizeMarks();if(hitLine&&map.hasLayer(hitLine))hitLine.bringToFront();mtLayer.eachLayer(l=>{if(l.bringToFront)l.bringToFront()})});
map.on('zoomend viewreset',()=>{scr=null});
map.on('zoomend moveend',()=>{if(nav.on)return;clearTimeout(labT);labT=setTimeout(placeLabels,60)});
const routeLayer=L.layerGroup().addTo(map),segLayer=L.layerGroup().addTo(map),mtLayer=L.layerGroup().addTo(map),carLayer=L.layerGroup().addTo(map);
map.on('dragstart',()=>{if(nav.on)nav.follow=false});
const status=(t,err)=>{const s=$('#status');s.textContent=t;s.className='status'+(err?' err':'');s.dataset.done=''};

/* ---------- 外部データの取得 ---------- */
const getPos=()=>new Promise((res,rej)=>{
if(!navigator.geolocation||!window.isSecureContext)return rej(new Error('このページでは位置情報を使えません（httpsのページで開いてください）。'));
navigator.geolocation.getCurrentPosition(p=>res([p.coords.latitude,p.coords.longitude]),e=>rej(new Error(e.code===1?'位置情報の利用が許可されていません。ブラウザの設定で許可してください。':'現在地を取得できませんでした。')),{enableHighAccuracy:true,timeout:15000,maximumAge:5000});
});
// Googleで探した場所の名前（前に使った場所でも、Google以外で探したものは、Googleがあるときに探し直す）
const gSure=new Set();
async function geocode(q){
if(geoCache[q]&&(gSure.has(q)||!GG.active))return geoCache[q];
if(gTried)await gTried;
if(GG.active&&GG.can&&GG.can('places')){
try{const sg=await GG.suggest(q,null);const it=sg&&sg.find(x=>x.pid);const ll=it&&await GG.placeLL(it.pid);
if(ll){gSure.add(q);remember(q,ll,'',true);return geoCache[q]=ll}}catch(e){}
}
if(geoCache[q])return geoCache[q];
let ll=null;
try{const r=await fetch('https://nominatim.openstreetmap.org/search?format=jsonv2&limit=1&countrycodes=jp&accept-language=ja&q='+encodeURIComponent(q));
if(r.ok){const j=await r.json();if(j.length)ll=[+j[0].lat,+j[0].lon]}}catch(e){}
if(!ll){try{const r=await fetch('https://msearch.gsi.go.jp/address-search/AddressSearch?q='+encodeURIComponent(q));
if(r.ok){const j=await r.json(),best=rankPlaces(q,j)[0],f=j[0];   // 候補と同じ並べ方で、いちばん合うもの（名前がぴったりの駅・市区町村・施設）を選ぶ
if(best)ll=best.ll;else if(f&&f.geometry)ll=[f.geometry.coordinates[1],f.geometry.coordinates[0]]}}catch(e){}}
if(!ll)throw new Error(`「${q}」が見つかりませんでした。駅名や住所で入れてみてください。`);
return geoCache[q]=ll;
}
async function osrm(pts,alts,bearings){
// bearings：通過点ごとの進む向き（度）。向きを伝えると、反対車線や別の道に引っぱられない
const noToll=st.toll===false;
const u0=`https://router.project-osrm.org/route/v1/driving/${pts.map(p=>p[1].toFixed(6)+','+p[0].toFixed(6)).join(';')}?alternatives=${alts}&overview=full&geometries=geojson&annotations=duration,distance&steps=true&continue_straight=true`+(bearings?'&bearings='+bearings.map(b=>b==null?'':b+',40').join(';'):'');
// 有料道路を使わないときは exclude=toll を付ける。受け付けられなかったら、付けずにもう一度聞く
const tries=noToll?[u0+'&exclude=toll',u0]:[u0];
let j=null;
for(const u of tries){
// 公開サーバーは混むと断ってくることがあるので、だめなら少し待って1回だけやり直す
let r=null;
for(let k=0;k<2;k++){try{r=await fetch(u)}catch(e){r=null}if(r&&(r.ok||r.status===400))break;if(!k)await sleep(2500)}
if(!r)throw new Error('道順のサービスにつながりませんでした。少し待ってからもう一度試してください。');
if(!r.ok&&r.status!==400)throw new Error('道順を取得できませんでした。少し待ってからもう一度試してください。');
j=await r.json();
if(j.code==='Ok'&&j.routes&&j.routes.length)break;
}
if(!j||j.code!=='Ok'||!j.routes||!j.routes.length)throw new Error('車で行ける道順が見つかりませんでした。');
return j.routes;
}
async function tunnelsNear(rs){
const gap=Math.max(100,Math.max(...rs.map(R=>R.distance))/300),seen=new Set(),pts=[];
for(const R of rs){
const C=R.geometry.coordinates;let acc=gap;
for(let i=0;i<C.length;i++){
if(i)acc+=dist([C[i][1],C[i][0]],[C[i-1][1],C[i-1][0]]);
if(acc>=gap||i===C.length-1){acc=0;const k=cell([C[i][1],C[i][0]],gap*.25).join(',');if(seen.has(k))continue;seen.add(k);pts.push(C[i][1].toFixed(5)+','+C[i][0].toFixed(5))}
}
}
const q=`[out:json][timeout:40];way(around:${Math.round(Math.max(60,gap*.6))},${pts.join(',')})["tunnel"="yes"]["highway"];out tags geom;`;
for(const ep of['https://overpass-api.de/api/interpreter','https://overpass.private.coffee/api/interpreter']){
try{
const opt={method:'POST',body:'data='+encodeURIComponent(q),headers:{'Content-Type':'application/x-www-form-urlencoded'}};
if(window.AbortSignal&&AbortSignal.timeout)opt.signal=AbortSignal.timeout(20000);
const r=await fetch(ep,opt);if(!r.ok)continue;
const j=await r.json();
return j.elements.filter(e=>e.geometry&&e.geometry.length>1).map(e=>{const t=e.tags||{};return{name:(t.name||t['tunnel:name']||'').split(';')[0],mw:/^motorway/.test(t.highway||'')||t.motorroad==='yes',pts:e.geometry.map(g=>[g.lat,g.lon])}});
}catch(e){}
}
return null;
}
// トンネルの位置：大きな道の地図があればそこから、無ければ外部サービス（Overpass）から調べる
async function findTunnels(As){
if(router&&await router.init()&&(router.stats().index.v||1)>=2){try{return await router.tunnels(As.map(A=>A.P.map(p=>p.ll)))}catch(e){}}
return tunnelsNear(As.map(A=>A.R));
}
async function loadMeta(){
try{const r=await fetch('data/meta.json',{cache:'no-cache'});meta=r.ok?await r.json():null}catch(e){meta=null}
shardSet=meta&&Array.isArray(meta.shard_keys)?new Set(meta.shard_keys):null;
const n=$('#ooklaNote');
if(!meta||!meta.quarter)n.textContent+='　※このサイトにはまだ実測データが入っていません。';
else{const qs=(meta.quarters&&meta.quarters.length?meta.quarters:[meta.quarter]).slice().sort(),[y1,m1]=qs[0].split('-').map(Number),[y2,m2]=qs[qs.length-1].split('-').map(Number);n.textContent+=`　いま使っているのは${y1}年${m1}月〜${y2}年${m2+2}月のデータです。`}
}
function shard(k){
if(!meta||!meta.quarter)return Promise.resolve(null);
if(shardSet&&!shardSet.has(k)&&!shardWait[k])shardWait[k]=Promise.resolve(shardCache[k]={});
if(!shardWait[k])shardWait[k]=fetch(`data/tiles/${k}.json`).then(r=>r.ok?r.json():{}).catch(()=>({})).then(j=>(shardCache[k]=j));
return shardWait[k];
}
const tileXY=(lat,lon,z=16)=>{const n=2**z,r=lat*Math.PI/180;return[Math.floor((lon+180)/360*n),Math.floor((1-Math.log(Math.tan(r)+1/Math.cos(r))/Math.PI)/2*n)]};

const tileAt=(x,y)=>{const sh=shardCache[(x>>6)+'_'+(y>>6)];return(sh&&sh[x+','+y])||null};
// 実測のないマスは、となり（1マス）→その外側（2マス）の実測を、測定回数で重み付けして平均する
// マスの値の決め方。
// Ooklaのデータは、マスの約7割が測定4回以下（約4割は1回だけ）。1回の外れた測定（遅延600ミリ秒など）で、何もない住宅地が「止まりそう」になっていた。
// そこで、測定の少ないマスほど、まわり（となりの8マスと、その外側の16マス）の実測に寄せて判断する。
//   値 =（自分の測定回数×自分の値 ＋ K×まわりの値）÷（自分の測定回数＋K）　K は測定4回ぶん（まわりの実測がそれより少なければ、その分だけ）
//   平均は「かけ算の平均」（対数の平均）にして、極端な1回に引きずられにくくする
// 自分とまわりを合わせても測定3回ぶんに満たないマスは、根拠がうすいので「止まりそう」にはせず「不安定」までにする（配列の6番目が true）
const LN=v=>Math.log(Math.max(v,1));
function around(x,y){
const o={W:0,S:[0,0,0],W1:0,S1:[0,0,0]};
for(const r of[1,2])for(let dx=-r;dx<=r;dx++)for(let dy=-r;dy<=r;dy++){
if(Math.max(Math.abs(dx),Math.abs(dy))!==r)continue;
const t=tileAt(x+dx,y+dy);if(!t)continue;
const w=Math.min(t[3],20)*(r===1?1:.5);
o.W+=w;for(let i=0;i<3;i++)o.S[i]+=w*LN(t[i]);
if(r===1){o.W1+=w;for(let i=0;i<3;i++)o.S1[i]+=w*LN(t[i])}
}
return o;
}
// 実測のあるマス：まわりとならした値。[下り,上り,遅延,測定回数,0,根拠がうすいか]
function measured(x,y){
const t=tileAt(x,y);if(!t)return null;
const k='m'+x+','+y;if(estCache.has(k))return estCache.get(k);
const a=around(x,y),n0=Math.min(t[3],20),K=Math.min(4,a.W),out=[0,1,2].map(i=>Math.round(Math.exp((n0*LN(t[i])+(a.W?K*a.S[i]/a.W:0))/(n0+K))));
out.push(t[3],0,n0+a.W<3);
estCache.set(k,out);return out;
}
// 実測のないマス：となりの実測から推定する。となりに無ければ、その外側から。[下り,上り,遅延,まわりの測定の重み,どの輪か,根拠がうすいか]
function estimate(x,y){
const k=x+','+y;if(estCache.has(k))return estCache.get(k);
const a=around(x,y);let out=null;
if(a.W1>0)out=[...a.S1.map(v=>Math.round(Math.exp(v/a.W1))),a.W1,1,a.W1<3];
else if(a.W>0)out=[...a.S.map(v=>Math.round(Math.exp(v/a.W))),a.W,2,a.W<3];
estCache.set(k,out);return out;
}

/* ---------- ルートを調べて色分けする ---------- */
const DIR={uturn:'Uターンします','sharp right':'右に大きく曲がります',right:'右に曲がります','slight right':'斜め右に進みます',straight:'まっすぐ進みます','slight left':'斜め左に進みます',left:'左に曲がります','sharp left':'左に大きく曲がります'};
const ANG={straight:0,'slight right':40,right:90,'sharp right':135,uturn:180,'sharp left':-135,left:-90,'slight left':-40};
const sideOf=m=>/right/.test(m)?'右':/left/.test(m)?'左':'';
function instr(type,mod){
const sd=sideOf(mod);
switch(type){
case'depart':return'出発します';
case'arrive':return'目的地に到着します';
case'merge':return'合流します';
case'on ramp':return(sd?sd+'側の':'')+'入口に入ります';
case'off ramp':return(sd?sd+'側の':'')+'出口に進みます';
case'fork':return sd?`分かれ道を${sd}に進みます`:'分かれ道をまっすぐ進みます';
case'roundabout':case'rotary':return'ロータリーに入ります';
case'exit roundabout':case'exit rotary':return'ロータリーを出ます';
case'new name':case'continue':case'notification':return mod==='straight'?'道なりに進みます':(DIR[mod]||'道なりに進みます');
default:return DIR[mod]||'道なりに進みます';
}
}
const lvl=r=>r==null?'na':r>=.4?'bad':r>=.2?'warn':'ok';
const riskOf=s=>{const r=(s[2]>=150?.45:s[2]>=100?.3:s[2]>=60?.15:.05)+(s[0]<3000?.2:0)+(s[1]<3000?.2:0);return s[5]&&r>=.4?.39:r};   // 根拠のうすいマスは「止まりそう」にしない
// 道順を自分で探すときに使う：その場所の通信の見立て（実測が無ければ近くからの推定）
function levelAt(lat,lon){const [x,y]=tileXY(lat,lon),s=measured(x,y)||estimate(x,y);return s?lvl(riskOf(s)):'na'}
function shardKeysAt(lat,lon){const [x,y]=tileXY(lat,lon),o=[];for(const dx of[-2,2])for(const dy of[-2,2]){const k=((x+dx)>>6)+'_'+((y+dy)>>6);if(!o.includes(k))o.push(k)}return o}
const router=window.TsRouter?TsRouter.create({base:'data/roads/',fetchJson:u=>fetch(u).then(r=>r.ok?r.json():null),shardKeys:shardKeysAt,loadShards:ks=>Promise.all(ks.map(shard)),levelAt}):null;
function classify(A){
const rule=st.tunnel,P=A.P;
for(const p of P){
let r=null,why='測定データなし';
const src=p.tile||p.est;
if(src){
const [dn,up,lat]=src,w=[];
r=riskOf(src);
if(lat>=100)w.push('遅延が大きい');
if(dn<3000)w.push('下りが遅い');
if(up<3000)w.push('上りが遅い');
if(src[5]&&w.length)w.push('測定が少ない');
why=w.join('・');
}
if(p.tun&&rule!=='off'){const tr=(rule==='strict'||!p.tun.mw)?.6:.3;if(r==null||tr>r){r=tr;why=p.tun.name}}
p.r=r;p.why=why;p.l=lvl(r);p.tn=!!(p.tun&&why===p.tun.name);p.es=!p.tile&&!!p.est&&!p.tn;
}
if(rule==='off')return;
for(let i=0;i<P.length;i++){
const p=P[i];if(!p.tun)continue;
for(const dir of[-1,1])for(let j=i+dir;j>=0&&j<P.length&&Math.abs(P[j].t-p.t)<15;j+=dir){
const q=P[j];if(q.tun)break;
if((q.r??-1)<p.r){q.r=p.r;q.l=p.l;q.why=p.tun.name;q.tn=true;q.es=false}
}
}
}
async function analyse(R){
const C=R.geometry.coordinates.map(c=>[c[1],c[0]]),t=[0],d=[0],legs=R.legs;
for(const leg of legs){const an=leg.annotation;for(let i=0;i<an.duration.length;i++){t.push(t[t.length-1]+an.duration[i]);d.push(d[d.length-1]+an.distance[i])}}
while(t.length<C.length){t.push(t[t.length-1]);d.push(d[d.length-1])}
const xy=C.map(ll=>tileXY(ll[0],ll[1])),need=new Set();
for(const [x,y] of xy)for(const dx of[-2,2])for(const dy of[-2,2])need.add(((x+dx)>>6)+'_'+((y+dy)>>6));
await Promise.all([...need].map(shard));
const P=C.map((ll,i)=>{const [x,y]=xy[i],tile=measured(x,y),est=tile?null:estimate(x,y);return{ll,t:t[i],d:d[i],tile,est,tun:null}});
const steps=[];let gi=0;
for(let k=0;k<legs.length;k++)for(const s of legs[k].steps){
if((k>0&&s.maneuver.type==='depart')||(k<legs.length-1&&s.maneuver.type==='arrive'))continue;
const loc=s.maneuver.location;let best=gi,bd=1e9;
for(let j=gi;j<C.length;j++){const dd=Math.abs(C[j][0]-loc[1])+Math.abs(C[j][1]-loc[0]);if(dd<bd){bd=dd;best=j;if(dd<2e-6)break}}
gi=best;
const mod=s.maneuver.modifier||'straight';
steps.push({i:best,d:d[best],type:s.maneuver.type,mod,name:(s.name||'').split(';')[0].trim(),ref:(s.ref||'').split(';')[0].trim(),text:instr(s.maneuver.type,mod)});
}
let narrow=0;
for(let i=1;i<t.length&&i<C.length;i++){const dd=d[i]-d[i-1],dt=t[i]-t[i-1];if(dt>0&&dd/dt*3.6<28)narrow+=dd}
// 時間を直す：区間ごとに、高速道路なら0.85倍、一般道なら時速32kmを上限にして積み直す（名前のない区間は、直前の道と同じ種類とみなす）
if(!R.google){const tc=[0];let si=0,carry=false;
for(let i=1;i<C.length;i++){
while(si<steps.length-1&&steps[si+1].d<=d[i-1]+1)si++;
const s=steps[si]||{name:'',ref:''};let ex=isExpress(s);if(!(s.name||s.ref))ex=carry;else carry=ex;
const dt=t[i]-t[i-1],dd=d[i]-d[i-1];
tc.push(tc[i-1]+(dt<=0?0:ex?dt*EXP_F:Math.max(dt,dd/(GEN_CAP/3.6))));
}
for(let i=0;i<tc.length;i++){t[i]=tc[i]*gFactor;P[i].t=t[i]}}
const by=new Map(),D=d[d.length-1];
steps.forEach((s,k)=>{const nm=s.name||(/^[A-Z]+\d+$/.test(s.ref)?s.ref:'');if(!nm)return;by.set(nm,(by.get(nm)||0)+(k<steps.length-1?steps[k+1].d:D)-s.d)});
const roads=[...by].filter(r=>r[1]>=D*.08).sort((x,y)=>y[1]-x[1]).slice(0,2).map(r=>r[0]);
const A={R,P,steps,roads,narrow,T:t[t.length-1],D};
classify(A);
return A;
}
function applyTunnels(As,tuns){
const g=new Map();
tuns.forEach((tn,w)=>tn.pts.forEach((p,k)=>{const key=Math.round(p[0]*1e5)+','+Math.round(p[1]*1e5);if(!g.has(key))g.set(key,[]);g.get(key).push([w,k,p])}));
const hits=ll=>{const a=Math.round(ll[0]*1e5),b=Math.round(ll[1]*1e5),out=[];for(let i=-1;i<=1;i++)for(let j=-1;j<=1;j++){const c=g.get((a+i)+','+(b+j));if(c)for(const h of c)if(dist(h[2],ll)<3)out.push(h)}return out};
for(const A of As){
const P=A.P,H=P.map(p=>hits(p.ll));
for(const p of P)p.tun=null;
for(let i=0;i<P.length-1;i++){
let w=-1;
for(const h of H[i]){for(const h2 of H[i+1])if(h[0]===h2[0]&&h[1]!==h2[1]&&Math.abs(h[1]-h2[1])<=2){w=h[0];break}if(w>=0)break}
if(w>=0)P[i].tun=tuns[w];
}
for(let i=0;i<P.length;i++){
if(!P[i].tun)continue;
let j=i;while(j+1<P.length&&P[j+1].tun)j++;
const run=P.slice(i,j+1),len=P[Math.min(j+1,P.length-1)].d-P[i].d;
const info=len<100?null:{name:run.map(p=>p.tun.name).find(n=>n)||'トンネル',mw:run.some(p=>p.tun.mw),len};
for(const p of run)p.tun=info;
i=j;
}
classify(A);
}
}
const tunnelRuns=A=>A.P.reduce((n,p,i)=>n+(p.tun&&!(i&&A.P[i-1].tun)?1:0),0);

/* ---------- 予報 ---------- */
function events(A,tp,ck,sc){sc=sc||1;
const P=A.P,ev=[];let i=0;
while(i<P.length-1&&P[i+1].t<=tp)i++;
for(;i<P.length;i++){
const p=P[i],c=Math.max(ck,ck+(p.t-tp)/60*sc),last=ev[ev.length-1];
if(last&&last.l===p.l&&last.why===p.why){last.b=c;last.n++;last.ne+=p.es?1:0}
else{if(last)last.b=c;ev.push({l:p.l,why:p.why,tn:!!p.tn,a:c,b:c,i,n:1,ne:p.es?1:0})}
}
return ev;
}
function conflicts(ev){
const out=[];
st.meetings.forEach(mt=>ev.forEach(e=>{if(e.l!=='warn'&&e.l!=='bad')return;const a=Math.max(e.a,mt.s),b=Math.min(e.b,mt.e);if(b>a)out.push({mt,ev:e,a,b})}));
return out.sort((x,y)=>x.a-y.a);
}
const score=conf=>conf.reduce((s,c)=>s+(c.b-c.a)*(c.ev.l==='bad'?10:2)*(PW[c.mt.pr]||1),0);
// 通信の弱さを「分」で数える。会議中は重く、重要な会議はさらに重くする。データなしは少しだけ数える
function costOf(ev){
let c=0;
for(const e of ev){
const w=e.l==='bad'?1:e.l==='warn'?.3:e.l==='na'?.2:0;if(!w)continue;
let mm=0,mi=0;
for(const mt of st.meetings){const o=Math.min(e.b,mt.e)-Math.max(e.a,mt.s);if(o>0){mm+=o;mi+=o*((PW[mt.pr]||1)-1)/3}}
c+=w*(Math.max(0,e.b-e.a-mm)*.25+mm*10+mi*30);
}
return c;
}
const weakMin=ev=>ev.reduce((s,e)=>s+(e.l==='bad'||e.l==='warn'?e.b-e.a:0),0);
// stall：会議中に「止まりそう」な時間があるか。会議中にまったく止まらない道を、いちばん優先する
// 出発時刻による混雑の違い（Googleで出発を前後にずらして調べた所要時間の比）。調べていない時刻は、前後の値からつなぐ
function tfOf(A,dep){const f=A.tf||gRows;if(!f||f.length<2)return 1;if(dep<=f[0][0])return f[0][1];
for(let k=1;k<f.length;k++)if(dep<=f[k][0]){const [x0,y0]=f[k-1],[x1,y1]=f[k];return y0+(y1-y0)*(dep-x0)/(x1-x0)}return f[f.length-1][1]}
function planOf(A,dep){const sc=tfOf(A,dep),ev=events(A,0,dep,sc),conf=conflicts(ev);return{A,dep,arr:dep+A.T*sc/60,ev,conf,score:score(conf),stall:conf.some(c=>c.ev.l==='bad'&&c.b-c.a>.02)?1:0,cost:costOf(ev)+(A.T-Tfast)/60*.3}}
// p が q よりはっきり良いか：まず「会議中に止まらない」ことで比べ、同じなら点数で比べる（点数の差が3点か1割までなら同じとみなす）
const clearlyBetter=(p,q)=>p.stall!==q.stall?p.stall<q.stall:p.cost<q.cost-Math.max(3,q.cost*.1);
function plan(i,dep){const p=planOf(routes[i],dep);p.i=i;return p}
// おすすめの決め方：会議中にまったく止まらない道が最優先。その中で点数がいちばん小さい道を選ぶ。
// ただし点数の差がごく小さいとき（重要な会議中の「不安定」20秒ぶんまで）は、データの粗さより小さい差なので同じとみなし、いちばん速い道を選ぶ
function bestRoute(dep){
const ps=routes.map((_,i)=>plan(i,dep));if(!ps.length)return 0;
let b=0;ps.forEach((p,i)=>{if(clearlyBetter(p,ps[b]))b=i});          // routes は速い順なので、はっきり良いときだけ遅い道に移る
ps.forEach((p,i)=>{if(i<b&&!clearlyBetter(ps[b],p))b=i});
return b;
}
// 「何時までに着くか」（st.deadline）から、最速の道より何分遅い道まで候補にしてよいかを出す。探すのは最大30分遅い道まで。
// 着きたい時刻をまだ入れていないあいだ（st.dlSet が偽）は、最速の道の到着の15分あと（5分きざみに切り上げ）を仮に入れておく
const MAXEXTRA=30;
const allowMin=()=>Tfast?Math.max(0,Math.min(MAXEXTRA,Math.round(st.deadline-st.depart-Tfast/60))):15;
// 出す候補を選ぶ。最速の道は必ず出す。ほかは、着きたい時刻に間に合う道を速い順に見て、
// それより速い道のどれよりも通信がはっきり良い道だけを残す（遅いのに通信が良くならない道は出さない）
let second=null;   // 次点として足した道
let holding=false; // 調べている途中は、最速の道だけを出す（確かめる前の候補を出して、あとで消すことがないように）
function pickRoutes(keep){
if(!all.length){routes=[];sel=0;return}
Tfast=Math.min(...all.map(A=>A.T));
if(!st.dlSet)st.deadline=Math.ceil((st.depart+Tfast/60+15)/5)*5;
const fast=all.find(A=>A.T===Tfast),al=allowMin();
const cand=!al?[]:all.filter(A=>A!==fast&&(A.T-Tfast)/60<=al+.5).map(A=>planOf(A,st.depart)).sort((x,y)=>x.A.T-y.A.T);
let top=planOf(fast,st.depart);const ok=[fast];
for(const p of cand)if(clearlyBetter(p,top)){ok.push(p.A);top=p}
while(ok.length>6)ok.splice(1,1);
// 会議中に止まらない道は、ほかの道がおすすめになっても必ず出す（時間内でいちばん速いもの）
{const f0=planOf(fast,st.depart);if(f0.stall&&!ok.some(A=>!planOf(A,st.depart).stall)){const c=cand.find(p=>!p.stall);if(c)ok.push(c.A)}}
if(holding){ok.length=0;ok.push(all.find(A=>A.gRoute)||fast)}
// いちばん良い道が最速より20分を超えて遅いときは、+15分までで最速より通信が良くなる道（次点）があれば、それも出す
second=null;
if((ok[ok.length-1].T-Tfast)/60>20){const f0=planOf(fast,st.depart);
const near=cand.filter(p=>!ok.includes(p.A)&&(p.A.T-Tfast)/60<=15&&(p.stall<f0.stall||p.stall===f0.stall&&p.cost<f0.cost-1)).sort((x,y)=>x.stall-y.stall||x.cost-y.cost)[0];
if(near){ok.push(near.A);second=near.A}}
if(keep&&all.includes(keep)&&!ok.includes(keep))ok.push(keep);
routes=ok.sort((x,y)=>x.T-y.T);
sel=keep&&routes.includes(keep)?routes.indexOf(keep):bestRoute(st.depart);
}
const cell=(ll,c)=>[Math.round(ll[0]*110540/c),Math.round(ll[1]*Math.cos(ll[0]*Math.PI/180)*111320/c)];
function gridOf(A,c=120){const s=new Set();for(const p of A.P){const [a,b]=cell(p.ll,c);s.add(a+','+b)}return s}
function overlapWith(A,gs,c=120){let n=0;for(const p of A.P){const [a,b]=cell(p.ll,c);let hit=false;for(let i=-1;i<=1&&!hit;i++)for(let j=-1;j<=1;j++)if(gs.has((a+i)+','+(b+j))){hit=true;break}if(hit)n++}return n/A.P.length}
// 同じ道を行って戻る「寄り道」の長さ（通過点を置いたときに出る不自然な道を見分ける）
function spurLen(A,c=18){const m=new Map();let rev=0;A.P.forEach((p,i)=>{const [a,b]=cell(p.ll,c),k=a+','+b,prev=m.get(k);if(prev==null)m.set(k,p.d);else if(p.d-prev>150)rev+=i?p.d-A.P[i-1].d:0});return rev}
function atDist(A,dm){const P=A.P;let i=0;while(i<P.length-1&&P[i+1].d<dm)i++;return P[i].ll}
function sidePoint(A,dm,m){
const p=atDist(A,dm),a=atDist(A,Math.max(0,dm-A.D*.08)),b=atDist(A,Math.min(A.D,dm+A.D*.08));
const kx=Math.cos(p[0]*Math.PI/180)*111320,ky=110540,vx=(b[1]-a[1])*kx,vy=(b[0]-a[0])*ky,n=Math.hypot(vx,vy)||1;
return[p[0]+(vx/n)*m/ky,p[1]-(vy/n)*m/kx];
}
// 大きな道だけの地図の上で、通信の弱さを重さに入れて道順を自分で探す。重さを5段階に変えて引き直し、候補にする。
// 探した道順は、通過点（大きな道の上の点と進む向き）として道順サービスに渡し、曲がり方の案内と所要時間をもらう。
// 戻り値：加えた候補の数（道の地図がまだ無い・探せなかったときは -1）
const LAMS=[0,.2,.6,2,6];
async function ownRoutes(a,b,id){
if(!router||!(await router.init()))return -1;
status('大きな道の地図を読み込んでいます…');
const [sa,sb]=await Promise.all([router.snap(a),router.snap(b)]);
if(id!==gen)return 0;
if(!sa.length||!sb.length)return -1;
await router.prefetch(sa[0].ll,sb[0].ll);
const F=all.reduce((m,A)=>A.T<m.T?A:m,all[0]),seen=new Set(),paths=[];
const find=async(lam,extra)=>{const p=await router.search(sa,sb,Object.assign({lambda:lam,depart:st.depart,meetings:st.meetings,tunnel:st.tunnel,noFast:st.toll===false},extra));await sleep(0);return p};
status(`通信を重さに入れて道順を探しています（1/${LAMS.length}）…`);
const p0=await find(0);
if(!p0)return -1;
// 何分までの遅れなら候補に残すか。自分の見積もり時間は道順サービスより短めに出るので、少し厳しめに見る
const cap=m=>p0.T+m*60*.85+60,keepIf=p=>{if(p&&p.D>300&&p.T<=cap(30)&&!seen.has(p.key)){seen.add(p.key);paths.push(p)}};
keepIf(p0);
const res=[p0];
for(let k=1;k<LAMS.length;k++){
if(id!==gen)return 0;
status(`通信を重さに入れて道順を探しています（${k+1}/${LAMS.length}）…`);
const p=await find(LAMS[k]);res.push(p);keepIf(p);
}
// 着きたい時刻までの余裕をいっぱいまで使って、通信がいちばん良い道を探す：時間内に収まる中でいちばん強い重みを、二分探索で見つける
if(allowMin()>0){
const lim=cap(allowMin());let hi=-1;
for(let k=1;k<LAMS.length;k++)if(res[k]&&res[k].T>lim){hi=k;break}
if(hi>0){
status('時間内で通信がいちばん良い道を探しています…');
let l=LAMS[hi-1],h=LAMS[hi];
for(let i=0;i<3;i++){if(id!==gen)return 0;const m=l>0?Math.sqrt(l*h):h/4,p=await find(m);if(!p)break;if(p.T<=lim){keepIf(p);l=m}else h=m}
}
}
// 高速道路を使わない道（遠い場所どうしでは時間内に収まらないので、近いときだけ探す）
if(dist(a,b)<120000){if(id!==gen)return 0;status('高速道路を使わない道も探しています…');keepIf(await find(.6,{noFast:true}))}
// 別の通り道：見つけた道に少しずつ重みを足して探し直す（同じ道ばかりにならないように）。通信の重さは中くらいで見る
{const pen=new Map(),bump=p=>{if(p)for(const s of p.segs)pen.set(s.e,(pen.get(s.e)||1)*1.6)};
bump(p0);for(const p of paths)bump(p);
for(let k=0;k<4;k++){if(id!==gen)return 0;status(`別の通り道も探しています（${k+1}/4）…`);const p=await find(LAMS[2],{pen});if(!p)break;keepIf(p);bump(p)}}
if(!paths.length)return -1;
// 見つけた道を、道順サービスに問い合わせる前に、手元の地図だけで点数をつける（会議中に弱い区間を通る長さ＋遅くなるぶん）。
// 問い合わせは1本1秒ほどかかるので、今ある候補より良くなりそうで、互いに似ていない道を3本までにしぼって問い合わせる
const qs=p=>{let sc=0;for(const s of p.segs){const w=s.e.fb*10+s.e.fw*2;if(!w)continue;const a0=st.depart+s.t0/60,b0=st.depart+s.t1/60;
for(const mt of st.meetings){const o=Math.min(b0,mt.e)-Math.max(a0,mt.s);if(o>0)sc+=o*w*(PW[mt.pr]||1)}}return sc+(p.T-p0.T)/60*.3};
const edgesOf=p=>{const m=new Map();for(const s of p.segs)m.set(s.e,(m.get(s.e)||0)+s.s1-s.s0);return m};
const share=(p,q)=>{const m=edgesOf(q);let c=0;for(const s of p.segs)if(m.has(s.e))c+=s.s1-s.s0;return c/Math.max(1,p.D)};
for(const p of paths)p.q=qs(p);
paths.sort((x,y)=>x.q-y.q);
const bestNow=Math.min(...all.map(A=>planOf(A,st.depart).cost));   // 今ある候補（道順サービスの道）のいちばん良い点数。これに勝てそうな道だけ問い合わせる
const chosen=[];for(const p of paths){if(chosen.length>=3)break;if(p.q>=bestNow-.5)continue;if(p===p0&&p.q>=paths[0].q&&chosen.length)continue;if(chosen.every(c=>share(p,c)<.85))chosen.push(p)}
// 選んだ道がどれも15分以上遅いときは、13分以内で今より良くなりそうな道を1本足す（次点の候補）
if(chosen.length&&chosen.every(c=>(c.T-p0.T)/60>13)){const nr=paths.find(p=>!chosen.includes(p)&&(p.T-p0.T)/60<=13&&p.q<bestNow-.3&&chosen.every(c=>share(p,c)<.85));if(nr)chosen.push(nr)}
paths.length=0;paths.push(...chosen);
paths.sort((x,y)=>y.lambda-x.lambda);              // 通信を重く見た道から先に問い合わせる（途中で断られても大事な方が残る）
let added=0;const grids=all.map(A=>gridOf(A));
await sleep(1100);
for(let k=0;k<paths.length;k++){
if(id!==gen)return added;
status(`探した道順の所要時間と案内を取得しています（${k+1}/${paths.length}）…`);
const t0=Date.now(),p=paths[k],vs=router.vias(p);
try{
const R=(await osrm([a,...vs.map(v=>v.ll),b],false,[null,...vs.map(v=>v.b),null]))[0];
// 道順サービスが、探した道順どおりに走ってくれたか（長さがほぼ同じか）を確かめる
if(R.duration<=F.T+31*60&&R.distance<=p.D*1.12+2.5*(p.sa.d+p.sb.d)+400){
const A=await analyse(R);
if(id!==gen)return added;
// 中央分離帯のある道では「少し行って折り返す」動きが本当に要ることがあるので、800mまでは認める
if(spurLen(A)<=800&&!grids.some(g=>overlapWith(A,g)>=.93)){A.own=true;A.lam=p.lambda;A.noFast=p.noFast;all.push(A);grids.push(gridOf(A));added++}
}
}catch(e){}
await sleep(Math.max(150,1050-(Date.now()-t0)));
}
return added;
}
// （大きな道の地図がまだ無いときの予備）道順サービスは「速い道」しか返さないので、最速ルートの横に通過点を置いて、回り道の候補を作る。細い道が増える候補は捨てる
async function detours(a,b,id){
const F=all.reduce((m,A)=>A.T<m.T?A:m,all[0]),L=dist(a,b);
if(L<1500)return 0;
const d1=Math.min(15000,Math.max(800,L*.06)),d2=Math.min(40000,Math.max(2000,L*.14));
const specs=L>150000?[[.5,d2],[.5,-d2],[.33,d1],[.66,-d1]]:[[.5,d1],[.5,-d1],[.5,d2],[.5,-d2],[.3,d1],[.3,-d1],[.7,d1],[.7,-d1]];
const vias=specs.map(([f,m])=>sidePoint(F,F.D*f,m));
const cf=conflicts(events(F,0,st.depart)).sort((x,y)=>(y.ev.l==='bad')-(x.ev.l==='bad')||(y.b-y.a)-(x.b-x.a)).slice(0,2);
for(const c of cf){
const ts=((c.a+c.b)/2-st.depart)*60,P=F.P;let i=0;while(i<P.length-1&&P[i+1].t<ts)i++;
const m=Math.min(5000,Math.max(700,(c.b-c.a)*60*(F.D/F.T)*1.5));
vias.unshift(sidePoint(F,P[i].d,m),sidePoint(F,P[i].d,-m));
}
let added=0;const grids=all.map(A=>gridOf(A));
await sleep(1100);
for(let k=0;k<vias.length&&added<8;k++){
if(id!==gen)return added;
status(`ほかの道を探しています（${k+1}/${vias.length}）…`);
const t0=Date.now();
try{
const R=(await osrm([a,vias[k],b],false))[0];
if(R.duration<=F.T+31*60){
const A=await analyse(R);
if(id!==gen)return added;
if(spurLen(A)<=120&&A.narrow<=F.narrow+300&&!grids.some(g=>overlapWith(A,g)>=.9)){A.via=true;all.push(A);grids.push(gridOf(A));added++}
}
}catch(e){}
await sleep(Math.max(150,1050-(Date.now()-t0)));
}
return added;
}
function suggest(cur){
const out=[];
routes.forEach((_,i)=>[-20,-15,-10,-5,0,5,10,15].forEach(off=>{
if(i===sel&&!off)return;
const p=plan(i,st.depart+off);
if(p.arr>st.deadline+.5||p.score>=cur.score)return;
out.push({off,p,cost:p.score+Math.abs(off)*.4+(p.arr-p.dep)*.15});
}));
out.sort((a,b)=>a.cost-b.cost);
const seen=new Set(),pick=[];
for(const o of out){if(seen.has(o.p.i))continue;seen.add(o.p.i);pick.push(o);if(pick.length===3)break}
return pick;
}
// 「会議場所を変える」案：弱い区間に入る手前で、通信が1分以上つづけて安定している所をさがす（15分より手前は見ない）。
// 高速道路の上では止まれないので、そのときは場所を決めずに「手前のサービスエリアなどで」と案内する
function stopSpot(cur,g){
const A=cur.A,P=A.P,sec=m=>(m-cur.dep)*60;
let j=0;while(j<P.length-1&&P[j+1].t<=sec(g.a))j++;
const roadAt=i=>{let nm='',ex=false,carry=false;for(const s of A.steps){if(s.i>i)break;let e=isExpress(s);if(!(s.name||s.ref))e=carry;else{carry=e;nm=s.name||s.ref}ex=e}return{nm,ex}};
let w=j;while(w<P.length-1&&P[w].l!=='warn'&&P[w].l!=='bad')w++;      // 弱い区間の最初の点（地図で見せる場所）
const onEx={ex:true,idx:w,ll:P[w].ll,t:g.a};
if(roadAt(j).ex)return onEx;
const ok=i=>P[i].l==='ok'&&!P[i].tun;
for(let e=j;e>=0&&P[j].t-P[e].t<=900;e--){
if(!ok(e))continue;
let a=e;while(a>0&&ok(a-1)&&P[e].t-P[a-1].t<=180)a--;          // 安定がつづく区間（長くても3分ぶんだけ見る）
const len=P[e].t-P[a].t;
if(len<60){e=a;continue}
const back=Math.min(75,len/2);let m=e;while(m>a&&P[e].t-P[m].t<back)m--;   // 区間の端ではなく、1分ほど手前（短い区間なら真ん中）
const r=roadAt(m);return r.ex?onEx:{ex:false,idx:m,ll:P[m].ll,t:cur.dep+P[m].t/60,road:r.nm};
}
return null;
}
function posAt(A,ts){
const P=A.P;let i=0;while(i<P.length-2&&P[i+1].t<ts)i++;
const a=P[i],b=P[i+1]||a,f=b.t>a.t?Math.min(1,Math.max(0,(ts-a.t)/(b.t-a.t))):0;
return[a.ll[0]+(b.ll[0]-a.ll[0])*f,a.ll[1]+(b.ll[1]-a.ll[1])*f];
}

/* ---------- 地図に描く ---------- */
function drawMeetings(dep){
mtLayer.clearLayers();labels=[];
if(!routes.length)return;
const A=routes[sel],arr=dep+A.T/60;
// 札を置く向きの候補（上・下・右・左と、ななめ4つ）。r は印の半径
const around=r=>[['top',[0,-r-2]],['bottom',[0,r+2]],['right',[r+4,0]],['left',[-r-4,0]],['right',[r+2,-22]],['right',[r+2,22]],['left',[-r-2,-22]],['left',[-r-2,22]]];
const tag=(mk,html,cls,cands,pr)=>{mk.addTo(mtLayer).bindTooltip(html,{permanent:true,direction:cands[0][0],offset:cands[0][1],className:cls});labels.push({mk,html,cls,cands,pr})};
st.meetings.forEach(mt=>[[mt.s,'開始'],[mt.e,'終了']].forEach(([m,w])=>{
if(m<=dep||m>=arr)return;
const mk=L.circleMarker(posAt(A,(m-dep)*60),{radius:8,r0:8,w0:3,color:'#fff',weight:3,fillColor:MC.acc,fillOpacity:1}),txt=`${fmt(m)} ${esc(mt.n)}${w}`;
if(mt.imp)tag(mk,txt,'tag',around(9),2);else mk.bindTooltip(txt,{direction:'top',offset:[0,-8],className:'tag'}).addTo(mtLayer);
}));
const s0=A.P[0].ll,s1=A.P[A.P.length-1].ll;
if(!nav.on)tag(L.circleMarker(s0,{radius:8,r0:8,w0:5,color:MC.acc,weight:5,fillColor:'#fff',fillOpacity:1}),`${esc(st.from)} ${fmt(dep)}発`,'tag',around(11),0);
tag(L.marker(s1,{keyboard:false,icon:L.divIcon({className:'',iconSize:[30,34],iconAnchor:[6,31],html:`<svg class="flagpin" viewBox="0 0 30 34" width="30" height="34"><path d="M6 4v27" stroke="${MC.ink}" stroke-width="3" stroke-linecap="round"/><path d="M7.5 4.5h18l-5 6 5 6h-18z" fill="${MC.acc}" stroke="#fff" stroke-width="1.5" stroke-linejoin="round"/><circle cx="6" cy="31" r="2.6" fill="${MC.ink}" stroke="#fff" stroke-width="1.2"/></svg>`})}),
`${esc(st.to)} ${fmt(arr)}着`,'tag',[['right',[22,-18]],['left',[-12,-18]],['top',[9,-36]],['bottom',[0,8]],['right',[22,8]],['left',[-12,8]]],0);
if(!nav.on&&hot)tag(L.circleMarker(hot.ll,{radius:7,r0:7,w0:3,color:'#fff',weight:3,fillColor:MC[hot.l],fillOpacity:1,interactive:false}),hot.html,'callout '+hot.l,[['top',[0,-10]],['bottom',[0,10]],['right',[12,0]],['left',[-12,0]],['top',[-1,-10],'shift'],['top',[1,-10],'shift'],['bottom',[-1,10],'shift'],['bottom',[1,10],'shift']],1);
sizeMarks();placeLabels();
}
// 遠くから見るときは、会議の開始・終了などの丸印を小さくする（同じ大きさのままだと、丸どうしが重なって団子になる）
function sizeMarks(){const z=map.getZoom(),k=z>=12?1:z>=10?.75:.6;mtLayer.eachLayer(l=>{if(l.setRadius&&l.options.r0)l.setStyle({radius:l.options.r0*k,weight:Math.max(1.5,l.options.w0*k)})})}
// 地図の札（出発・到着・会議の開始と終了・吹き出し）の置き場所を決める。
// それぞれ候補の向きを順に試し、「選んでいる道にかぶる長さ」「ほかの札や地図のボタンとの重なり」「地図からのはみ出し」がいちばん少ない向きにする
function placeLabels(){
if(!labels.length||!routes.length)return;
const M=$('#map').getBoundingClientRect();if(!M.width)return;
const pts=[];let last=null;
for(const p of routes[sel].P){const c=map.latLngToContainerPoint(p.ll);if(!last||Math.abs(c.x-last.x)+Math.abs(c.y-last.y)>=3){pts.push(c);last=c}}
const routeIn=r=>{let len=0;
for(let i=1;i<pts.length;i++){
const a=pts[i-1],b=pts[i];
if((a.x<r.l&&b.x<r.l)||(a.x>r.r&&b.x>r.r)||(a.y<r.t&&b.y<r.t)||(a.y>r.b&&b.y>r.b))continue;
const dx=b.x-a.x,dy=b.y-a.y;let t0=0,t1=1,ok=true;
for(const [pp,q] of [[-dx,a.x-r.l],[dx,r.r-a.x],[-dy,a.y-r.t],[dy,r.b-a.y]]){
if(pp===0){if(q<0){ok=false;break}}
else{const u=q/pp;if(pp<0){if(u>t1){ok=false;break}if(u>t0)t0=u}else{if(u<t0){ok=false;break}if(u<t1)t1=u}}
}
if(ok&&t1>t0)len+=(t1-t0)*Math.hypot(dx,dy);
}
return len};
const box=q=>({l:q.left-M.left,t:q.top-M.top,r:q.right-M.left,b:q.bottom-M.top});
const placed=[...document.querySelectorAll('.mapbox>.basesw,#map .leaflet-control-zoom,#map .leaflet-control-attribution')].map(e=>e.getBoundingClientRect()).filter(q=>q.width>0).map(box);
const ov=(a,b)=>Math.max(0,Math.min(a.r,b.r)-Math.max(a.l,b.l))*Math.max(0,Math.min(a.b,b.b)-Math.max(a.t,b.t));
// 'shift' の候補は、札の幅の半分ほど横にずらして置く（矢印は出さない）
const put=(L1,c)=>{L1.mk.unbindTooltip();L1.mk.bindTooltip(L1.html,{permanent:true,direction:c[0],offset:c[2]?[c[1][0]*Math.max(40,(L1.w||200)/2-18),c[1][1]]:c[1],className:L1.cls+(c[2]?' '+c[2]:'')})};
for(const L1 of [...labels].sort((x,y)=>x.pr-y.pr)){
let best=null,bs=Infinity,br=null;
const own=map.latLngToContainerPoint(L1.mk.getLatLng()),others=labels.filter(o=>o!==L1).map(o=>map.latLngToContainerPoint(o.mk.getLatLng()));
L1.cands.forEach((c,k)=>{
put(L1,c);
const tp=L1.mk.getTooltip(),el=tp&&tp.getElement();if(!el)return;
if(!k)L1.w=el.offsetWidth;
const r=box(el.getBoundingClientRect());r.l-=3;r.t-=3;r.r+=3;r.b+=3;
const out=Math.max(0,4-r.l)+Math.max(0,r.r-(M.width-4))+Math.max(0,4-r.t)+Math.max(0,r.b-(M.height-4));
// 札が、自分の点よりほかの札の点に近いと、どの点の札か取り違える。そうなる置き方は強く避ける（札がほかの点に重なるのはさらに避ける）
const dR=p=>Math.hypot(Math.max(r.l-p.x,0,p.x-r.r),Math.max(r.t-p.y,0,p.y-r.b)),dOwn=dR(own);
let wrong=0;for(const o of others){const d=dR(o);if(d<=4)wrong+=600;else if(d<dOwn-2)wrong+=400}
const sc=routeIn(r)*3+placed.reduce((a,q)=>a+ov(r,q),0)/12+out*8+k*1.5+wrong;
if(sc<bs){bs=sc;best=c;br=r}
});
if(best){put(L1,best);placed.push(br)}
}
}
// 押した場所にいちばん近い、道の区間の番号を返す。指で押すと赤や黄色の短い区間を外しやすいので、18px以内に弱い区間があればそちらを優先する
function nearSeg(latlng){
const A=routes[sel];if(!A||A.P.length<2)return -1;
const P=A.P;
if(!scr)scr=P.map(p=>map.latLngToLayerPoint(p.ll));
const c=map.latLngToLayerPoint(latlng),rank={bad:3,warn:2,na:1,ok:0};
let bi=-1,bd=Infinity,wi=-1,wr=0,wd=Infinity;
for(let i=0;i<P.length-1;i++){
const a=scr[i],b=scr[i+1],dx=b.x-a.x,dy=b.y-a.y,L2=dx*dx+dy*dy;
const t=L2?Math.max(0,Math.min(1,((c.x-a.x)*dx+(c.y-a.y)*dy)/L2)):0,d=Math.hypot(a.x+dx*t-c.x,a.y+dy*t-c.y);
if(d<bd){bd=d;bi=i}
const r=rank[P[i].l]||0;
if(d<=18&&r>0&&(r>wr||(r===wr&&d<wd))){wr=r;wd=d;wi=i}
}
return wi>=0?wi:bi;
}
// 色のついた道を押したとき：そこを何時ごろ通るか、通信の見込み、会議と重なるかを出す。同じ色が続いているあいだを1つの区間として数える
function segInfo(s0,latlng){
const A=routes[sel];if(!A||!A.P[s0])return;
const P=A.P,l=P[s0].l;
let a=s0,b=s0;while(a>0&&P[a-1].l===l)a--;while(b<P.length-1&&P[b].l===l)b++;
const d0=nav.on?clock()-nav.tp/60:st.depart,ta=d0+P[a].t/60,tb=d0+P[b].t/60,dur=tb-ta,why=[];
let est=false;
for(let k=a;k<b||k===a;k++){if(P[k].es)est=true;for(const w of(P[k].tn?['トンネル'+(P[k].why&&P[k].why!=='トンネル'?`（${P[k].why}）`:'')]:String(P[k].why||'').split('・')))if(w&&!why.includes(w))why.push(w)}
const mts=st.meetings.filter(m=>ta<m.e&&tb>m.s),tunW=why.filter(w=>w.startsWith('トンネル'));   // 理由は、分かりやすいトンネルだけ出す（「上りが遅い」などの測定の話は出さない）
const html=`<b>${dur<1?fmt(ta)+'ごろ':fmt(ta)+'〜'+fmt(tb)+'ごろ'}</b>（${durTxt(dur)}）に通ります<br><span class="lv ${l}">${LV[l]}</span>${(l==='bad'||l==='warn')&&tunW.length?'：'+esc(tunW.join('・')):''}${est?'（推定）':''}<br>${mts.length?esc(mts.map(m=>m.n).join('・'))+'の途中です':'会議のない時間です'}`;
// 吹き出しが、地図の上に重ねたボタン（地図／航空写真）やナビの帯の下にもぐらないよう、そのぶんだけ地図をずらして開く
const M=$('#map').getBoundingClientRect();let top=12,bot=12;
if(nav.on){top=$('#navTop').offsetHeight+10;bot=$('#navBot').offsetHeight+10}
else document.querySelectorAll('.mapbox>.basesw').forEach(e=>{const q=e.getBoundingClientRect();if(q.width&&q.bottom>M.top&&q.top<M.bottom)top=Math.max(top,q.bottom-M.top+8)});
L.popup({className:'seginfo',maxWidth:270,autoPanPaddingTopLeft:[12,top],autoPanPaddingBottomRight:[12,bot]}).setLatLng(latlng).setContent(html).openOn(map);
}
// 選んでいる道の色分けを描く。
// 拡大しているとき（ズーム13以上）：色・トンネル（点線）・推定（うすい色）を細かく分けて描く。
// 引いた地図：細かい切れ目が丸い粒の重なりに見えてしまうので、色だけで分け、画面で5ピクセルに満たない「安定・データなし」の切れ端は前の区間にまぜる。
//           「不安定・止まりそう」は短くても残す。うすい色は、その区間の半分より多くが推定のときだけ。
// 線の端は丸めない（丸めると、短い区間が粒に見える）
// 遠くから見るとき用に、区間をまとめ直す。
// ・同じ見立てがつづく所は1本にする
// ・画面で10ピクセルに満たない「安定・データなし」は、手前の区間にふくめる（細切れの色が並ぶと、線がでこぼこに見えるため）
// ・「不安定・止まりそう」は短くても消さず、見えるように前後へ7ピクセルぶんまで広げる
function lowRuns(P,mpp){
let runs=[],s=0;
for(let i=1;i<=P.length;i++){if(i<P.length&&P[i].l===P[s].l)continue;runs.push({a:s,b:Math.min(i,P.length-1),l:P[s].l});s=i}
const px=r=>(P[r.b].d-P[r.a].d)/mpp,weak=l=>l==='warn'||l==='bad',MINQ=10,MINW=7;
for(let ch=true;ch;){ch=false;const out=[];
for(const r of runs){const pv=out[out.length-1];
if(pv&&(pv.l===r.l||(!weak(r.l)&&px(r)<MINQ))){pv.b=r.b;ch=true;continue}
out.push({a:r.a,b:r.b,l:r.l})}
if(out.length>1&&!weak(out[0].l)&&px(out[0])<MINQ){out[1].a=out[0].a;out.shift();ch=true}
runs=out}
for(let k=0;k<runs.length;k++){const r=runs[k];if(!weak(r.l))continue;
for(let g=0;px(r)<MINW&&g<400;g++){const pv=runs[k-1],nx=runs[k+1];let mv=false;
if(nx&&!weak(nx.l)&&nx.b-nx.a>1){r.b++;nx.a++;mv=true}
if(px(r)<MINW&&pv&&!weak(pv.l)&&pv.b-pv.a>1){r.a--;pv.b--;mv=true}
if(!mv)break}}
return runs;
}
// 選んでいる道を描く（白いふち＋色の線）。地図を拡大・縮小するたびに描き直す。
// ・近くで見るとき（ズーム13以上）：道の形そのままに、区間ごとの色・トンネルの点線・推定のうすい色を描き分ける
// ・遠くから見るとき：細かい曲がりを画面の2〜3ピクセルぶんならし、「安定」の色の線を端から端まで1本通して、その上に「データなし・不安定・止まりそう」の区間だけを重ねる。
//   区間ごとに別々の線で描くと、つなぎ目が四角く切れたり丸が連なって見えたりするので、下の線は切らずに通す。重ねる区間は両端を1.5ピクセルずつ延ばし、曲がり角にすき間が出ないようにする
function drawSegs(){
segLayer.clearLayers();
if(!routes.length)return;
const P=routes[sel].P,z=map.getZoom(),detail=z>=TUNZOOM,mpp=156543.03*Math.cos(P[0].ll[0]*Math.PI/180)/2**z;
const line=(pts,o)=>L.polyline(pts,Object.assign({weight:7,lineJoin:'round',lineCap:'butt',interactive:false},o)).addTo(segLayer);
if(detail){
line(P.map(p=>p.ll),{color:'#fff',weight:12,opacity:.95,lineCap:'round'});
const key=p=>p.l+(p.tun?'t':'')+(p.es?'e':'');
for(let s=0,i=1;i<=P.length;i++){
if(i<P.length&&key(P[i])===key(P[s]))continue;
const b=Math.min(i,P.length-1);
if(b>s)line(P.slice(s,b+1).map(q=>q.ll),{color:MC[P[s].l],opacity:P[s].es?.5:1,dashArray:P[s].tun?'3 9':null});
s=i;
}
return;
}
const tol=z>=11?2:3,ll=q=>map.layerPointToLatLng(q);
const pcs=lowRuns(P,mpp).map(r=>{const pts=[];for(let i=r.a;i<=r.b;i++)pts.push(map.latLngToLayerPoint(P[i].ll));return{l:r.l,pts:L.LineUtil.simplify(pts,tol)}});
const base=[];pcs.forEach((c,k)=>c.pts.forEach((q,j)=>{if(!(k&&!j))base.push(q)}));
line(base.map(ll),{color:'#fff',weight:12,opacity:.95,lineCap:'round',smoothFactor:0});
line(base.map(ll),{color:MC.ok,smoothFactor:0});
const ext=(p,n)=>{const dx=n.x-p.x,dy=n.y-p.y,len=Math.hypot(dx,dy);if(!len)return p;const e=Math.min(1.5,len/2)/len;return L.point(p.x+dx*e,p.y+dy*e)};
for(const lv of['na','warn','bad'])pcs.forEach((c,k)=>{
if(c.l!==lv)return;
const pts=c.pts.slice(),pv=pcs[k-1],nx=pcs[k+1];
if(pv&&pv.pts.length>1)pts.unshift(ext(pts[0],pv.pts[pv.pts.length-2]));
if(nx&&nx.pts.length>1)pts.push(ext(pts[pts.length-1],nx.pts[1]));
line(pts.map(ll),{color:MC[lv],smoothFactor:0});
});
}
function drawMap(){
routeLayer.clearLayers();segLayer.clearLayers();scr=null;hitLine=null;map.closePopup();
if(!routes.length){mtLayer.clearLayers();labels=[];return}
routes.forEach((A,i)=>{
if(i===sel)return;
L.polyline(A.P.map(p=>p.ll),{color:'#6f7985',weight:5,opacity:.5}).on('click',()=>{if(nav.on)return;sel=i;userPicked=true;render()}).bindTooltip(rname(i)+'（押すと切り替え）',{sticky:true}).addTo(routeLayer);
});
const A=routes[sel],P=A.P;
drawSegs();
// 押しやすいように、見えない太い線を道の上に重ねておく。押した場所にいちばん近い区間を調べて、通る時刻を出す
const hit=hitLine=L.polyline(P.map(p=>p.ll),{color:'#000',weight:28,opacity:0}).bindTooltip('',{sticky:true}).addTo(routeLayer);
hit.on('mousemove',e=>{const i=nearSeg(e.latlng);if(i<0)return;const p=P[i];hit.setTooltipContent(LV[p.l]+(p.tn?'：トンネル':'')+(p.es?'（推定）':'')+'（押すと通る時刻）')});
hit.on('click',e=>{hit.closeTooltip();const i=nearSeg(e.latlng);if(i>=0)segInfo(i,e.latlng)});
drawMeetings(nav.on?clock()-nav.tp/60:st.depart);
}

/* ---------- 計画の画面 ---------- */
function render(){
$('#dep').value=fmt2(st.depart);$('#dl').value=fmt2(st.deadline);$('#toll').checked=st.toll!==false;$('#tunnelRule').value=st.tunnel;
{const n=$('#dlNote'),late=routes.length&&st.depart+Tfast/60>st.deadline+.5,al=allowMin();
n.className='hint'+(late?' err':'');
n.textContent=!routes.length?'その時刻に間に合う道の中から、通信の良い道を探します。'
:late?`いちばん速い道でも${fmt(st.depart+Tfast/60)}着で、${fmt(st.deadline)}には間に合いません。`
:!st.dlSet?`まだ決めていないので、いちばん速い道の到着（${fmt(st.depart+Tfast/60)}）の少しあとにしてあります。変えられます。`
:al<1?'余裕がないので、いちばん速い道だけを出します。'
:`いちばん速い道より${al}分遅い道まで、候補にします${st.deadline-st.depart-Tfast/60>MAXEXTRA+.5?'（探すのは30分遅い道までです）':''}。`}
// Googleマップには出発地と目的地だけでなく、選んでいる道の上の点も渡す（渡さないと、Googleが自分で選んだ別の道になる）。
// Googleマップのリンク：スマホでもパソコンでも、QRコードと同じ点（9か所まで、大回りしないか確かめた点）を使う
if(routes[sel])$('#gmap').href=phoneUrl(routes[sel]);
$('#mtSum').innerHTML=st.meetings.length?[...st.meetings].sort((a,b)=>a.s-b.s).map(m=>`<li><span class="t">${fmt(m.s)}–${fmt(m.e)}</span><span>${esc(m.n)}</span>${prTag(m)}</li>`).join(''):'<li class="none">会議は入っていません</li>';
$('#actions').hidden=!routes.length;
if(!routes.length||nav.on)return;
const plans=routes.map((_,i)=>plan(i,st.depart)),best=bestRoute(st.depart),calm=plans.findIndex(p=>!p.stall);   // calm：会議中にまったく止まらない道のうち、いちばん速い道（routes は速い順）
$('#routes').innerHTML=routes.map((A,i)=>{
const p=plans[i],w=p.conf.some(c=>c.ev.l==='bad')?'bad':p.conf.length?'warn':'ok',ex=Math.round((A.T-Tfast)/60),wk=weakMin(p.ev),inM=p.conf.reduce((s,c)=>s+c.b-c.a,0),badM=p.conf.reduce((s,c)=>s+(c.ev.l==='bad'?c.b-c.a:0),0);
return`<button type="button" data-i="${i}" aria-pressed="${i===sel}"><b>${rname(i)}</b>${A.T===Tfast?'<em class="fast">最速</em>':''}${i===calm?'<em class="calm">会議中に止まらない</em>':''}${i===best?'<em>通信でおすすめ</em>':''}${A===second&&i!==best?'<em class="second">時間を抑えた次点</em>':''}<small>約${Math.round(A.T/60)}分${ex>0?`（+${ex}分）`:''}・${(A.D/1000).toFixed(1)}km${A.own?(A.noFast?'・高速を使わない道':A.lam?'・通信を考えて探した道':'・大きな道だけで最速'):A.via?'・回り道':''}</small>${A.roads.length?`<small>${esc(A.roads.join('・'))} 経由</small>`:''}<small><i class="dot l-${w}"></i>${w==='ok'?'会議中は安定':w==='warn'?`会議中に不安定 ${durTxt(inM)}`:`会議中に止まりそう ${durTxt(badM)}${inM-badM>.15?`・不安定 ${durTxt(inM-badM)}`:''}`}</small><small>会議の外もふくめた弱い区間：${wk<.15?'なし':durTxt(wk)}</small></button>`;
}).join('');
{const c=$('#routes'),b=c.querySelector('[aria-pressed=true]');if(b&&c.scrollWidth>c.clientWidth)c.scrollLeft=Math.max(0,b.offsetLeft-c.offsetLeft-12)}
const cur=plans[sel],bad=cur.conf.filter(c=>c.ev.l==='bad');
// 見出し：会議ごとに「止まりそう」な時間を合計し、重要な会議を先に出す。ほかの会議にもあれば合計も添える（チップの数字と食い違わないように）
const perM=new Map();for(const c of bad)perM.set(c.mt,(perM.get(c.mt)||0)+c.b-c.a);
const stalls=[...perM].map(([mt,m])=>({mt,m})).filter(x=>x.m>.02).sort((x,y)=>prk(y.mt)-prk(x.mt)||x.mt.s-y.mt.s);
const v=$('#verdict'),vl=stalls.length?'bad':cur.conf.length?'warn':'ok';
const q={m:0,e:0,n:0},SP=routes[sel].P;SP.forEach((p,i)=>{if(i)q[p.tile?'m':p.est?'e':'n']+=p.t-SP[i-1].t});
const qt=(q.m+q.e+q.n)||1,pct=x=>Math.round(x/qt*100);
const fi=routes.findIndex(A=>A.T===Tfast),mw=p=>p.conf.reduce((s,c)=>s+c.b-c.a,0),bd=p=>p.conf.reduce((s,c)=>s+(c.ev.l==='bad'?c.b-c.a:0),0),mt=m=>m<.08?'0分':durTxt(m);
const diff=(pa,pb)=>{const m1=mw(pa),m2=mw(pb),b1=bd(pa),b2=bd(pb),u1=m1-b1,u2=m2-b2;
if(Math.abs(b1-b2)>=.15)return`会議中に止まりそうな時間は ${mt(b1)} → ${mt(b2)}`+(Math.abs(u1-u2)>=.5?`（不安定な時間は ${mt(u1)} → ${mt(u2)}）`:'');
if(Math.abs(u1-u2)>=.5)return`会議中に不安定な時間は ${mt(u1)} → ${mt(u2)}`;
const w1=weakMin(pa.ev),w2=weakMin(pb.ev);return Math.abs(w1-w2)>=.5?`移動全体で通信が弱い時間は ${mt(w1)} → ${mt(w2)}`:''};
const longer=i=>{const d=Math.round((routes[i].T-Tfast)/60);return d<1?'かかる時間はほぼ同じで':`約${d}分長くなりますが`};
// ② 通信状況：まず「安定／不安定／止まりそう」をひとこと、次に数字（会議中に弱い時間・移動全体で弱い時間・到着）、最後に最速の道とのちがい、の順に並べる
const late=cur.arr>st.deadline+.5,badM=bd(cur),unsM=mw(cur)-badM,wkM=weakMin(cur.ev);
// 会議が移動と重なる時間（分）と、そのうち測定データの無い時間
const mtIn=st.meetings.reduce((s,m)=>s+Math.max(0,Math.min(m.e,cur.arr)-Math.max(m.s,cur.dep)),0);
const naIn=cur.ev.reduce((s,e)=>e.l!=='na'?s:s+st.meetings.reduce((t,m)=>t+Math.max(0,Math.min(e.b,m.e)-Math.max(e.a,m.s)),0),0);
const svg=d=>`<svg viewBox="0 0 24 24" aria-hidden="true">${d}</svg>`;
const IC={
clock:svg('<circle cx="12" cy="12" r="8.6" fill="none" stroke="currentColor" stroke-width="2.2"/><path d="M12 7.4V12l3.2 2" fill="none" stroke="currentColor" stroke-width="2.2" stroke-linecap="round" stroke-linejoin="round"/>'),
flag:svg('<path d="M6 3.5v17" stroke="currentColor" stroke-width="2.4" stroke-linecap="round"/><path d="M7.2 4.5h11.3l-2.8 4 2.8 4H7.2z" fill="currentColor"/>'),
info:svg('<circle cx="12" cy="12" r="10" fill="currentColor"/><circle cx="12" cy="7.6" r="1.4" fill="#fff"/><path d="M12 11v6" stroke="#fff" stroke-width="2.4" stroke-linecap="round"/>'),
warn:svg('<path d="M12 3.2 2.6 19.4a1 1 0 0 0 .87 1.5h17.06a1 1 0 0 0 .87-1.5z" fill="currentColor"/><path d="M12 9.5v5" stroke="#fff" stroke-width="2.2" stroke-linecap="round"/><circle cx="12" cy="17.6" r="1.3" fill="#fff"/>'),
check:svg('<circle cx="12" cy="12" r="10" fill="currentColor"/><path d="m7.4 12.4 3.1 3.1 6.1-6.6" fill="none" stroke="#fff" stroke-width="2.4" stroke-linecap="round" stroke-linejoin="round"/>'),
spark:svg('<path d="M12 3v5M5.2 6.2l3 3.6M3 13.5l4.6.4M18.8 6.2l-3 3.6M21 13.5l-4.6.4" fill="none" stroke="currentColor" stroke-width="2.2" stroke-linecap="round"/>'),
route:'<svg viewBox="0 0 46 52" aria-hidden="true" fill="none" stroke="currentColor" stroke-linecap="round" stroke-linejoin="round"><circle cx="37.9" cy="11.5" r="5.45" stroke-width="4.7"/><circle cx="11.5" cy="35.5" r="5.45" stroke-width="4.7"/><path d="M37.9 19.6V23.7L20.9 29.5" stroke-width="3.2"/><path d="M11.5 43.6V49.5H18.3" stroke-width="3.2"/></svg>',
pin:svg('<path d="M12 2.5a7 7 0 0 0-7 7c0 4.9 5.6 10.6 6.4 11.4a.85.85 0 0 0 1.2 0c.8-.8 6.4-6.5 6.4-11.4a7 7 0 0 0-7-7z" fill="currentColor"/><circle cx="12" cy="9.5" r="2.6" fill="#fff"/>'),
cal:svg('<rect x="3.5" y="5" width="17" height="15.5" rx="2.6" fill="none" stroke="currentColor" stroke-width="2.2"/><path d="M3.5 10h17M8 3v4M16 3v4" fill="none" stroke="currentColor" stroke-width="2.2" stroke-linecap="round"/><path d="m9 15 2.2 2.2L15.2 13" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"/>'),
chev:svg('<path d="m9 5.5 6.5 6.5L9 18.5" fill="none" stroke="currentColor" stroke-width="2.6" stroke-linecap="round" stroke-linejoin="round"/>'),
arrow:svg('<path d="M4.5 12h14M13 6.5l5.5 5.5-5.5 5.5" fill="none" stroke="currentColor" stroke-width="2.4" stroke-linecap="round" stroke-linejoin="round"/>')};
const val=m=>m<.08?'<b class="none">なし</b>':durTxt(m).replace(/^約(\d+)(.+)$/,'約<b>$1</b>$2');
const row=(c,ic,k,x)=>`<div${c?` class="${c}"`:''}><dt>${ic}<span>${k}</span></dt><dd>${x}</dd></div>`;
const say=vl==='bad'?`<span class="ib">${esc(stalls[0].mt.n)}の途中で、</span><span class="ib">${durTxt(stalls[0].m)}止まりそうです</span>`:vl==='warn'?'会議中に通信が不安定になる時間があります':mtIn>.02?'会議中も安定した通信が期待できます':'移動中に重なる会議はありません';
let vh=`<div class="vtop"><div class="vlevel">${bars(vl)}<strong>${LV[vl]}</strong></div><div class="vsay"><small>${rname(sel)}の通信予報</small><p>${say}</p></div></div><dl class="vrows">`
+(badM>.02?row('bad',IC.warn,'会議中に止まりそうな時間',val(badM)):'')
+(unsM>.02?row('warn',IC.warn,'会議中に不安定な時間',val(unsM)):'')
+row('',IC.clock,'不安定な区間<small>（移動全体）</small>',val(wkM))
+row(late?'bad':'',IC.flag,'到着予定時刻',`<b>${fmt(cur.arr)}</b>${late?`<small>${fmt(st.deadline)}に間に合いません</small>`:''}`)
+'</dl>';
// 最速の道とのちがい（「通信でおすすめ」の道とのちがいは、④おすすめの対策に出す）
if(fi>=0&&sel!==fi){const x=diff(plans[fi],cur);if(x)vh+=`<p class="vinfo">${IC.info}<span>最速の${rname(fi)}と比べて${longer(sel)}、${x}。</span></p>`}
vh+=`<p class="meta">${fmt(cur.dep)}発　予報のもと：実測${pct(q.m)}%・近くからの推定${pct(q.e)}%・データなし${pct(q.n)}%</p>`;
v.className='verdict '+vl;v.innerHTML=vh;
// 会議と重なるところ：同じ会議の中で、間が2分半以内の弱い区間は1つにまとめて見せる
const groups=[];
for(const c of [...cur.conf].sort((x,y)=>x.a-y.a)){
const g=groups[groups.length-1];
if(g&&g.mt===c.mt&&c.a-g.b<=2.5){g.b=Math.max(g.b,c.b);g.items.push(c)}else groups.push({mt:c.mt,a:c.a,b:c.b,items:[c]});
}
for(const g of groups){
const sum=l=>g.items.reduce((s,c)=>s+(c.ev.l===l?c.b-c.a:0),0),bm=sum('bad'),wm=sum('warn'),why=[];
for(const c of g.items)for(const w of(c.ev.tn?['トンネル'+(c.ev.why&&c.ev.why!=='トンネル'?`（${c.ev.why}）`:'')]:c.ev.why.split('・')))if(w&&!why.includes(w))why.push(w);
g.bad=bm>.02;g.head=`${fmt(g.a)}–${fmt(g.b)}`;g.who=g.mt.n+`（優先 ${g.mt.pr||'中'}）`;
g.what=(bm>.02?`止まりそう ${durTxt(bm)}`:'')+(bm>.02&&wm>.02?'・':'')+(wm>.02?`不安定 ${durTxt(wm)}`:'');g.why=why.filter(w=>w.startsWith('トンネル')).slice(0,3).join('・');
}
// 会議ごとの見立て。ほかの道や出発時刻（20分早める〜15分遅らせる。到着が間に合うものだけ）にすれば避けられるかも調べる。
// どの組み合わせでも弱い区間に重なる会議は「避けられない」として、時間の変更（リスケ）を案内する
const weakOf=(p,m)=>{let b=0,w=0;for(const c of p.conf)if(c.mt===m){if(c.ev.l==='bad')b+=c.b-c.a;else w+=c.b-c.a}return{b,w,t:b+w}};
const cands=[];routes.forEach((_,i)=>[-20,-15,-10,-5,0,5,10,15].forEach(off=>{const p=off?plan(i,st.depart+off):plans[i];if(p!==cur&&p.arr>st.deadline+.5)return;cands.push(p)}));
const canAvoid=m=>cands.some(p=>weakOf(p,m).t<.02);
const ms=st.meetings.filter(m=>m.e>cur.dep&&m.s<cur.arr).sort((x,y)=>x.s-y.s);
const mstat=new Map(ms.map(m=>{const c=weakOf(cur,m);return[m,Object.assign(c,{l:c.b>.02?'bad':c.w>.02?'warn':'ok',avoid:canAvoid(m)})]}));
// 会議を1件ずつなら安定させられても、全部を同時に安定させる道と出発時刻があるとは限らない
// 弱い区間を時間順にまとめる（となりあう区間はひとつに）。会議の行とタイムラインで使う
const runsOf=list=>{const r=[];for(const e of list.filter(e=>e.l==='warn'||e.l==='bad').sort((x,y)=>x.a-y.a)){const q=r[r.length-1];if(q&&q.l===e.l&&e.a-q.b<.5){q.b=Math.max(q.b,e.b)}else r.push({a:e.a,b:e.b,l:e.l})}return r};
const confRuns=m=>runsOf(cur.conf.filter(c=>c.mt===m).map(c=>({a:c.a,b:c.b,l:c.ev.l}))),tspan=r=>{const t1=fmt(r.a),t2=fmt(r.b);return t1===t2?t1+'ごろ':t1+'–'+t2};
const allOk=cands.some(p=>ms.every(m=>weakOf(p,m).t<.02)),weakN=ms.filter(m=>mstat.get(m).l!=='ok').length;
{const top=[...groups].sort((x,y)=>(y.bad?1:0)-(x.bad?1:0)||prk(y.mt)-prk(x.mt)||(y.b-y.a)-(x.b-x.a))[0];
const warnIc='<svg viewBox="0 0 24 24" aria-hidden="true"><path d="M12 3.2 2.6 19.4a1 1 0 0 0 .87 1.5h17.06a1 1 0 0 0 .87-1.5z" fill="currentColor"/><path d="M12 9.5v5" stroke="#fff" stroke-width="2.2" stroke-linecap="round"/><circle cx="12" cy="17.6" r="1.3" fill="#fff"/></svg>';
const chipOf=x=>x.l==='ok'?'<span class="chip ok">安定</span>':`<span class="chip ${x.l}">${warnIc}${x.l==='bad'?`止まりそう ${durTxt(x.b)}`:`不安定 ${durTxt(x.w)}`}</span>`;
$('#ovHead').innerHTML=ms.length?(weakN&&ms.length>1&&!allOk?`<p class="mtnote">${warnIc}<span>移動中の会議${ms.length}件を全部安定させるルートと出発時刻は、見つかりませんでした。</span></p>`:'')+ms.map(m=>{const x=mstat.get(m);const rs=x.l==='ok'?[]:confRuns(m),adv=x.avoid?(allOk||ms.length<2?'ルートか出発時刻を変えれば、この会議は安定します。':'この会議だけなら、ルートか出発時刻を変えれば安定します。'):'どのルートでも、出発を前後にずらしても避けられません。時間の変更を検討してください。';return`<div class="mtrow ${x.l}${rs.length?' tap':''}"${rs.length?' role="button" tabindex="0" aria-expanded="false"':''}><b>${fmt(m.s)}–${fmt(m.e)}</b>${chipOf(x)}<span class="who">${esc(m.n)}${prTag(m)}</span>${rs.length?`<div class="mtimes" hidden><p class="mth"><svg viewBox="0 0 24 24" aria-hidden="true"><path d="M5 10v4M9.5 7v10M14 4v16M18.5 8v8" stroke="currentColor" stroke-width="2.4" stroke-linecap="round"/></svg>この時間帯に予測される通信状況</p><ul>${rs.map(r=>`<li class="${r.l}"><b>${tspan(r)}</b><span class="chip ${r.l}">${warnIc}${r.l==='bad'?'止まりそう':'不安定'}</span></li>`).join('')}</ul><p class="mtinfo">${IC.info}<span>${adv}</span></p><span class="mtclose">閉じる</span></div>`:''}${x.l==='ok'?'':`<small>${adv}</small>`}</div>`}).join(''):'<span class="chip na">移動中の会議はありません</span>';
hot=null;
if(top){const lv=top.bad?'bad':'warn',c=[...top.items].filter(c=>!top.bad||c.ev.l==='bad').sort((x,y)=>(y.b-y.a)-(x.b-x.a))[0];
hot={l:lv,ll:posAt(routes[sel],((c.a+c.b)/2-cur.dep)*60),html:`<span class="ci" style="color:${MC[lv]}">${warnIc}</span><span><b>${fmt(c.a)}ごろ</b>　${esc(top.mt.n)}の途中<br>この区間は通信が${top.bad?'止まりそう':'不安定'}です</span>`}}
}
$('#ovHead').onclick=e=>{const r=e.target.closest('.mtrow.tap');if(!r)return;const u=r.querySelector('.mtimes'),open=u.hidden;u.hidden=!open;r.setAttribute('aria-expanded',open)};
$('#ovHead').onkeydown=e=>{if((e.key==='Enter'||e.key===' ')&&e.target.matches('.mtrow.tap')){e.preventDefault();e.target.click()}};
$('#conf').innerHTML=groups.length?groups.map(g=>`<li class="${g.bad?'bad':'warn'}"><span class="t">${g.head}</span>　${esc(g.who)}<br>${g.what}${g.why?`（${esc(g.why)}）`:''}</li>`).join(''):'<li class="ok">重なっているところはありません</li>';
// カレンダーに書き出す内容：移動の予定（出発〜到着）と、会議中に通信が弱くなりそうな時間のメモ
if(window.TsCal){
const A=routes[sel],lines=['つながり予報（試作）による見込み',`${rname(sel)}${A.roads.length?`（${A.roads.join('・')} 経由）`:''}　${fmt(cur.dep)}発 → ${fmt(cur.arr)}着`];
if(groups.length){lines.push('会議中に通信が弱くなりそうな時間：');for(const g of groups)lines.push(`・${g.head} ${g.who}：${g.what}`)}else lines.push('会議中はずっと安定しそうです。');
lines.push(location.origin+location.pathname);
let tz='';try{tz=Intl.DateTimeFormat().resolvedOptions().timeZone||''}catch(e){}
calOut={title:`移動：${st.from} → ${st.to}`,day:new Date(),start:cur.dep,end:cur.arr,desc:lines.join('\n'),loc:st.to,tz};
$('#gcal').href=TsCal.gcalUrl(calOut);$('#gcal').hidden=false;$('#icsOut').hidden=false;
}
// ④ おすすめの対策：まず「このままで大丈夫／注意が必要」をひとことで。注意のときは、できる対応を「おすすめ1つ → ほかの手」の順に並べる
const sg=suggest(cur).filter(o=>o.off||o.p.i!==best||best===sel);   // 「通信でおすすめ」の道に替えるだけの案は、いちばん上のカードと同じなので出さない
const topG=[...groups].sort((x,y)=>(y.bad?1:0)-(x.bad?1:0)||prk(y.mt)-prk(x.mt)||(y.b-y.a)-(x.b-x.a))[0];
const spot=topG?stopSpot(cur,topG):null;
const sgTxt=o=>{const t=[];if(o.off)t.push(`出発を${fmt(o.p.dep)}に${o.off<0?'早める':'遅らせる'}`);if(o.p.i!==sel)t.push(`${rname(o.p.i)}に変える`);return t.join('、')};
const sgRes=o=>(o.p.score===0?'会議中はずっと安定する見込み':'会議中に通信が弱い時間が減る見込み')+`（${fmt(o.p.arr)}着）`;
const olist=xs=>xs.map(x=>`<div class="ol"><b>${esc(sgTxt(x.o))}</b><span>${sgRes(x.o)}</span><button type="button" class="go" data-s="${x.k}">この案にする</button></div>`).join('');
const prim=(ic,ti,de,btn)=>`<div class="pick1"><span class="pic">${ic}</span><div class="ptx"><div class="pth"><b>${ti}</b><em>おすすめ</em></div><span>${de}</span></div>${btn}</div>`;
const optc=(ic,ti,de,body)=>`<details class="optc"><summary><span class="oic">${ic}</span><span class="otx"><b>${ti}</b><span>${de}</span></span><span class="chev">${IC.chev}</span></summary><div class="obody">${body}</div></details>`;
const big=(attr,tx)=>`<button type="button" class="go big" ${attr}>${tx}${IC.arrow}</button>`;
let sh,mvList=[];
if(vl==='ok'&&!late){
let l2='現在のルートで進むことをおすすめします。';
if(best!==sel){const d=Math.round((routes[sel].T-routes[best].T)/60),x=diff(cur,plans[best]);l2=`なお、${rname(best)}のほうが${d>=1?`約${d}分早く着きます`:x||'通信とかかる時間のつり合いが良い道です'}。`}
sh=`<div class="alert ok">${IC.spark.replace('<svg','<svg class="deco"')}<div class="ah">${IC.check}<b>このまま出発して大丈夫！</b></div><p>${mtIn>.02?'会議中の通信は安定する見込みです。':'移動中に重なる会議はありません。'}<br>${l2}</p>${mtIn>.02&&naIn/mtIn>=.3?`<small>※会議中のうち${durTxt(naIn)}は測定データがなく、予報に入っていません。</small>`:''}</div>`
+(routes.length>1?'<hr class="sep">'+(best!==sel?`<button type="button" class="outline" data-r="${best}">${rname(best)}に切り替える${IC.chev}</button>`:'')+`<button type="button" class="outline" data-go="pick">別のルートを見る${IC.chev}</button>`:'');
}else{
const onlyLate=vl==='ok';
sh=`<div class="alert ${vl==='bad'?'bad':'warn'}"><span class="aic">${IC.warn}</span><div><b>${onlyLate?'<span class="ib">到着時刻に</span><span class="ib">注意が必要です</span>':'<span class="ib">会議中の通信に</span><span class="ib">注意が必要です</span>'}</b><span>${onlyLate?`現在のルートでは${fmt(cur.arr)}着で、${fmt(st.deadline)}に間に合いません。`:vl==='bad'?'現在のルートでは、会議中に通信が止まる可能性があります。':'現在のルートでは、会議中に通信が不安定になる可能性があります。'}</span></div></div>`;
const opts=[],moves=[];     // できる対応。先頭を「おすすめ」として大きく出す。moves は会議の時間をずらす候補
const rsg=sg.map((o,k)=>({o,k})).filter(x=>!x.o.off),tsg=sg.map((o,k)=>({o,k})).filter(x=>x.o.off);
if(onlyLate){
if(fi>=0&&fi!==sel&&plans[fi].arr<=st.deadline+.5)opts.push({ic:IC.route,ti:'<span class="ib">別のルートに</span><span class="ib">変更する</span>',de:`最速の${rname(fi)}なら${fmt(plans[fi].arr)}に着き、間に合います。`,btn:big(`data-r="${fi}"`,'このルートに変更する'),sub:'いちばん速い道に変えて、到着を早めます。'});
}else{
if(best!==sel){const x=diff(cur,plans[best]),d=Math.round((routes[best].T-routes[sel].T)/60),tm=d>=1?`約${d}分遠回りですが、`:d<=-1?`約${-d}分早く着き、`:'かかる時間はほぼ同じで、';
opts.push({ic:IC.route,ti:'<span class="ib">別のルートに</span><span class="ib">変更する</span>',de:`${rname(best)}は${tm}会議中の通信がより安定する見込みです。${x?`<small>${x}</small>`:''}`,btn:big(`data-r="${best}"`,'このルートに変更する'),sub:'会議中の通信がより安定する道に変えます。'})}
else if(rsg.length)opts.push({ic:IC.route,ti:'<span class="ib">別のルートに</span><span class="ib">変更する</span>',de:`${esc(sgTxt(rsg[0].o))}と、${sgRes(rsg[0].o)}です。`,btn:big(`data-s="${rsg[0].k}"`,'このルートに変更する'),sub:'会議中の通信がより安定する道に変えます。',body:olist(rsg)});
if(tsg.length)opts.push({ic:IC.clock,ti:'<span class="ib">出発時刻を</span><span class="ib">変更する</span>',de:`${esc(sgTxt(tsg[0].o))}と、${sgRes(tsg[0].o)}です。`,btn:big(`data-s="${tsg[0].k}"`,'この時刻に変更する'),sub:'会議時間と通信が不安定な区間が重ならないように調整します。',body:olist(tsg)});
if(spot){const arr2=cur.arr+Math.max(0,topG.mt.e-spot.t),
tx=spot.ex?`弱い区間（${fmt(topG.a)}ごろから）は高速道路の上です。高速道路では止まれないので、手前のサービスエリアやパーキングエリアに入って参加する方法があります。到着は、止まっていた時間のぶん遅くなります。`
:`${fmt(spot.t)}ごろに通る${spot.road?`<b>${esc(spot.road)}</b>`:'道'}<span data-town="${spot.ll.join(',')}"></span>のあたりは、通信が安定している見込みです。${esc(topG.mt.n)}の間、近くの駐車場など安全に止められる場所で参加すると、弱い区間（${fmt(topG.a)}〜${fmt(topG.b)}）を会議中に通らずにすみます。会議が終わってから走り出すと、到着は${fmt(arr2)}ごろになります${arr2>st.deadline+.5?`（${fmt(st.deadline)}には間に合いません）`:''}。`,
sb=`<button type="button" class="outline" data-stop>${spot.ex?'弱い区間を地図で見る':'地図で場所を見る'}${IC.chev}</button>`;
opts.push({ic:IC.pin,ti:'<span class="ib">会議場所を</span><span class="ib">変更する</span>',de:tx,btn:big('data-stop',spot.ex?'弱い区間を地図で見る':'地図で場所を見る'),sub:'近くの通信が安定した場所で会議に参加することを検討します。',body:`<p>${tx}</p>${sb}`})}
}
// おすすめの案（いちばん上のカード）にしても弱い区間が残る会議には、時間をずらす候補を出す。
// 候補は5分きざみで、その道のうえで安定している時間・出発前・到着後から、ほかの会議と重ならないものをえらぶ
{const after=onlyLate?cur:best!==sel?plans[best]:rsg.length?rsg[0].o.p:tsg.length?tsg[0].o.p:cur;
const left=st.meetings.filter(m=>weakOf(after,m).t>=.25).sort((x,y)=>x.s-y.s);
if(left.length){
const busy=(a,b,me)=>st.meetings.some(o=>o!==me&&o.e>a&&o.s<b),calm=(a,b)=>!after.ev.some(e=>(e.l==='warn'||e.l==='bad')&&e.b>a&&e.a<b);
const slots=m=>{const d=m.e-m.s,out=[];
let t=Math.ceil((m.s+1)/5)*5;for(;t+d<=after.arr;t+=5)if(calm(t,t+d)&&!busy(t,t+d,m)){out.push({m,s:t,e:t+d,k:'移動中も安定'});break}
if(!out.length){t=Math.ceil((after.arr+1)/5)*5;while(busy(t,t+d,m))t+=5;out.push({m,s:t,e:t+d,k:'到着後'})}
for(let u=Math.floor((m.s-1)/5)*5;u>=after.dep-60;u-=5)if(calm(u,u+d)&&!busy(u,u+d,m)){out.push({m,s:u,e:u+d,k:u+d<=after.dep?'出発前':u<after.dep?'出発前から':'移動中も安定'});break}
return out};
// その会議をいちばん安定させる案にしたとき、かわりに弱くなる会議（重要な会議を先に）
const rival=m=>{let bp=null,bt=1e9;for(const p of cands){const t=weakOf(p,m).t;if(t<bt-.01||(Math.abs(t-bt)<=.01&&bp&&p.score<bp.score)){bt=t;bp=p}}
return bp?st.meetings.filter(o=>o!==m&&weakOf(bp,o).t>weakOf(after,o).t+.25).sort((x,y)=>prk(y)-prk(x)||x.s-y.s)[0]:null};
const blocks=left.map(m=>{const x=weakOf(after,m),what=(x.b>.02?`止まりそう ${durTxt(x.b)}`:'')+(x.b>.02&&x.w>.02?'・':'')+(x.w>.02?`不安定 ${durTxt(x.w)}`:''),sl=slots(m);
const btns=sl.map(o=>{moves.push(o);return`<button type="button" class="outline" data-mv="${moves.length-1}"><span>${fmt(o.s)}〜${fmt(o.e)}にして試す</span><small>${o.k}</small></button>`}).join('');
return{m,sl,tx:`${after===cur?'今の計画では':'おすすめの案にしても'}、${what}が残ります。${canAvoid(m)?(rv=>rv?`この会議を安定させる案にすると、今度は「${esc(rv.n)}」（優先 ${rv.pr||'中'}）が不安定になります。`:'ほかの会議を優先すると、この会議に重なりが残ります。')(rival(m)):'どのルートでも、出発を前後にずらしても避けられません。'}`,btns}});
const b0=blocks[0],k0=moves.indexOf(b0.sl[0]);
opts.push({ic:IC.cal,ti:'<span class="ib">会議の時間を</span><span class="ib">変更する</span>',de:`${esc(b0.m.n)}（${fmt(b0.m.s)}–${fmt(b0.m.e)}）：${b0.tx}`,btn:big(`data-mv="${k0}"`,`${fmt(b0.sl[0].s)}〜${fmt(b0.sl[0].e)}にして試す`),sub:'どうしても不安定になる会議は、時間をずらす方法があります。',
body:blocks.map(b=>`<div class="mv"><b>${esc(b.m.n)}（${fmt(b.m.s)}–${fmt(b.m.e)}）</b><span>${b.tx}</span><div class="mvb">${b.btns}</div></div>`).join('')+'<p class="tip">押すと、その時間に変えた場合の予報を試せます。</p>'});
}}
mvList=moves;
if(opts.length){
sh+=`<h3 class="subhead">${IC.spark}おすすめの対応</h3>`+prim(opts[0].ic,opts[0].ti,opts[0].de,opts[0].btn)
+opts.slice(1).map(o=>optc(o.ic,o.ti,o.sub,o.body||`<p>${o.de}</p>${o.btn.replace('go big','outline')}`)).join('');
}else{
sh+='<p class="tip">ルートや出発時刻を変えても、今より良くなる案は見つかりませんでした。</p>';
if(bad.length){const c=[...bad].sort((x,y)=>(y.b-y.a)-(x.b-x.a))[0];sh+=`<p class="tip">${fmt(c.a)}〜${fmt(c.b)}を相手に説明してもらう時間にする、資料を出発前に送っておく、といった段取りで備えられます。</p>`}
}
}
$('#sug').innerHTML=sh;
if(spot&&!spot.ex){const key=spot.ll.join(',');hintOf(spot.ll).then(h=>{const el=$('#sug [data-town]'),t=(h||'').split(' ')[1];if(el&&el.dataset.town===key&&t)el.textContent=`（${t} 付近）`})}
$('#sug').onclick=e=>{
const r=e.target.closest('[data-r]');if(r){sel=+r.dataset.r;userPicked=true;render();return}
if(e.target.closest('[data-go]')){const p=$('#pick'),b1=p.querySelector('button');p.scrollIntoView({block:'center'});if(b1)b1.focus({preventScroll:true});return}
if(e.target.closest('[data-stop]')&&spot){$('#map').scrollIntoView({block:'center'});map.setView(spot.ll,Math.max(map.getZoom(),14));setTimeout(()=>segInfo(spot.idx,L.latLng(spot.ll)),400);return}
const mv=e.target.closest('[data-mv]');if(mv&&mvList[+mv.dataset.mv]){const x=mvList[+mv.dataset.mv];x.m.s=x.s;x.m.e=x.e;renderMeetings();refresh(true,true);return}
const b=e.target.closest('[data-s]');if(!b)return;const o=sg[+b.dataset.s],keep=routes[o.p.i];userPicked=true;st.depart=o.p.dep;pickRoutes(keep);save();render()};
const a0=Math.min(cur.dep,...st.meetings.map(m=>m.s))-5,b0=Math.max(cur.arr,...st.meetings.map(m=>m.e))+5,pc=m=>((m-a0)/(b0-a0)*100).toFixed(2);
const step=[10,15,20,30,60,120,180].find(x=>(b0-a0)/x<=6)||240;let ax='';
for(let m=Math.ceil(a0/step)*step;m<=b0;m+=step)ax+=`<span style="left:${pc(m)}%">${fmt(m)}</span>`;
$('#axis').innerHTML=ax;
// 1本の帯：会議を上に並べ、その下に道の電波の色。細かすぎる切れ目は見やすくまとめる（櫛のようにならないように）
const span=b0-a0,blocks=[];
for(const e of cur.ev){const q=blocks[blocks.length-1];if(q&&q.l===e.l&&e.a-q.b<.3)q.b=Math.max(q.b,e.b);else blocks.push({a:e.a,b:e.b,l:e.l})}
// 細かすぎる区間（帯の幅の2.5%未満）をまとめる。短い「安定」「データなし」のすき間は、となりの悪い方に入れる。
// 短い弱い区間は、となりも弱いときだけまとめ、ひとつだけのときは消さずに太さだけ足して描く（危ない所を消さない）
const SEV={ok:0,na:1,warn:2,bad:3},thr=span*.025,W=x=>x.b-x.a;
for(;;){let k=-1,d=thr;blocks.forEach((x,i)=>{if(W(x)<d&&blocks.length>1){const p=blocks[i-1],n=blocks[i+1];if(SEV[x.l]<2||(p&&SEV[p.l]>=2)||(n&&SEV[n.l]>=2)){d=W(x);k=i}}});if(k<0)break;
const x=blocks[k],p=blocks[k-1],n=blocks[k+1],t=!p?n:!n?p:(SEV[p.l]>SEV[n.l]||(SEV[p.l]===SEV[n.l]&&W(p)>=W(n)))?p:n;
if(SEV[x.l]>SEV[t.l])t.l=x.l;t.a=Math.min(t.a,x.a);t.b=Math.max(t.b,x.b);blocks.splice(k,1);
for(let i=1;i<blocks.length;i++)if(blocks[i].l===blocks[i-1].l){blocks[i-1].b=blocks[i].b;blocks.splice(i,1);i--}}
const lanes=[];const mbars=[...st.meetings].sort((x,y)=>x.s-y.s).map(m=>{let L=lanes.findIndex(e=>e<=m.s);if(L<0){L=lanes.length;lanes.push(0)}lanes[L]=m.e;return{m,L}});
let tl=`<div class="mlane" style="height:${Math.max(1,lanes.length)*14}px">${mbars.map(({m,L})=>`<button type="button" class="mbar${m.pr==='高'?' hi':m.pr==='低'?' lo':''}" style="left:${pc(m.s)}%;width:${(pc(m.e)-pc(m.s)).toFixed(2)}%;top:${L*14}px" data-mn="${st.meetings.indexOf(m)}" aria-label="${esc(m.n)} ${fmt(m.s)}から${fmt(m.e)}"></button>`).join('')}</div>`;
tl+=`<div class="track rbar tap">${blocks.map(e=>{let a=e.a,b=e.b;if(SEV[e.l]>=2&&b-a<thr){const c=(a+b)/2;a=c-thr/2;b=c+thr/2}return`<div class="blk l-${e.l}" style="left:${pc(a)}%;width:${(pc(b)-pc(a)).toFixed(2)}%"></div>`}).join('')}</div>`;
const hasNa=blocks.some(e=>e.l==='na');
$('#tl').innerHTML=tl;
$('#tlLeg').innerHTML=`<span><i class="dot mt"></i>予定</span><span><i class="dot l-ok"></i>安定</span><span><i class="dot l-warn"></i>不安定</span><span><i class="dot l-bad"></i>止まりそう</span>${hasNa?'<span><i class="dot l-na"></i>データなし</span>':''}`;
// 帯を押すと、その弱い区間の時間だけ。会議の帯を押すと、会議の名前と時間
const wr=runsOf(cur.ev);
$('#tl').onclick=e=>{const box=$('#tl'),old=box.querySelector('.tltip');if(old)old.remove();
const mb=e.target.closest('.mbar'),tr=e.target.closest('.rbar');if(!mb&&!tr)return;
const el=mb||tr,rr=el.getBoundingClientRect(),br=box.getBoundingClientRect();let txt,cls='',cx;
if(mb){const m=st.meetings[+mb.dataset.mn];txt=`${m.n}　${fmt(m.s)}–${fmt(m.e)}`;cx=rr.left-br.left+rr.width/2}
else{const m=a0+Math.min(1,Math.max(0,(e.clientX-rr.left)/rr.width))*span;let hit=null,bd=1e9;for(const r of wr){const d=m<r.a?r.a-m:m>r.b?m-r.b:0;if(d<bd){bd=d;hit=r}}
if(!hit||bd>span*.04)return;txt=`${tspan(hit)}　${hit.l==='bad'?'止まりそう':'不安定'}`;cls=hit.l;cx=rr.left-br.left+((Math.max(hit.a,a0)+Math.min(hit.b,b0))/2-a0)/span*rr.width}
const tip=document.createElement('div');tip.className='tltip '+cls;tip.textContent=txt;box.appendChild(tip);
const w=tip.offsetWidth;tip.style.left=Math.min(box.clientWidth-w,Math.max(0,cx-w/2))+'px';tip.style.top=(rr.top-br.top-tip.offsetHeight-6)+'px'};
drawMap();
}
function renderMeetings(){
$('#mts').innerHTML=st.meetings.map((m,i)=>`<div class="row" data-i="${i}"><input class="nm" type="text" id="mn${i}" value="${esc(m.n)}" aria-label="会議名"><input type="time" id="ms${i}" value="${fmt2(m.s)}" aria-label="開始"><input type="time" id="me${i}" value="${fmt2(m.e)}" aria-label="終了"><label class="prsel">優先<select id="mi${i}" aria-label="優先順位">${['高','中','低'].map(v=>`<option${(m.pr||'中')===v?' selected':''}>${v}</option>`).join('')}</select></label><button class="ghost" type="button" data-del="${i}">削除</button></div>`).join('');
}
const dataNote=()=>meta&&meta.quarter?'':'（通信の実測データはまだ入っていません）';
let gFactor=1,gRows=null;   // gRows：道ごとに調べられなかったときに使う、出発時刻ごとの比（全体の真ん中の値）
// 最後の段階：自分で探して選んだ候補だけを、Googleの混雑予測で確かめる（Googleを使うのはここだけ）。
// 候補の道の上に通過点を置いてGoogleに走らせ、混雑を入れた所要時間をもらう。道の形は自分の探した道のまま、時間だけを直す
const viaOf=(A,n)=>{const P=A.P,D=A.D,out=[];for(let k=1;k<=n;k++){const d=D*k/(n+1);let i=0;while(i<P.length-1&&P[i].d<d)i++;const p=P[Math.max(0,i-1)],q=P[Math.min(P.length-1,i+1)];
out.push({ll:P[i].ll,h:Math.round((Math.atan2((q.ll[1]-p.ll[1])*Math.cos(p.ll[0]*Math.PI/180),q.ll[0]-p.ll[0])*180/Math.PI+360)%360)})}return out};
// A の道のうち、G の道と重なっている割合（200mのます目で見る）
const overlap=(A,G)=>{const g=gridOf(G,200);let c=0;for(let i=1;i<A.P.length;i++){const [x,y]=cell(A.P[i].ll,200);let n=false;for(let u=-1;u<=1&&!n;u++)for(let v=-1;v<=1;v++)if(g.has((x+u)+','+(y+v))){n=true;break}if(n)c+=A.P[i].d-A.P[i-1].d}return c/Math.max(1,A.D)};
const scaleA=(A,r)=>{if(!(r>0)||r===1)return;for(const p of A.P)p.t*=r;A.T*=r};
async function googleFinish(a,b,id){
if(gTried)await gTried;
if(!GG.active||!routes.length)return 0;
holding=false;pickRoutes(userPicked||nav.on?routes[sel]:null);   // 確かめる候補を選ぶ（画面にはまだ出さない）
status('最後に、選んだ候補の所要時間をGoogleの混雑予測で確かめています…');
const list=routes.slice(0,4),ratios=[];let n=0;
for(const A of list){
if(A.gRoute){n++;continue}                        // Googleの道は、時間もはじめからGoogleのもの
let r=null;try{r=await GG.times(a,b,st.depart,viaOf(A,9),st.toll===false)}catch(e){r=null}
if(id!==gen)return 0;
const x=r&&r[0];
if(x&&x.T>0&&Math.abs(x.D-A.D)<=A.D*.08+500){const v=x.T/A.T;scaleA(A,v);A.g=true;ratios.push(v);n++}
}
if(!n)return 0;
ratios.sort((x,y)=>x-y);gFactor=ratios[ratios.length>>1];
for(const A of all)if(!A.g)scaleA(A,gFactor);           // 確かめていない候補は、確かめた候補の真ん中の比で直す
// 出発を前後にずらしたときの混雑の違い：いちばん速い候補で調べ、ほかの候補にも同じ比を使う
const F=list.reduce((m,A)=>A.T<m.T?A:m,list[0]),vs=viaOf(F,9),base=st.depart,rows=[[base,1]];
for(const o of[-20,-10,10,20]){
let r=null;try{r=await GG.times(a,b,base+o,vs,st.toll===false)}catch(e){r=null}
if(id!==gen)return 0;
const x=r&&r[0];if(x&&x.T>0&&Math.abs(x.D-F.D)<=F.D*.08+500)rows.push([base+o,x.T/F.T]);
}
gRows=rows.length>1?rows.sort((x,y)=>x[0]-y[0]):null;
for(const A of all)A.tf=gRows;
const keep=userPicked||nav.on?routes[sel]:null;
pickRoutes(keep);if(nav.on){drawMap();renderNav()}else render();
return n;
}
// スマホのGoogleマップに渡す点（9か所まで）。Googleがふつうに選びそうな道（道順サービスが最初に返した最速の道）と、
// 選んでいる道が分かれているところを探し、分かれている区間に点を置く。分かれていなければ点は置かない
// 候補になる点：分かれている区間ごとに、真ん中・少し手前・少し先…と置き場所の候補をいくつか持っておく
function wpCands(A){
const F=all[0];if(!A||!F||A===F||A.D<2000)return[];
const g=gridOf(F,200),near=ll=>{const [a,b]=cell(ll,200);for(let i=-1;i<=1;i++)for(let j=-1;j<=1;j++)if(g.has((a+i)+','+(b+j)))return true;return false};
const runs=[];let cur=null;
for(let i=0;i<A.P.length;i++){const off=!near(A.P[i].ll);if(off){if(!cur)cur={i0:i,i1:i};else cur.i1=i}else if(cur){runs.push(cur);cur=null}}
if(cur)runs.push(cur);
const R=runs.map(r=>({d0:A.P[r.i0].d,d1:A.P[r.i1].d})).filter(r=>r.d1-r.d0>=300).sort((x,y)=>(y.d1-y.d0)-(x.d1-x.d0)).slice(0,12);
// 分かれている区間が9つより少ないときは、長い区間（4km以上）を半分に分けて、1つの区間に点を2つ以上置く（長い区間の途中でGoogleが別の道へ行かないように）
while(R.length<9){R.sort((x,y)=>(y.d1-y.d0)-(x.d1-x.d0));const r=R[0];if(!r||r.d1-r.d0<4000)break;const m=(r.d0+r.d1)/2;R.splice(0,1,{d0:r.d0,d1:m},{d0:m,d1:r.d1})}
R.sort((x,y)=>(y.d1-y.d0)-(x.d1-x.d0));
const idx=d=>{let i=0;while(i<A.P.length-1&&A.P[i].d<d)i++;return i};
for(const r of R){r.i0=idx(r.d0);r.i1=Math.max(r.i0,idx(r.d1))}
return R.map(r=>[.5,.3,.7,.15,.85].map(f=>{const m=A.P[r.i0].d+f*(A.P[r.i1].d-A.P[r.i0].d);let i=r.i0;while(i<r.i1&&A.P[i].d<m)i++;return{ll:A.P[i].ll,d:A.P[i].d}}));
}
function phoneWps(A){
if(A&&A.wpOk)return A.wpOk.map(w=>w.ll);
return wpCands(A).slice(0,9).map(c=>c[0]).sort((x,y)=>x.d-y.d).map(w=>w.ll);
}
// 置いた点を「立ち寄り先」としてGoogleに通してもらい、区間の距離がこちらの道とほぼ同じか確かめる。
// 点が高速道路の反対車線などに乗ると、Googleはそこへ行くために大回り（Uターン）するので、その点は置き場所を変える。
// 何度か変えても大回りが消えないときは、点を置かない（Googleの道で行くほうが、大回りよりまし）
async function checkWps(A){
if(!A||A.wpOk)return;
const C=wpCands(A);if(!C.length){A.wpOk=[];return}
if(!GG.active||!GG.can||!GG.can('routes'))return;
const a=A.P[0].ll,b=A.P[A.P.length-1].ll;
let pick=C.slice(0,9).map((c,k)=>({k,j:0})),spare=pick.length;
for(let t=0;t<5&&pick.length;t++){
const ws=pick.map(p=>Object.assign({p},C[p.k][p.j])).sort((x,y)=>x.d-y.d);
let L=null;try{L=await GG.legs(a,b,ws.map(w=>w.ll))}catch(e){L=null}
if(!L||L.length!==ws.length+1)return;          // 確かめられなかった：今の点のまま
const ds=[0,...ws.map(w=>w.d),A.D],bad=new Set();
L.forEach((g,i)=>{const o=ds[i+1]-ds[i];if(g>o*1.08+800){if(i>0)bad.add(ws[i-1].p);if(i<ws.length)bad.add(ws[i].p)}});
if(!bad.size){A.wpOk=ws.map(w=>({ll:w.ll,d:w.d}));return}
for(const p of bad){p.j++;if(p.j>=C[p.k].length){if(spare<C.length){p.k=spare++;p.j=0}else pick=pick.filter(x=>x!==p)}}
}
A.wpOk=[];
}
// スマホのGoogleマップで開くリンク（公式の書き方。アプリで開ける）
function phoneUrl(A){
const enc=encodeURIComponent,org=st.from==='現在地'&&st.fromLL?st.fromLL.join(','):st.from,wp=phoneWps(A);
return`https://www.google.com/maps/dir/?api=1&origin=${enc(org)}&destination=${enc(st.to)}&travelmode=driving`+(wp.length?'&waypoints='+enc(wp.map(p=>p[0].toFixed(5)+','+p[1].toFixed(5)).join('|')):'');
}
// QRコード：運転する人のスマホのカメラで読むと、Googleマップでこのルートが開く
async function showQR(){
const A=routes[sel];if(!A||!window.qrcode)return;
const nm=rname(sel);
$('#qrRoute').textContent=`${nm}　${st.from} → ${st.to}`;
const d=$('#qr');if(!d.open){if(d.showModal)d.showModal();else d.setAttribute('open','')}
if(!A.wpOk){$('#qrBox').innerHTML='<p class="qrwait">Googleマップで同じ道になるか確かめています…</p>';await checkWps(A)}
if(routes[sel]!==A||!d.open)return;
const url=phoneUrl(A),q=qrcode(0,'L');q.addData(url);q.make();
$('#qrBox').innerHTML=q.createSvgTag({cellSize:6,margin:3,scalable:true});
const svg=$('#qrBox svg');if(svg){svg.setAttribute('role','img');svg.setAttribute('aria-label','Googleマップで'+nm+'を開くQRコード')}
$('#gmap').href=url;
}
async function run(){
const id=++gen,go=$('#go');go.disabled=true;userPicked=false;holding=true;
try{
status('場所を探しています…');
let a;
if(st.from==='現在地')a=st.fromLL||(st.fromLL=await getPos());
else{const cached=geoCache[st.from];a=await geocode(st.from);if(!cached&&!geoCache[st.to])await sleep(1100)}
const b=await geocode(st.to);
status('道順を調べています…');
gFactor=1;gRows=null;
const rs=await osrm([a,b],3);
if(id!==gen)return;
// いちばん速い道は、Googleが選ぶ道をそのまま使う（運転する人がGoogleマップで開いても同じ道になる）。Googleが使えないときは今まで通り
let gr=null;
if(gTried)await gTried;
if(GG.active){try{gr=await GG.routes(a,b,st.depart,true,st.toll===false)}catch(e){gr=null}if(id!==gen)return}
dest=b;estCache.clear();
if(st.from!=='現在地')remember(st.from,a);remember(st.to,b);
all=await Promise.all(rs.map(analyse));
// Googleが出す道（最大3本。Googleマップを開いたときに出てくるのと同じ候補）を最初の候補にする。道順サービスの道は、Googleが使えないときの予備
if(gr&&gr.length){const Gs=await Promise.all(gr.slice(0,3).map(analyse));for(const G of Gs){G.g=true;G.gRoute=true}all=Gs}
pickRoutes(null);
{const bb=L.latLngBounds(routes[sel].P.map(p=>p.ll)),fo={paddingTopLeft:[40,60],paddingBottomRight:[40,40]};
map.fitBounds(bb,fo);
// 前の拡大・縮小の動きの途中だと、上の指示が効かないことがあるので、少しあとで確かめて合わせ直す
setTimeout(()=>{if(id===gen&&!nav.on&&!map.getBounds().contains(bb))map.fitBounds(bb,Object.assign({animate:false},fo))},700)}
render();
go.disabled=false;
const nb=all.length,hasRoads=!!(router&&await router.init()),kept=()=>userPicked||nav.on?routes[sel]:null;
const show=()=>{pickRoutes(kept());if(nav.on){drawMap();renderNav()}else render()};
let tuns=null,nd=0,own=hasRoads,skipped=false;
// 大きな道の地図があれば、トンネルは先に分かる。最速の道だけで通信が足りているなら、ほかの道順は探さない
const exact=hasRoads&&(router.stats().index.v||1)>=2;
if(exact){tuns=await findTunnels(all);if(id!==gen)return;if(tuns){applyTunnels(all,tuns);show()}}
// まず最初の候補（Googleの道、なければ道順サービスの道）の中に、時間内で会議中に止まらず、弱いところもわずかな道があるかを見る。
// あれば、自分で道を探すのはやめる。無いときだけ、通信を重さに入れて自分で探す
if(!exact){status('トンネルを調べています…');tuns=await findTunnels(all);if(id!==gen)return;if(tuns)applyTunnels(all,tuns)}
const alw=allowMin();
const good=all.filter(A=>(A.T-Tfast)/60<=alw+.5).some(A=>{const p=planOf(A,st.depart);return!p.stall&&p.cost<3});
if(good)skipped=true;
else{
nd=hasRoads?await ownRoutes(a,b,id):-1;
if(id!==gen)return;
own=nd>=0;
if(!own)nd=await detours(a,b,id);
if(id!==gen)return;
if(nd>0)show();
status('トンネルを調べています…');
tuns=await findTunnels(all);
if(id!==gen)return;
if(tuns){applyTunnels(all,tuns);show()}
}
const viaG=await googleFinish(a,b,id);if(id!==gen)return;
if(holding||!viaG){holding=false;show()}       // Googleで確かめられなかったときも、ここで候補を出す
const n=routes.length;
const gNote=viaG?`最後に、候補${viaG}本の所要時間をGoogleの混雑予測で確かめました。`:'';
const head=gNote+(skipped?'最速の道で、会議中の通信は安定しそうです。ほかの道順は探していません。'
:nd>0?`${own?'通信を重さに入れて自分で探した道順':'回り道の候補'}${nd}本を、最速の道と比べました。`+(n>1?`時間が延びるぶん通信がはっきり良くなる道だけを出しています（${n}本）。`:'最速の道より通信がはっきり良くなる道は無かったので、最速の道だけを出しています。')
:`最速の道のほかに、比べられる道順は見つかりませんでした。`);
void head;   // 調べ終わったら、長い説明は出さない。困ったことがあったときだけ短く出す
status((tuns?'':'トンネルの情報は取れませんでした。')+dataNote().replace(/^（|）$/g,''));$('#status').dataset.done='1';
}catch(e){if(id===gen){holding=false;if(all.length){pickRoutes(null);render()}}if(id===gen)status(e.message||'うまく調べられませんでした。少し待ってからもう一度押してください。',true)}
go.disabled=false;
}

/* ---------- ナビ ---------- */
function speak(t){
if(!st.voice||!('speechSynthesis' in window))return;
try{const u=new SpeechSynthesisUtterance(t);u.lang='ja-JP';speechSynthesis.cancel();speechSynthesis.speak(u)}catch(e){}
}
let toastT=0;
function toast(t){const el=$('#nvToast');el.textContent=t;el.hidden=false;clearTimeout(toastT);toastT=setTimeout(()=>{el.hidden=true},5000)}
function snap(A,ll,from){
const P=A.P,kx=Math.cos(ll[0]*Math.PI/180)*111320,ky=110540;let best={dist:1e9,i:0,f:0,ll};
const scan=(a,b)=>{for(let i=a;i<b;i++){
const p=P[i].ll,q=P[i+1].ll,ax=(p[1]-ll[1])*kx,ay=(p[0]-ll[0])*ky,dx=(q[1]-p[1])*kx,dy=(q[0]-p[0])*ky,l2=dx*dx+dy*dy;
let f=l2?-(ax*dx+ay*dy)/l2:0;f=Math.max(0,Math.min(1,f));
const dd=Math.hypot(ax+f*dx,ay+f*dy);
if(dd<best.dist)best={dist:dd,i,f,ll:[p[0]+(q[0]-p[0])*f,p[1]+(q[1]-p[1])*f]};
}};
scan(Math.max(0,from-3),Math.min(P.length-1,from+250));
if(best.dist>60)scan(0,P.length-1);
return best;
}
function drawCar(){
carLayer.clearLayers();
if(!nav.show)return;
if(!nav.sim&&nav.acc>15)L.circle(nav.pos,{radius:nav.acc,color:MC.acc,weight:1,fillOpacity:.08,interactive:false}).addTo(carLayer);
L.marker(nav.show,{interactive:false,zIndexOffset:1000,icon:L.divIcon({className:'',iconSize:[34,34],iconAnchor:[17,17],html:`<div class="car" style="transform:rotate(${Math.round(nav.brg)}deg)"><svg viewBox="0 0 24 24" width="34" height="34"><circle cx="12" cy="12" r="11.5" fill="#fff"/><path d="M12 4l6.5 15-6.5-3.6L5.5 19z" fill="${MC.acc}"/></svg></div>`})}).addTo(carLayer);
}
function renderNav(){
if(!nav.on||!routes.length)return;
const A=routes[sel],now=clock(),ev=events(A,nav.tp,now),conf=conflicts(ev),cur=ev[0]||{l:'na',why:''};
const pill=$('#nvNow');pill.className='pill l-'+cur.l;pill.textContent='いま：'+LV[cur.l];
const mtNow=st.meetings.find(m=>now>=m.s&&now<m.e);
$('#nvMeet').textContent=mtNow?`${mtNow.n}の時間`:'';
const left=Math.max(0,A.T-nav.tp)/60;
$('#nvEta').textContent=nav.done?`${fmt(now)}着`:`${fmt(now+left)}着・残り${Math.ceil(left)}分・${((A.D-nav.d)/1000).toFixed(1)}km`;
const nx=$('#nvNext');let hot=false,txt;
const inMeet=e=>conf.find(c=>c.ev===e),label=e=>e.tn?e.why:'通信の弱い区間';
if(nav.done)txt='目的地に着きました。おつかれさまでした。';
else if(cur.l==='warn'||cur.l==='bad'){const c=inMeet(cur);hot=!!c;txt=`いま${label(cur)}です（${LV[cur.l]}・あと${durTxt(cur.b-now)}）${c?`／${c.mt.n}と重なっています`:''}`}
else{
const e=ev.slice(1).find(x=>x.l==='warn'||x.l==='bad');
if(e){const c=inMeet(e);hot=!!c&&e.l==='bad';txt=`あと${durTxt(e.a-now)}で${label(e)}（${durTxt(e.b-e.a)}・${LV[e.l]}）${c?`／${c.mt.n}と重なります`:''}`}
else txt=ev.some(x=>x.l==='na')?'この先に止まりそうな区間はありません（測定データのない区間があります）':'この先、目的地まで安定しそうです';
}
nx.textContent=txt;nx.className=hot?'hot':'';
const W=20,pc=m=>Math.max(0,Math.min(100,(m-now)/W*100));
$('#nvStrip').innerHTML=ev.filter(e=>e.a<now+W).map(e=>`<div class="blk l-${e.l}" style="left:${pc(e.a).toFixed(2)}%;width:${(pc(e.b)-pc(e.a)).toFixed(2)}%"></div>`).join('');
$('#nvMrow').innerHTML=st.meetings.filter(m=>m.e>now&&m.s<now+W).map(m=>`<i class="${m.imp?'':'sub'}" style="left:${pc(m.s).toFixed(2)}%;width:${(pc(m.e)-pc(m.s)).toFixed(2)}%" title="${esc(m.n)}"></i>`).join('');
if(!nav.done){
const next=A.steps.find(s=>s.d>nav.d+8&&s.type!=='depart')||A.steps[A.steps.length-1],dm=Math.max(0,next.d-nav.d),k=A.steps.indexOf(next);
$('#nvDist').textContent=distTxt(dm);
$('#nvTxt').textContent=next.text+(next.type!=='arrive'&&(next.name||next.ref)?`（${next.name||next.ref}）`:'');
$('#nvArrow').style.transform=`rotate(${next.type==='arrive'?0:(ANG[next.mod]||0)}deg)`;
if(dm<=60&&!nav.spoken.has(k+'n')){nav.spoken.add(k+'n');nav.spoken.add(k+'f');speak('まもなく、'+next.text)}
else if(dm<=400&&dm>120&&!nav.spoken.has(k+'f')){nav.spoken.add(k+'f');speak(`およそ${Math.round(dm/100)*100}メートル先、${next.text}`)}
const up=ev.slice(1).find(x=>(x.l==='warn'||x.l==='bad')&&x.a-now<=1);
if(up&&!nav.alerted.has(up.i)&&(up.l==='bad'||inMeet(up))){
nav.alerted.add(up.i);
try{navigator.vibrate&&navigator.vibrate([200,100,200])}catch(e){}
speak(`まもなく、通信が${up.l==='bad'?'止まりそうな':'不安定な'}区間です`);
const nb=$('#navBot');nb.classList.add('alert');setTimeout(()=>nb.classList.remove('alert'),6000);
}
}
const card=$('#nvAltCard');card.hidden=!nav.alt;
if(nav.alt)$('#nvAltTxt').textContent=`別のルートにすると、${nav.alt.sc===0?'会議中は安定しそうです':'止まりそうな時間が減ります'}（到着は${nav.alt.dt>=.5?Math.round(nav.alt.dt)+'分遅く':nav.alt.dt<=-.5?Math.round(-nav.alt.dt)+'分早く':'ほぼ同じに'}なります）`;
$('#nvVoice').textContent=st.voice?'音声 入':'音声 切';$('#nvVoice').setAttribute('aria-pressed',st.voice);
$('#nvSpeed').textContent=nav.speed+'倍速';
if(nav.tick%20===0)drawMeetings(now-nav.tp/60);
nav.tick++;
}
function onPos(lat,lon,acc){
if(!nav.on||nav.busy||nav.done||!routes.length)return;
const A=routes[sel],P=A.P,ll=[lat,lon],s=snap(A,ll,nav.i);
nav.pos=ll;nav.acc=acc||0;
if(!nav.sim&&s.dist>70&&nav.acc<80){
nav.off++;nav.show=ll;
if(nav.off>=3&&Date.now()-nav.lastRe>15000){reroute(ll);return}
}else{
nav.off=0;nav.i=s.i;
const a=P[s.i],b=P[s.i+1]||a;
nav.tp=a.t+(b.t-a.t)*s.f;nav.d=a.d+(b.d-a.d)*s.f;nav.show=s.ll;
if(dist(a.ll,b.ll)>.5)nav.brg=bearing(a.ll,b.ll);
}
drawCar();
if(nav.follow)map.setView(nav.show,Math.max(map.getZoom(),15),{animate:true,duration:.35});
if(A.D-nav.d<35){nav.done=true;clearInterval(nav.timer);$('#nvDist').textContent='到着';$('#nvTxt').textContent='目的地に着きました';speak('目的地に到着しました')}
renderNav();
if(!nav.sim&&!nav.done&&Date.now()-nav.lastAlt>180000)reconsider(false);
}
async function reroute(ll){
if(!dest)return;
nav.busy=true;nav.lastRe=Date.now();$('#nvTxt').textContent='ルートを引き直しています…';
try{
const rs=await osrm([ll,dest],false),As=await Promise.all(rs.map(analyse));
gen++;all=[As[0]];routes=[As[0]];sel=0;Tfast=As[0].T;Object.assign(nav,{i:0,tp:0,d:0,off:0,alt:null,tick:0});nav.spoken.clear();nav.alerted.clear();
drawMap();speak('ルートを引き直しました');
findTunnels([As[0]]).then(t=>{if(t&&routes[0]===As[0]){applyTunnels(routes,t);drawMap();renderNav()}});
}catch(e){toast('ルートを引き直せませんでした。電波の良いところでもう一度試します。')}
nav.busy=false;renderNav();
}
async function reconsider(manual){
if(nav.sim){if(manual)toast('デモ走行中はルートを選び直せません。');return}
if(!nav.pos||!dest||nav.busy)return;
nav.lastAlt=Date.now();
const A=routes[sel],now=clock(),curScore=score(conflicts(events(A,nav.tp,now)));
if(!manual&&curScore===0)return;
if(manual)toast('ほかのルートを調べています…');
try{
const rs=await osrm([nav.pos,dest],3),As=await Promise.all(rs.map(analyse)),tuns=await findTunnels(As);
if(tuns)applyTunnels(As,tuns);
let best=null;
for(const B of As){const sc=score(conflicts(events(B,0,clock())));if(!best||sc<best.sc-1e-9||(Math.abs(sc-best.sc)<1e-9&&B.T<best.B.T))best={B,sc}}
const leftT=A.T-nav.tp;
if(best&&(best.sc<curScore-1e-9||(manual&&best.sc<=curScore+1e-9&&best.B.T<leftT-60)))nav.alt={B:best.B,sc:best.sc,dt:(best.B.T-leftT)/60};
else{nav.alt=null;if(manual)toast('今のルートが一番よさそうです。')}
}catch(e){if(manual)toast('ほかのルートを調べられませんでした。')}
renderNav();
}
async function startNav(sim){
if(!routes.length)return;
if(!sim&&(!navigator.geolocation||!window.isSecureContext)){status('このページでは位置情報を使えません（httpsのページで開いてください）。デモ走行は使えます。',true);return}
Object.assign(nav,{on:true,sim,i:0,tp:0,d:0,off:0,alt:null,follow:true,simT:0,tick:0,pos:null,show:null,done:false,busy:false,lastAlt:Date.now()-150000});
nav.alerted.clear();nav.spoken.clear();
document.body.classList.add('nav');$('#navTop').hidden=false;$('#navBot').hidden=false;$('#nvSpeed').hidden=!sim;$('#nvAlt').hidden=sim;
$('#nvDist').textContent='';$('#nvTxt').textContent=sim?'デモ走行を始めます':'現在地を調べています…';
window.scrollTo(0,0);
setTimeout(()=>{map.invalidateSize();map.setView(routes[sel].P[0].ll,16)},60);
drawMap();renderNav();
if(st.voice)speak(sim?'デモ走行を始めます':'ナビを始めます');
if(sim){
nav.timer=setInterval(()=>{const A=routes[sel];nav.simT=Math.min(A.T,nav.simT+.4*nav.speed);const p=posAt(A,nav.simT);onPos(p[0],p[1],5)},400);
}else{
try{if(navigator.wakeLock)nav.lock=await navigator.wakeLock.request('screen')}catch(e){}
nav.watch=navigator.geolocation.watchPosition(p=>onPos(p.coords.latitude,p.coords.longitude,p.coords.accuracy),e=>{$('#nvTxt').textContent=e.code===1?'位置情報の利用が許可されていません':'現在地を取得できません。空の見える場所で少し待ってください'},{enableHighAccuracy:true,maximumAge:2000,timeout:20000});
}
}
function stopNav(){
if(nav.timer)clearInterval(nav.timer);
if(nav.watch!=null)navigator.geolocation.clearWatch(nav.watch);
try{nav.lock&&nav.lock.release()}catch(e){}
try{'speechSynthesis' in window&&speechSynthesis.cancel()}catch(e){}
Object.assign(nav,{on:false,timer:null,watch:null,lock:null,alt:null});
document.body.classList.remove('nav');$('#navTop').hidden=true;$('#navBot').hidden=true;carLayer.clearLayers();
setTimeout(()=>{map.invalidateSize();if(routes.length)map.fitBounds(L.latLngBounds(routes[sel].P.map(p=>p.ll)),{paddingTopLeft:[40,60],paddingBottomRight:[40,40]})},60);
if(/探しています|調べています/.test($('#status').textContent))status(dataNote());
render();
}

/* ---------- 操作 ---------- */
$('#search').addEventListener('submit',e=>{e.preventDefault();st.from=$('#from').value.trim();st.to=$('#to').value.trim();if(st.from!=='現在地')st.fromLL=null;save();run()});
$('#here').addEventListener('click',async()=>{
try{status('現在地を調べています…');st.fromLL=await getPos();st.from='現在地';$('#from').value='現在地';save();map.setView(st.fromLL,15);status('現在地を出発地にしました。「ルートを調べる」を押してください。')}
catch(e){status(e.message,true)}
});
$('#nowBtn').addEventListener('click',()=>{st.depart=Math.ceil(clockNow());refresh(true,true)});
$('#routes').addEventListener('click',e=>{const b=e.target.closest('[data-i]');if(b){sel=+b.dataset.i;userPicked=true;render()}});
const refresh=(keep,again)=>{if(all.length&&!nav.on)pickRoutes(keep?routes[sel]:null);save();render();
if(again&&!nav.on&&all.length&&$('#go').disabled===false)status('予定を変えました。「ルートを調べる」を押すと、この予定に合わせて道順を探し直します。')};
$('#dep').addEventListener('change',e=>{if(e.target.value){st.depart=toM(e.target.value);refresh(true,true)}});
$('#dl').addEventListener('change',e=>{if(e.target.value){st.deadline=toM(e.target.value);st.dlSet=true;refresh(userPicked,true)}});
$('#toll').addEventListener('change',e=>{st.toll=e.target.checked;save();if(all.length&&!nav.on)status('「ルートを調べる」を押すと、'+(st.toll?'有料道路も使う':'有料道路を使わない')+'道順で探し直します。')});
$('#tunnelRule').addEventListener('change',e=>{st.tunnel=e.target.value;all.forEach(classify);refresh(true,true)});
$('#baseMap').addEventListener('click',()=>{setBase('std');save()});
$('#basePhoto').addEventListener('click',()=>{setBase('photo');save()});
// ナビ中は、下のシートの高さぶんだけ地図の拡大ボタンを持ち上げる
if(window.ResizeObserver)new ResizeObserver(()=>document.body.style.setProperty('--navb',$('#navBot').offsetHeight+'px')).observe($('#navBot'));
$('#mts').addEventListener('input',e=>{
const r=e.target.closest('[data-i]');if(!r)return;
const i=+r.dataset.i,m=st.meetings[i],t=e.target;
if(t.id==='mn'+i)m.n=t.value;else if(t.id==='ms'+i&&t.value)m.s=toM(t.value);else if(t.id==='me'+i&&t.value)m.e=toM(t.value);else if(t.id==='mi'+i){m.pr=t.value;m.imp=m.pr==='高'}
if(m.e<=m.s)m.e=m.s+5;
refresh(true,true);
});
$('#mts').addEventListener('click',e=>{const b=e.target.closest('[data-del]');if(!b)return;st.meetings.splice(+b.dataset.del,1);refresh(true,true);renderMeetings()});
$('#add').addEventListener('click',()=>{const s=Math.min(Math.round(st.depart)+15,23*60);st.meetings.push({n:'新しい会議',s,e:s+20,pr:'中',imp:false});refresh(true,true);renderMeetings()});
$('#navGo').addEventListener('click',()=>startNav(false));
$('#demoGo').addEventListener('click',()=>startNav(true));
$('#nvEnd').addEventListener('click',stopNav);
$('#nvVoice').addEventListener('click',()=>{st.voice=!st.voice;save();if(st.voice)speak('音声で案内します');else try{speechSynthesis.cancel()}catch(e){}renderNav()});
$('#nvCenter').addEventListener('click',()=>{nav.follow=true;if(nav.show)map.setView(nav.show,Math.max(map.getZoom(),16))});
$('#nvAlt').addEventListener('click',()=>reconsider(true));
$('#nvSpeed').addEventListener('click',()=>{nav.speed=nav.speed===12?40:12;renderNav()});
$('#nvSwitch').addEventListener('click',()=>{
if(!nav.alt)return;
gen++;all=[nav.alt.B];routes=[nav.alt.B];sel=0;Tfast=nav.alt.B.T;Object.assign(nav,{i:0,tp:0,d:0,off:0,alt:null,tick:0});nav.spoken.clear();nav.alerted.clear();
drawMap();renderNav();speak('ルートを切り替えました');
});
document.addEventListener('visibilitychange',async()=>{if(document.visibilityState==='visible'&&nav.on&&!nav.sim){try{if(navigator.wakeLock)nav.lock=await navigator.wakeLock.request('screen')}catch(e){}}});

/* ---------- 場所の候補（入力中に出す） ---------- */
// 国土地理院の住所検索（地名・住所・駅・公共施設）から、入力に合う場所を出す。Nominatim は入力中の候補に使ってはいけない決まりなので使わない。
// 選んだ場所・調べた場所は位置もいっしょにこの端末におぼえておき、次からは先に出す
const PREF=['','北海道','青森県','岩手県','宮城県','秋田県','山形県','福島県','茨城県','栃木県','群馬県','埼玉県','千葉県','東京都','神奈川県','新潟県','富山県','石川県','福井県','山梨県','長野県','岐阜県','静岡県','愛知県','三重県','滋賀県','京都府','大阪府','兵庫県','奈良県','和歌山県','鳥取県','島根県','岡山県','広島県','山口県','徳島県','香川県','愛媛県','高知県','福岡県','佐賀県','長崎県','熊本県','大分県','宮崎県','鹿児島県','沖縄県'];
const PRE=/^(北海道|東京都|(?:京都|大阪)府|.{2,3}県)/;
let places=[];
try{places=(JSON.parse(localStorage.getItem('tsunagari-places-v1'))||[]).filter(p=>p&&typeof p.t==='string'&&Array.isArray(p.ll)&&p.ll.length===2)}catch(e){}
places.forEach(p=>{geoCache[p.t]=p.ll;if(p.g)gSure.add(p.t)});
function remember(t,ll,h,g){
if(!t||t==='現在地'||!ll)return;
const old=places.find(p=>p.t===t);
g=g||gSure.has(t);
places=[Object.assign({t,ll,h:h||(old&&old.h)||''},g?{g:true}:{}),...places.filter(p=>p.t!==t)].slice(0,12);
try{localStorage.setItem('tsunagari-places-v1',JSON.stringify(places))}catch(e){}
}
// 県名の入っていない候補（駅や施設）が、どこの場所かを調べる（国土地理院の逆ジオコーダ。市区町村コードの上2けたが都道府県）
const hintCache=new Map();
async function hintOf(ll){
const k=ll[0].toFixed(3)+','+ll[1].toFixed(3);
if(hintCache.has(k))return hintCache.get(k);
let h='';
try{const r=await fetch(`https://mreversegeocoder.gsi.go.jp/reverse-geocoder/LonLatToAddress?lat=${ll[0]}&lon=${ll[1]}`);
if(r.ok){const j=(await r.json()).results;if(j&&j.muniCd)h=(PREF[+String(j.muniCd).slice(0,-3)]||'')+(j.lv01Nm&&j.lv01Nm!=='－'?' '+j.lv01Nm:'')}}catch(e){}
hintCache.set(k,h);return h;
}
// 候補の並べ方：入力とぴったり同じ → 入力で始まる → 入力をふくむ、の順。同じ中では 駅 → 市区町村 → 公共施設 → 住所 → 地名。同じ種類ばかりにならないよう、1種類3つまで
function rankPlaces(q,js){
const kind=(t,ds)=>!ds?(/[市区町村]$/.test(t)?1:3):ds==1?(/駅$/.test(t)?0:5):ds==3?2:ds==5?4:6;
const items=(Array.isArray(js)?js:[]).filter(x=>x&&x.properties&&x.properties.title&&x.geometry&&x.geometry.coordinates).map(x=>{
const t=String(x.properties.title),k=kind(t,x.properties.dataSource),core=t.replace(PRE,'').replace(/^.{1,4}郡/,'');
const m=t===q&&k<4?0:(t.startsWith(q)||core.startsWith(q))?1:t.includes(q)?2:3;
return{t,ll:[+x.geometry.coordinates[1],+x.geometry.coordinates[0]],k,s:m*100+k*10+Math.min(t.length,40)/10}});
items.sort((a,b)=>a.s-b.s);
const any=items.some(it=>it.s<300),out=[],cnt={};
for(const it of items){
if(any&&it.s>=300)break;
if(out.some(o=>o.t===it.t&&dist(o.ll,it.ll)<800))continue;
cnt[it.k]=(cnt[it.k]||0)+1;if(cnt[it.k]>3)continue;
out.push(it);if(out.length===7)break;
}
return out;
}
function setupPlaces(inp,list){
let items=[],act=-1,seq=0,timer=null,ctl=null;
const close=()=>{list.hidden=true;list.innerHTML='';inp.setAttribute('aria-expanded','false');inp.removeAttribute('aria-activedescendant');act=-1};
const draw=()=>{
if(!items.length){close();return}
list.innerHTML=items.map((it,i)=>`<li role="option" id="${list.id}-${i}" data-i="${i}" aria-selected="${i===act}"><b>${esc(it.t)}</b>${it.h?`<small>${esc(it.h)}</small>`:''}${it.old?'<small>前に使った場所</small>':''}</li>`).join('');
list.hidden=false;inp.setAttribute('aria-expanded','true');
if(act>=0){inp.setAttribute('aria-activedescendant',list.id+'-'+act);const li=list.children[act];if(li&&li.scrollIntoView)li.scrollIntoView({block:'nearest'})}else inp.removeAttribute('aria-activedescendant');
};
const pick=i=>{const it=items[i];if(!it)return;seq++;if(ctl)ctl.abort();inp.value=it.t;
if(it.pid&&!it.ll){const t=it.t,h=it.h;gSure.add(t);geoCache[t]=GG.placeLL(it.pid).catch(()=>null).then(ll=>{if(ll){geoCache[t]=ll;remember(t,ll,h,true);return ll}gSure.delete(t);delete geoCache[t];return geocode(t)})}
else{geoCache[it.t]=it.ll;remember(it.t,it.ll,it.h)}
items=[];close()};
const update=async()=>{
const q=inp.value.trim(),my=++seq;
if(ctl)ctl.abort();
const hist=places.filter(p=>p.t!==q&&(!q||p.t.includes(q))).slice(0,q?3:6).map(p=>({t:p.t,ll:p.ll,h:p.h,old:true}));
items=hist;act=-1;draw();
if(q.length<2||q==='現在地')return;
try{
ctl=new AbortController();
if(GG.active){
const c=map.getCenter();let g=null;try{g=await GG.suggest(q,[c.lat,c.lng],ctl.signal)}catch(e){g=null}
if(my!==seq||document.activeElement!==inp)return;
if(g&&g.length){items=[...hist,...g.filter(f=>!hist.some(h=>h.t===f.t))].slice(0,8);act=-1;draw();return}
}
const r=await fetch('https://msearch.gsi.go.jp/address-search/AddressSearch?q='+encodeURIComponent(q),{signal:ctl.signal});
if(!r.ok)return;
const found=rankPlaces(q,await r.json()).filter(f=>!hist.some(h=>h.t===f.t&&dist(h.ll,f.ll)<800));
if(my!==seq||document.activeElement!==inp)return;
items=[...hist,...found].slice(0,8);act=-1;draw();
items.forEach(async(it,i)=>{
if(it.old||it.h||PRE.test(it.t))return;
const h=await hintOf(it.ll);
if(!h||my!==seq||items[i]!==it)return;
it.h=h;const li=list.children[i];
if(li&&!li.querySelector('small')){const sm=document.createElement('small');sm.textContent=h;li.appendChild(sm)}
});
}catch(e){}
};
const later=ms=>{clearTimeout(timer);timer=setTimeout(update,ms)};
inp.addEventListener('input',e=>{if(!e.isComposing)later(280)});
inp.addEventListener('compositionend',()=>later(120));
inp.addEventListener('focus',()=>{if(!inp.value.trim())later(0)});
inp.addEventListener('blur',()=>{clearTimeout(timer);seq++;setTimeout(close,120)});
inp.addEventListener('keydown',e=>{
if(e.isComposing||e.keyCode===229)return;
if(list.hidden){if(e.key==='ArrowDown'&&items.length){draw();e.preventDefault()}return}
if(e.key==='ArrowDown'){act=(act+1)%items.length;draw();e.preventDefault()}
else if(e.key==='ArrowUp'){act=act<=0?items.length-1:act-1;draw();e.preventDefault()}
else if(e.key==='Enter'){if(act>=0){pick(act);e.preventDefault()}else{clearTimeout(timer);seq++;close()}}
else if(e.key==='Escape'){close();e.preventDefault()}
});
list.addEventListener('mousedown',e=>e.preventDefault());       // 候補を押しても、入力欄からカーソルが外れないようにする
list.addEventListener('click',e=>{const li=e.target.closest('[data-i]');if(li)pick(+li.dataset.i)});
}
setupPlaces($('#from'),$('#acFrom'));setupPlaces($('#to'),$('#acTo'));

// 「使い方」「データについて」は、上のボタンを押したときだけ小さな窓で開く（外側を押すか「閉じる」、Escキーで閉じる）
$('#qrBtn').addEventListener('click',showQR);
// Googleマップのリンクを押したとき、点をまだ確かめていなければ、確かめてから開く（確かめる間に開いておいた空のタブに、あとで道順を入れる）
$('#gmap').addEventListener('click',async e=>{
const A=routes[sel];if(!A||A.wpOk||!GG.active)return;
e.preventDefault();const w=window.open('about:blank','_blank');
await checkWps(A);const url=phoneUrl(A);$('#gmap').href=url;
if(w)w.location.href=url;else location.href=url;
});
document.querySelectorAll('[data-open]').forEach(b=>b.addEventListener('click',()=>{const d=$('#'+b.dataset.open);if(d.showModal)d.showModal();else d.setAttribute('open','');d.scrollTop=0}));
document.querySelectorAll('dialog.sheet').forEach(d=>{
const shut=()=>d.close?d.close():d.removeAttribute('open');
d.addEventListener('click',e=>{if(e.target===d)shut()});
d.querySelector('[data-close]').addEventListener('click',shut);
});
$('#from').value=st.from;$('#to').value=st.to;
renderMeetings();render();
loadMeta().then(run);
/* ---------- カレンダー ---------- */
// 書き出し：移動の予定を .ics ファイルとして保存する（Googleカレンダーへは、リンクを開くだけで入れられる）
$('#icsOut').addEventListener('click',()=>{
if(!calOut||!window.TsCal)return;
const a=document.createElement('a');a.href=URL.createObjectURL(new Blob([TsCal.toICS(calOut)],{type:'text/calendar;charset=utf-8'}));a.download='tsunagari-yoho.ics';
document.body.appendChild(a);a.click();a.remove();setTimeout(()=>URL.revokeObjectURL(a.href),5000);
});
// 読み込み：カレンダーから書き出した .ics ファイルの中から、今日の会議を入れる。ファイルはこの端末の中だけで読む
$('#icsBtn').addEventListener('click',()=>$('#icsFile').click());
$('#icsFile').addEventListener('change',async e=>{
const f=e.target.files[0];e.target.value='';
if(!f||!window.TsCal)return;
const note=$('#icsNote');note.hidden=false;
let evs=null;try{evs=TsCal.onDay(TsCal.parse(await f.text()),new Date())}catch(err){}
if(!evs){note.textContent='このファイルは読めませんでした。カレンダーから書き出した .ics ファイルを選んでください。';return}
if(!evs.length){note.textContent='このファイルには、今日の時間の決まった予定がありませんでした（終日の予定は入れません）。';return}
const on=evs.filter(x=>x.online),pick=(on.length?on:evs).slice(0,8),place=evs.find(x=>x.loc&&!x.online&&x.s>=st.depart);
st.meetings=pick.map(x=>({n:x.n,s:x.s,e:x.e,pr:'中',imp:false}));
note.textContent=(on.length?`今日の予定${evs.length}件のうち、オンライン会議と思われる${pick.length}件を入れました。`:`オンライン会議かどうか見分けられなかったので、今日の時間の決まった予定${pick.length}件をすべて入れました。いらないものは削除してください。`)
+'大事な会議は、優先を「高」にしてください。'+(place?`このあとの予定「${place.n}」（${fmt(place.s)}〜）の場所は「${place.loc}」です。`:'');
renderMeetings();refresh(true,true);
});

window.__tsunagari={nav,router,map,get routes(){return routes},get all(){return all},get sel(){return sel}};
}
