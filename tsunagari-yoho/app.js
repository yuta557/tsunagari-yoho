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
const MC={ok:'#0f8a7e',warn:'#c97c00',bad:'#d1233a',na:'#8b949e',acc:'#1d2bd8',ink:'#15181d'};
const rname=i=>'ルート'+'ABCDEFGH'[i];

/* ---------- 保存しておく予定 ---------- */
function defaults(){
const now=Math.floor(clockNow());let dep=Math.ceil((now+5)/5)*5;
if(dep>21*60||dep<5*60)dep=620;
return{day:today(),from:'品川駅',to:'横浜駅',fromLL:null,depart:dep,deadline:dep+90,tunnel:'std',voice:false,allow:15,
meetings:[{n:'A社との商談',s:dep+10,e:dep+40,imp:true},{n:'チームの確認',s:dep+45,e:dep+55,imp:false}]};
}
let st;
try{st=JSON.parse(localStorage.getItem('tsunagari-nav-v1'))}catch(e){}
if(!st||!Array.isArray(st.meetings))st=defaults();
if(st.day!==today()){const d=defaults();Object.assign(st,{day:d.day,depart:d.depart,deadline:d.deadline,meetings:d.meetings})}
if(st.allow==null)st.allow=15;
const save=()=>{try{localStorage.setItem('tsunagari-nav-v1',JSON.stringify(st))}catch(e){}};

let routes=[],all=[],Tfast=0,sel=0,meta=null,gen=0,userPicked=false,dest=null;
const shardCache={},shardWait={},geoCache={},estCache=new Map();
let shardSet=null;
const nav={on:false,sim:false,watch:null,timer:null,lock:null,i:0,tp:0,d:0,off:0,lastRe:0,lastAlt:0,follow:true,simT:0,speed:12,tick:0,alt:null,pos:null,show:null,brg:0,acc:0,busy:false,done:false,alerted:new Set(),spoken:new Set()};
const clock=()=>nav.sim?st.depart+nav.simT/60:clockNow();

/* ---------- 地図 ---------- */
const map=L.map('map',{zoomControl:true,attributionControl:false}).setView([35.55,139.68],11);
L.control.attribution({position:'topright',prefix:false}).addTo(map);
L.tileLayer('https://cyberjapandata.gsi.go.jp/xyz/pale/{z}/{x}/{y}.png',{maxZoom:19,maxNativeZoom:18,attribution:'<a href="https://maps.gsi.go.jp/development/ichiran.html">地理院タイル</a> / 道順 © <a href="https://www.openstreetmap.org/copyright">OpenStreetMap</a> contributors'}).addTo(map);
const routeLayer=L.layerGroup().addTo(map),tileLayer=L.layerGroup(),mtLayer=L.layerGroup().addTo(map),carLayer=L.layerGroup().addTo(map);
map.on('dragstart',()=>{if(nav.on)nav.follow=false});
const status=(t,err)=>{const s=$('#status');s.textContent=t;s.className='status'+(err?' err':'')};

/* ---------- 外部データの取得 ---------- */
const getPos=()=>new Promise((res,rej)=>{
if(!navigator.geolocation||!window.isSecureContext)return rej(new Error('このページでは位置情報を使えません（httpsのページで開いてください）。'));
navigator.geolocation.getCurrentPosition(p=>res([p.coords.latitude,p.coords.longitude]),e=>rej(new Error(e.code===1?'位置情報の利用が許可されていません。ブラウザの設定で許可してください。':'現在地を取得できませんでした。')),{enableHighAccuracy:true,timeout:15000,maximumAge:5000});
});
async function geocode(q){
if(geoCache[q])return geoCache[q];
let ll=null;
try{const r=await fetch('https://nominatim.openstreetmap.org/search?format=jsonv2&limit=1&countrycodes=jp&accept-language=ja&q='+encodeURIComponent(q));
if(r.ok){const j=await r.json();if(j.length)ll=[+j[0].lat,+j[0].lon]}}catch(e){}
if(!ll){try{const r=await fetch('https://msearch.gsi.go.jp/address-search/AddressSearch?q='+encodeURIComponent(q));
if(r.ok){const j=await r.json(),f=j.find(x=>x.properties&&x.properties.title===q)||j[0];if(f)ll=[f.geometry.coordinates[1],f.geometry.coordinates[0]]}}catch(e){}}
if(!ll)throw new Error(`「${q}」が見つかりませんでした。駅名や住所で入れてみてください。`);
return geoCache[q]=ll;
}
async function osrm(pts,alts,bearings){
// bearings：通過点ごとの進む向き（度）。向きを伝えると、反対車線や別の道に引っぱられない
const u=`https://router.project-osrm.org/route/v1/driving/${pts.map(p=>p[1].toFixed(6)+','+p[0].toFixed(6)).join(';')}?alternatives=${alts}&overview=full&geometries=geojson&annotations=duration,distance&steps=true&continue_straight=true`+(bearings?'&bearings='+bearings.map(b=>b==null?'':b+',40').join(';'):'');
// 公開サーバーは混むと断ってくることがあるので、だめなら少し待って1回だけやり直す
let r=null;
for(let k=0;k<2;k++){try{r=await fetch(u)}catch(e){r=null}if(r&&(r.ok||r.status===400))break;if(!k)await sleep(2500)}
if(!r)throw new Error('道順のサービスにつながりませんでした。少し待ってからもう一度試してください。');
if(!r.ok&&r.status!==400)throw new Error('道順を取得できませんでした。少し待ってからもう一度試してください。');
const j=await r.json();
if(j.code!=='Ok'||!j.routes||!j.routes.length)throw new Error('車で行ける道順が見つかりませんでした。');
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
const tileBounds=(x,y,z=16)=>{const n=2**z,lon=v=>v/n*360-180,lat=v=>Math.atan(Math.sinh(Math.PI*(1-2*v/n)))*180/Math.PI;return[[lat(y+1),lon(x)],[lat(y),lon(x+1)]]};

const tileAt=(x,y)=>{const sh=shardCache[(x>>6)+'_'+(y>>6)];return(sh&&sh[x+','+y])||null};
// 実測のないマスは、となり（1マス）→その外側（2マス）の実測を、測定回数で重み付けして平均する
function estimate(x,y){
const k=x+','+y;if(estCache.has(k))return estCache.get(k);
let out=null;
for(const r of[1,2]){
let n=0,dn=0,up=0,lat=0;
for(let dx=-r;dx<=r;dx++)for(let dy=-r;dy<=r;dy++){
if(Math.max(Math.abs(dx),Math.abs(dy))!==r)continue;
const t=tileAt(x+dx,y+dy);if(!t)continue;
const w=Math.min(t[3],20);n+=w;dn+=t[0]*w;up+=t[1]*w;lat+=t[2]*w;
}
if(n){out=[Math.round(dn/n),Math.round(up/n),Math.round(lat/n),n,r];break}
}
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
const riskOf=s=>(s[2]>=150?.45:s[2]>=100?.3:s[2]>=60?.15:.05)+(s[0]<3000?.2:0)+(s[1]<3000?.2:0);
// 道順を自分で探すときに使う：その場所の通信の見立て（実測が無ければ近くからの推定）
function levelAt(lat,lon){const [x,y]=tileXY(lat,lon),s=tileAt(x,y)||estimate(x,y);return s?lvl(riskOf(s)):'na'}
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
const used=new Map();
const P=C.map((ll,i)=>{const [x,y]=xy[i],tile=tileAt(x,y),est=tile?null:estimate(x,y);if(tile)used.set(x+','+y,{x,y,tile});return{ll,t:t[i],d:d[i],tile,est,tun:null}});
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
const by=new Map(),D=d[d.length-1];
steps.forEach((s,k)=>{const nm=s.name||(/^[A-Z]+\d+$/.test(s.ref)?s.ref:'');if(!nm)return;by.set(nm,(by.get(nm)||0)+(k<steps.length-1?steps[k+1].d:D)-s.d)});
const roads=[...by].filter(r=>r[1]>=D*.08).sort((x,y)=>y[1]-x[1]).slice(0,2).map(r=>r[0]);
const A={R,P,steps,roads,narrow,T:t[t.length-1],D,tiles:[...used.values()]};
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
function events(A,tp,ck){
const P=A.P,ev=[];let i=0;
while(i<P.length-1&&P[i+1].t<=tp)i++;
for(;i<P.length;i++){
const p=P[i],c=Math.max(ck,ck+(p.t-tp)/60),last=ev[ev.length-1];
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
const score=conf=>conf.reduce((s,c)=>s+(c.b-c.a)*(c.ev.l==='bad'?10:2)*(c.mt.imp?3:1),0);
// 通信の弱さを「分」で数える。会議中は重く、重要な会議はさらに重くする。データなしは少しだけ数える
function costOf(ev){
let c=0;
for(const e of ev){
const w=e.l==='bad'?1:e.l==='warn'?.3:e.l==='na'?.2:0;if(!w)continue;
let mm=0,mi=0;
for(const mt of st.meetings){const o=Math.min(e.b,mt.e)-Math.max(e.a,mt.s);if(o>0){if(mt.imp)mi+=o;else mm+=o}}
c+=w*(Math.max(0,e.b-e.a-mm-mi)*.25+mm*10+mi*30);
}
return c;
}
const weakMin=ev=>ev.reduce((s,e)=>s+(e.l==='bad'||e.l==='warn'?e.b-e.a:0),0);
// stall：会議中に「止まりそう」な時間があるか。会議中にまったく止まらない道を、いちばん優先する
function planOf(A,dep){const ev=events(A,0,dep),conf=conflicts(ev);return{A,dep,arr:dep+A.T/60,ev,conf,score:score(conf),stall:conf.some(c=>c.ev.l==='bad'&&c.b-c.a>.02)?1:0,cost:costOf(ev)+(A.T-Tfast)/60*.3}}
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
// 出す候補を選ぶ。最速の道は必ず出す。ほかは「遅れてもよい時間」の中で速い順に見て、
// それより速い道のどれよりも通信がはっきり良い道だけを残す（遅いのに通信が良くならない道は出さない）
function pickRoutes(keep){
if(!all.length){routes=[];sel=0;return}
Tfast=Math.min(...all.map(A=>A.T));
const fast=all.find(A=>A.T===Tfast);
const cand=!st.allow?[]:all.filter(A=>A!==fast&&(A.T-Tfast)/60<=st.allow+.5).map(A=>planOf(A,st.depart)).sort((x,y)=>x.A.T-y.A.T);
let top=planOf(fast,st.depart);const ok=[fast];
for(const p of cand)if(clearlyBetter(p,top)){ok.push(p.A);top=p}
while(ok.length>6)ok.splice(1,1);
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
const find=async(lam,extra)=>{const p=await router.search(sa,sb,Object.assign({lambda:lam,depart:st.depart,meetings:st.meetings,tunnel:st.tunnel},extra));await sleep(0);return p};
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
// 「遅れてもよい時間」をいっぱいまで使って、通信がいちばん良い道を探す：時間内に収まる中でいちばん強い重みを、二分探索で見つける
if(st.allow>0){
const lim=cap(st.allow);let hi=-1;
for(let k=1;k<LAMS.length;k++)if(res[k]&&res[k].T>lim){hi=k;break}
if(hi>0){
status('時間内で通信がいちばん良い道を探しています…');
let l=LAMS[hi-1],h=LAMS[hi];
for(let i=0;i<3;i++){if(id!==gen)return 0;const m=l>0?Math.sqrt(l*h):h/4,p=await find(m);if(!p)break;if(p.T<=lim){keepIf(p);l=m}else h=m}
}
}
// 高速道路を使わない道（遠い場所どうしでは時間内に収まらないので、近いときだけ探す）
if(dist(a,b)<50000){if(id!==gen)return 0;status('高速道路を使わない道も探しています…');keepIf(await find(.6,{noFast:true}))}
if(!paths.length)return -1;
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
if(p.arr>st.deadline-5||p.score>=cur.score)return;
out.push({off,p,cost:p.score+Math.abs(off)*.4+(p.arr-p.dep)*.15});
}));
out.sort((a,b)=>a.cost-b.cost);
const seen=new Set(),pick=[];
for(const o of out){if(seen.has(o.p.i))continue;seen.add(o.p.i);pick.push(o);if(pick.length===3)break}
return pick;
}
function posAt(A,ts){
const P=A.P;let i=0;while(i<P.length-2&&P[i+1].t<ts)i++;
const a=P[i],b=P[i+1]||a,f=b.t>a.t?Math.min(1,Math.max(0,(ts-a.t)/(b.t-a.t))):0;
return[a.ll[0]+(b.ll[0]-a.ll[0])*f,a.ll[1]+(b.ll[1]-a.ll[1])*f];
}

/* ---------- 地図に描く ---------- */
function drawMeetings(dep){
mtLayer.clearLayers();
if(!routes.length)return;
const A=routes[sel],arr=dep+A.T/60;
st.meetings.forEach(mt=>[[mt.s,'開始'],[mt.e,'終了']].forEach(([m,w])=>{
if(m<=dep||m>=arr)return;
L.circleMarker(posAt(A,(m-dep)*60),{radius:8,color:'#fff',weight:3,fillColor:MC.acc,fillOpacity:1})
.bindTooltip(`${fmt(m)} ${mt.n}${w}`,{permanent:mt.imp,direction:'top',offset:[0,-8],className:'tag'}).addTo(mtLayer);
}));
const s0=A.P[0].ll,s1=A.P[A.P.length-1].ll,end={radius:9,color:'#fff',weight:3,fillColor:MC.ink,fillOpacity:1};
if(!nav.on)L.circleMarker(s0,end).bindTooltip(`${st.from} ${fmt(dep)}発`,{permanent:true,direction:'left',offset:[-8,0],className:'tag'}).addTo(mtLayer);
L.circleMarker(s1,end).bindTooltip(`${st.to} ${fmt(arr)}着`,{permanent:true,direction:'right',offset:[8,0],className:'tag'}).addTo(mtLayer);
}
function drawMap(){
routeLayer.clearLayers();tileLayer.clearLayers();
if(!routes.length){mtLayer.clearLayers();return}
routes.forEach((A,i)=>{
if(i===sel)return;
L.polyline(A.P.map(p=>p.ll),{color:'#6f7985',weight:5,opacity:.5}).on('click',()=>{if(nav.on)return;sel=i;userPicked=true;render()}).bindTooltip(rname(i)+'（押すと切り替え）',{sticky:true}).addTo(routeLayer);
});
const A=routes[sel],P=A.P;
L.polyline(P.map(p=>p.ll),{color:'#fff',weight:12,opacity:.95,interactive:false}).addTo(routeLayer);
let s=0;
for(let i=1;i<=P.length;i++){
if(i<P.length&&P[i].l===P[s].l&&P[i].why===P[s].why&&!!P[i].tun===!!P[s].tun&&!!P[i].es===!!P[s].es)continue;
const seg=P.slice(s,Math.min(i+1,P.length)),p=P[s];
if(seg.length>1)L.polyline(seg.map(q=>q.ll),{color:MC[p.l],weight:7,opacity:p.es?.5:1,dashArray:p.tun?'3 9':null,lineCap:p.tun?'butt':'round'}).bindTooltip(LV[p.l]+(p.l!=='na'&&p.why?'：'+p.why:'')+(p.es?'（近くの実測から推定）':''),{sticky:true}).addTo(routeLayer);
s=i;
}
A.tiles.forEach(({x,y,tile})=>{
const [dn,up,lat,n]=tile,l=lvl((lat>=150?.45:lat>=100?.3:lat>=60?.15:.05)+(dn<3000?.2:0)+(up<3000?.2:0));
L.rectangle(tileBounds(x,y),{color:MC[l],weight:1,fillOpacity:.18}).bindTooltip(`実測：下り${(dn/1000).toFixed(1)}Mbps・上り${(up/1000).toFixed(1)}Mbps・遅延${lat}ミリ秒（測定${n}回）`,{sticky:true}).addTo(tileLayer);
});
if($('#showTiles').checked)tileLayer.addTo(map);else map.removeLayer(tileLayer);
drawMeetings(nav.on?clock()-nav.tp/60:st.depart);
}

/* ---------- 計画の画面 ---------- */
function render(){
$('#dep').value=fmt2(st.depart);$('#dl').value=fmt2(st.deadline);$('#tunnelRule').value=st.tunnel;$('#allow').value=String(st.allow);
// Googleマップには出発地と目的地だけでなく、選んでいる道の上の点も「通過点」として渡す（渡さないと、Googleが自分で選んだ別の道になる）。
// 通過点の数はGoogle側の決まりで、スマホのブラウザは3か所、それ以外は9か所まで
{const A=routes[sel],n=window.matchMedia&&matchMedia('(pointer:coarse)').matches?3:9,wp=[];
if(A&&A.D>2000)for(let k=1;k<=n;k++){const d=A.D*k/(n+1);let i=0;while(i<A.P.length-1&&A.P[i].d<d)i++;wp.push(A.P[i].ll[0].toFixed(5)+','+A.P[i].ll[1].toFixed(5))}
$('#gmap').href=`https://www.google.com/maps/dir/?api=1&origin=${encodeURIComponent(st.from==='現在地'&&st.fromLL?st.fromLL.join(','):st.from)}&destination=${encodeURIComponent(st.to)}&travelmode=driving`+(wp.length?'&waypoints='+encodeURIComponent(wp.join('|')):'');}
$('#actions').hidden=!routes.length;
if(!routes.length||nav.on)return;
const plans=routes.map((_,i)=>plan(i,st.depart)),best=bestRoute(st.depart),calm=plans.findIndex(p=>!p.stall);   // calm：会議中にまったく止まらない道のうち、いちばん速い道（routes は速い順）
$('#routes').innerHTML=routes.map((A,i)=>{
const p=plans[i],w=p.conf.some(c=>c.ev.l==='bad')?'bad':p.conf.length?'warn':'ok',ex=Math.round((A.T-Tfast)/60),wk=weakMin(p.ev),inM=p.conf.reduce((s,c)=>s+c.b-c.a,0),badM=p.conf.reduce((s,c)=>s+(c.ev.l==='bad'?c.b-c.a:0),0);
return`<button type="button" data-i="${i}" aria-pressed="${i===sel}"><b>${rname(i)}</b>${A.T===Tfast?'<em class="fast">最速</em>':''}${i===calm?'<em class="calm">会議中に止まらない</em>':''}${i===best?'<em>通信でおすすめ</em>':''}<small>約${Math.round(A.T/60)}分${ex>0?`（+${ex}分）`:''}・${(A.D/1000).toFixed(1)}km${A.own?(A.noFast?'・高速を使わない道':A.lam?'・通信を考えて探した道':'・大きな道だけで最速'):A.via?'・回り道':''}</small>${A.roads.length?`<small>${esc(A.roads.join('・'))} 経由</small>`:''}<small><i class="dot l-${w}"></i>${w==='ok'?'会議中は安定':w==='warn'?`会議中に不安定 ${durTxt(inM)}`:`会議中に止まりそう ${durTxt(badM)}${inM-badM>.15?`・不安定 ${durTxt(inM-badM)}`:''}`}</small><small>会議の外もふくめた弱い区間：${wk<.15?'なし':durTxt(wk)}</small></button>`;
}).join('');
{const c=$('#routes'),b=c.querySelector('[aria-pressed=true]');if(b&&c.scrollWidth>c.clientWidth)c.scrollLeft=Math.max(0,b.offsetLeft-c.offsetLeft-12)}
const cur=plans[sel],bad=cur.conf.filter(c=>c.ev.l==='bad');
// 見出し：会議ごとに「止まりそう」な時間を合計し、重要な会議を先に出す。ほかの会議にもあれば合計も添える（チップの数字と食い違わないように）
const perM=new Map();for(const c of bad)perM.set(c.mt,(perM.get(c.mt)||0)+c.b-c.a);
const stalls=[...perM].map(([mt,m])=>({mt,m})).filter(x=>x.m>.02).sort((x,y)=>(y.mt.imp?1:0)-(x.mt.imp?1:0)||x.mt.s-y.mt.s);
const v=$('#verdict');
if(stalls.length){v.className='verdict bad';v.innerHTML=`<div class="big">${esc(stalls[0].mt.n)}の途中で、${durTxt(stalls[0].m)}止まりそうです</div>`+(stalls.length>1?`<div class="meta">ほかの会議もふくめると、会議中に止まりそうな時間は合計${durTxt(stalls.reduce((s,x)=>s+x.m,0))}です</div>`:'')}
else if(cur.conf.length){v.className='verdict warn';v.innerHTML='<div class="big">会議中に不安定な時間があります</div>'}
else{v.className='verdict ok';v.innerHTML='<div class="big">会議中はずっと安定しそうです</div>'}
const q={m:0,e:0,n:0},SP=routes[sel].P;SP.forEach((p,i)=>{if(i)q[p.tile?'m':p.est?'e':'n']+=p.t-SP[i-1].t});
const qt=(q.m+q.e+q.n)||1,pct=x=>Math.round(x/qt*100);
v.innerHTML+=`<div class="meta">${rname(sel)}／${fmt(cur.dep)}発 → ${fmt(cur.arr)}着${cur.arr>st.deadline?'（次の予定に間に合いません）':''}<br>予報のもと：実測${pct(q.m)}%・近くからの推定${pct(q.e)}%・データなし${pct(q.n)}%</div>`;
const fi=routes.findIndex(A=>A.T===Tfast),mw=p=>p.conf.reduce((s,c)=>s+c.b-c.a,0),bd=p=>p.conf.reduce((s,c)=>s+(c.ev.l==='bad'?c.b-c.a:0),0),mt=m=>m<.08?'0分':durTxt(m);
const diff=(pa,pb)=>{const m1=mw(pa),m2=mw(pb),b1=bd(pa),b2=bd(pb),u1=m1-b1,u2=m2-b2;
if(Math.abs(b1-b2)>=.15)return`会議中に止まりそうな時間は ${mt(b1)} → ${mt(b2)}`+(Math.abs(u1-u2)>=.5?`（不安定な時間は ${mt(u1)} → ${mt(u2)}）`:'');
if(Math.abs(u1-u2)>=.5)return`会議中に不安定な時間は ${mt(u1)} → ${mt(u2)}`;
const w1=weakMin(pa.ev),w2=weakMin(pb.ev);return Math.abs(w1-w2)>=.5?`移動全体で通信が弱い時間は ${mt(w1)} → ${mt(w2)}`:''};
const longer=i=>{const d=Math.round((routes[i].T-Tfast)/60);return d<1?'かかる時間はほぼ同じで':`約${d}分長くなりますが`};
let cmp='';
if(fi>=0&&sel!==fi){const x=diff(plans[fi],cur);if(x)cmp=`最速の${rname(fi)}と比べると、${longer(sel)}、${x}。`}
else if(best!==sel){const x=diff(cur,plans[best]);if(x)cmp=`「通信でおすすめ」の${rname(best)}にすると、${longer(best)}、${x}。`}
if(cmp)v.innerHTML+=`<div class="meta cmp">${cmp}</div>`;
// 会議と重なるところ：同じ会議の中で、間が2分半以内の弱い区間は1つにまとめて見せる
const groups=[];
for(const c of [...cur.conf].sort((x,y)=>x.a-y.a)){
const g=groups[groups.length-1];
if(g&&g.mt===c.mt&&c.a-g.b<=2.5){g.b=Math.max(g.b,c.b);g.items.push(c)}else groups.push({mt:c.mt,a:c.a,b:c.b,items:[c]});
}
$('#conf').innerHTML=groups.length?groups.map(g=>{
const sum=l=>g.items.reduce((s,c)=>s+(c.ev.l===l?c.b-c.a:0),0),bm=sum('bad'),wm=sum('warn'),why=[];
for(const c of g.items)for(const w of(c.ev.tn?['トンネル'+(c.ev.why&&c.ev.why!=='トンネル'?`（${c.ev.why}）`:'')]:c.ev.why.split('・')))if(w&&!why.includes(w))why.push(w);
if(g.items.some(c=>!c.ev.tn&&c.ev.ne>c.ev.n/2))why.push('一部は近くの実測から推定');
return`<li class="${bm>.02?'bad':'warn'}"><span class="t">${fmt(g.a)}–${fmt(g.b)}</span>　${esc(g.mt.n)}${g.mt.imp?'（重要）':''}<br>${bm>.02?`止まりそう ${durTxt(bm)}`:''}${bm>.02&&wm>.02?'・':''}${wm>.02?`不安定 ${durTxt(wm)}`:''}${why.length?`（${esc(why.slice(0,4).join('・'))}）`:''}</li>`;
}).join(''):'<li class="ok">重なっているところはありません</li>';
const sg=suggest(cur);
let sh=sg.map((o,k)=>{
const parts=[];
if(o.off)parts.push(`出発を${fmt(o.p.dep)}に${o.off<0?'早める':'遅らせる'}`);
if(o.p.i!==sel)parts.push(`${rname(o.p.i)}に変える`);
return`<div class="card"><b>${esc(parts.join('、'))}</b><span>${o.p.score===0?'会議中はずっと安定':'止まりそうな時間が減る'}／${fmt(o.p.arr)}着</span><button type="button" class="go" data-s="${k}">この案にする</button></div>`;
}).join('');
if(bad.length){const c=[...bad].sort((x,y)=>(y.b-y.a)-(x.b-x.a))[0];sh+=`<p class="tip">ルートを変えられないときは、${fmt(c.a)}〜${fmt(c.b)}を相手に説明してもらう時間にする、資料を出発前に送っておく、といった段取りで備えられます。</p>`}
if(!sh)sh='<p class="tip">今の計画のままで大丈夫そうです。</p>';
$('#sug').innerHTML=sh;
$('#sug').onclick=e=>{const b=e.target.closest('[data-s]');if(!b)return;const o=sg[+b.dataset.s],keep=routes[o.p.i];userPicked=true;st.depart=o.p.dep;pickRoutes(keep);save();render()};
const a0=Math.min(cur.dep,...st.meetings.map(m=>m.s))-5,b0=Math.max(cur.arr,...st.meetings.map(m=>m.e))+5,pc=m=>((m-a0)/(b0-a0)*100).toFixed(2);
const step=b0-a0>150?30:b0-a0>70?20:10;let ax='';
for(let m=Math.ceil(a0/step)*step;m<=b0;m+=step)ax+=`<span style="left:${pc(m)}%">${fmt(m)}</span>`;
$('#axis').innerHTML=ax;
let tl=`<div class="lab">移動</div><div class="track">${cur.ev.map(e=>`<div class="blk l-${e.l}" style="left:${pc(e.a)}%;width:${(pc(e.b)-pc(e.a)).toFixed(2)}%" title="${fmt(e.a)}–${fmt(e.b)} ${esc(LV[e.l]+(e.why&&e.l!=='na'?'：'+e.why:''))}"></div>`).join('')}</div>`;
st.meetings.forEach(mt=>{
tl+=`<div class="lab" title="${esc(mt.n)}">${esc(mt.n)}</div><div class="track"><div class="mt${mt.imp?' imp':''}" style="left:${pc(mt.s)}%;width:${(pc(mt.e)-pc(mt.s)).toFixed(2)}%"></div>${cur.conf.filter(c=>c.mt===mt).map(c=>`<div class="hit l-${c.ev.l}" style="left:${pc(c.a)}%;width:${Math.max(.6,pc(c.b)-pc(c.a)).toFixed(2)}%"></div>`).join('')}</div>`;
});
$('#tl').innerHTML=tl;
drawMap();
}
function renderMeetings(){
$('#mts').innerHTML=st.meetings.map((m,i)=>`<div class="row" data-i="${i}"><input class="nm" type="text" id="mn${i}" value="${esc(m.n)}" aria-label="会議名"><input type="time" id="ms${i}" value="${fmt2(m.s)}" step="300" aria-label="開始"><input type="time" id="me${i}" value="${fmt2(m.e)}" step="300" aria-label="終了"><label><input type="checkbox" id="mi${i}" ${m.imp?'checked':''}>重要</label><button class="ghost" type="button" data-del="${i}">削除</button></div>`).join('');
}
const dataNote=()=>meta&&meta.quarter?'':'（通信の実測データはまだ入っていません）';
async function run(){
const id=++gen,go=$('#go');go.disabled=true;userPicked=false;
try{
status('場所を探しています…');
let a;
if(st.from==='現在地')a=st.fromLL||(st.fromLL=await getPos());
else{const cached=geoCache[st.from];a=await geocode(st.from);if(!cached&&!geoCache[st.to])await sleep(1100)}
const b=await geocode(st.to);
status('道順を調べています…');
const rs=await osrm([a,b],3);
if(id!==gen)return;
dest=b;estCache.clear();
all=await Promise.all(rs.map(analyse));
pickRoutes(null);
map.fitBounds(L.latLngBounds(routes[sel].P.map(p=>p.ll)),{padding:[30,30]});
render();
go.disabled=false;
const nb=all.length,hasRoads=!!(router&&await router.init()),kept=()=>userPicked||nav.on?routes[sel]:null;
const show=()=>{pickRoutes(kept());if(nav.on){drawMap();renderNav()}else render()};
let tuns=null,nd=0,own=hasRoads,skipped=false;
// 大きな道の地図があれば、トンネルは先に分かる。最速の道だけで通信が足りているなら、ほかの道順は探さない
const exact=hasRoads&&(router.stats().index.v||1)>=2;
if(exact){tuns=await findTunnels(all);if(id!==gen)return;if(tuns){applyTunnels(all,tuns);show()}}
const fast=all.reduce((m,A)=>A.T<m.T?A:m,all[0]);
const pf=planOf(fast,st.depart);
if(exact&&!pf.stall&&pf.cost<3)skipped=true;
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
const n=routes.length;
const head=skipped?'最速の道で、会議中の通信は安定しそうです。ほかの道順は探していません。'
:nd>0?`${own?'通信を重さに入れて自分で探した道順':'回り道の候補'}${nd}本を、最速の道と比べました。`+(n>1?`時間が延びるぶん通信がはっきり良くなる道だけを出しています（${n}本）。`:'最速の道より通信がはっきり良くなる道は無かったので、最速の道だけを出しています。')
:`最速の道のほかに、比べられる道順は見つかりませんでした。`;
status(head+(tuns?`${rname(sel)}の途中にあるトンネル：${tunnelRuns(routes[sel])}か所。`:'トンネルの情報は取得できませんでした（問い合わせ先が混雑しています）。')+dataNote());
}catch(e){if(id===gen)status(e.message||'うまく調べられませんでした。少し待ってからもう一度押してください。',true)}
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
setTimeout(()=>{map.invalidateSize();if(routes.length)map.fitBounds(L.latLngBounds(routes[sel].P.map(p=>p.ll)),{padding:[30,30]})},60);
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
if(again&&!nav.on&&all.some(A=>A.own)&&$('#go').disabled===false)status('予定を変えました。「ルートを調べる」を押すと、この予定に合わせて道順を探し直します。')};
$('#dep').addEventListener('change',e=>{if(e.target.value){st.depart=toM(e.target.value);refresh(true,true)}});
$('#allow').addEventListener('change',e=>{st.allow=+e.target.value;refresh(userPicked,true)});
$('#dl').addEventListener('change',e=>{if(e.target.value){st.deadline=toM(e.target.value);save();render()}});
$('#tunnelRule').addEventListener('change',e=>{st.tunnel=e.target.value;all.forEach(classify);refresh(true,true)});
$('#showTiles').addEventListener('change',()=>drawMap());
$('#mts').addEventListener('input',e=>{
const r=e.target.closest('[data-i]');if(!r)return;
const i=+r.dataset.i,m=st.meetings[i],t=e.target;
if(t.id==='mn'+i)m.n=t.value;else if(t.id==='ms'+i&&t.value)m.s=toM(t.value);else if(t.id==='me'+i&&t.value)m.e=toM(t.value);else if(t.id==='mi'+i)m.imp=t.checked;
if(m.e<=m.s)m.e=m.s+5;
refresh(true,true);
});
$('#mts').addEventListener('click',e=>{const b=e.target.closest('[data-del]');if(!b)return;st.meetings.splice(+b.dataset.del,1);refresh(true,true);renderMeetings()});
$('#add').addEventListener('click',()=>{const s=Math.min(Math.round(st.depart)+15,23*60);st.meetings.push({n:'新しい会議',s,e:s+20,imp:false});refresh(true,true);renderMeetings()});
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

$('#from').value=st.from;$('#to').value=st.to;
renderMeetings();render();
loadMeta().then(run);
window.__tsunagari={nav,router,get routes(){return routes},get all(){return all},get sel(){return sel}};
}
