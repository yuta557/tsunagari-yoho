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
const rname=i=>'ルート'+'ABCD'[i];

/* ---------- 保存しておく予定 ---------- */
function defaults(){
const now=Math.floor(clockNow());let dep=Math.ceil((now+5)/5)*5;
if(dep>21*60||dep<5*60)dep=620;
return{day:today(),from:'品川駅',to:'横浜駅',fromLL:null,depart:dep,deadline:dep+90,tunnel:'std',voice:false,
meetings:[{n:'A社との商談',s:dep+10,e:dep+40,imp:true},{n:'チームの確認',s:dep+45,e:dep+55,imp:false}]};
}
let st;
try{st=JSON.parse(localStorage.getItem('tsunagari-nav-v1'))}catch(e){}
if(!st||!Array.isArray(st.meetings))st=defaults();
if(st.day!==today()){const d=defaults();Object.assign(st,{day:d.day,depart:d.depart,deadline:d.deadline,meetings:d.meetings})}
const save=()=>{try{localStorage.setItem('tsunagari-nav-v1',JSON.stringify(st))}catch(e){}};

let routes=[],sel=0,meta=null,gen=0,userPicked=false,dest=null;
const shardCache={},shardWait={},geoCache={};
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
async function osrm(a,b,alts){
const u=`https://router.project-osrm.org/route/v1/driving/${a[1]},${a[0]};${b[1]},${b[0]}?alternatives=${alts}&overview=full&geometries=geojson&annotations=duration,distance&steps=true`;
let r;try{r=await fetch(u)}catch(e){throw new Error('道順のサービスにつながりませんでした。少し待ってからもう一度試してください。')}
if(!r.ok)throw new Error('道順を取得できませんでした。少し待ってからもう一度試してください。');
const j=await r.json();
if(j.code!=='Ok'||!j.routes||!j.routes.length)throw new Error('車で行ける道順が見つかりませんでした。');
return j.routes;
}
async function tunnelsNear(rs){
const stmts=rs.map(R=>{
const C=R.geometry.coordinates,gap=Math.max(80,R.distance/500),pts=[];let acc=gap;
for(let i=0;i<C.length;i++){
if(i)acc+=dist([C[i][1],C[i][0]],[C[i-1][1],C[i-1][0]]);
if(acc>=gap||i===C.length-1){pts.push(C[i][1].toFixed(5)+','+C[i][0].toFixed(5));acc=0}
}
return`way(around:${Math.round(Math.max(60,gap*.6))},${pts.join(',')})["tunnel"="yes"]["highway"];`;
}).join('');
const q=`[out:json][timeout:40];(${stmts});out tags geom;`;
for(const ep of['https://overpass-api.de/api/interpreter','https://overpass.private.coffee/api/interpreter']){
try{
const opt={method:'POST',body:'data='+encodeURIComponent(q),headers:{'Content-Type':'application/x-www-form-urlencoded'}};
if(window.AbortSignal&&AbortSignal.timeout)opt.signal=AbortSignal.timeout(45000);
const r=await fetch(ep,opt);if(!r.ok)continue;
const j=await r.json();
return j.elements.filter(e=>e.geometry&&e.geometry.length>1).map(e=>{const t=e.tags||{};return{name:(t.name||t['tunnel:name']||'').split(';')[0],mw:/^motorway/.test(t.highway||'')||t.motorroad==='yes',pts:e.geometry.map(g=>[g.lat,g.lon])}});
}catch(e){}
}
return null;
}
async function loadMeta(){
try{const r=await fetch('data/meta.json',{cache:'no-cache'});meta=r.ok?await r.json():null}catch(e){meta=null}
const n=$('#ooklaNote');
if(!meta||!meta.quarter)n.textContent+='　※このサイトにはまだ実測データが入っていません。';
else{const [y,m]=meta.quarter.split('-').map(Number);n.textContent+=`　いま使っているのは${y}年${m}〜${m+2}月のデータです。`}
}
function shard(k){
if(!meta||!meta.quarter)return Promise.resolve(null);
if(!shardWait[k])shardWait[k]=fetch(`data/tiles/${k}.json`).then(r=>r.ok?r.json():{}).catch(()=>({})).then(j=>(shardCache[k]=j));
return shardWait[k];
}
const tileXY=(lat,lon,z=16)=>{const n=2**z,r=lat*Math.PI/180;return[Math.floor((lon+180)/360*n),Math.floor((1-Math.log(Math.tan(r)+1/Math.cos(r))/Math.PI)/2*n)]};
const tileBounds=(x,y,z=16)=>{const n=2**z,lon=v=>v/n*360-180,lat=v=>Math.atan(Math.sinh(Math.PI*(1-2*v/n)))*180/Math.PI;return[[lat(y+1),lon(x)],[lat(y),lon(x+1)]]};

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
function classify(A){
const rule=st.tunnel,P=A.P;
for(const p of P){
let r=null,why='測定データなし';
if(p.tile){
const [dn,up,lat]=p.tile,w=[];
r=lat>=150?.45:lat>=100?.3:lat>=60?.15:.05;
if(lat>=100)w.push('遅延が大きい');
if(dn<3000){r+=.2;w.push('下りが遅い')}
if(up<3000){r+=.2;w.push('上りが遅い')}
why=w.join('・');
}
if(p.tun&&rule!=='off'){const tr=(rule==='strict'||!p.tun.mw)?.6:.3;if(r==null||tr>r){r=tr;why=p.tun.name}}
p.r=r;p.why=why;p.l=lvl(r);p.tn=!!(p.tun&&why===p.tun.name);
}
if(rule==='off')return;
for(let i=0;i<P.length;i++){
const p=P[i];if(!p.tun)continue;
for(const dir of[-1,1])for(let j=i+dir;j>=0&&j<P.length&&Math.abs(P[j].t-p.t)<15;j+=dir){
const q=P[j];if(q.tun)break;
if((q.r??-1)<p.r){q.r=p.r;q.l=p.l;q.why=p.tun.name;q.tn=true}
}
}
}
async function analyse(R){
const C=R.geometry.coordinates.map(c=>[c[1],c[0]]),an=R.legs[0].annotation,t=[0],d=[0];
for(let i=0;i<an.duration.length;i++){t.push(t[i]+an.duration[i]);d.push(d[i]+an.distance[i])}
while(t.length<C.length){t.push(t[t.length-1]);d.push(d[d.length-1])}
const key=ll=>{const [x,y]=tileXY(ll[0],ll[1]);return[(x>>6)+'_'+(y>>6),x+','+y,x,y]};
await Promise.all([...new Set(C.map(ll=>key(ll)[0]))].map(shard));
const used=new Map();
const P=C.map((ll,i)=>{const [sk,tk,x,y]=key(ll),sh=shardCache[sk],tile=(sh&&sh[tk])||null;if(tile)used.set(tk,{x,y,tile});return{ll,t:t[i],d:d[i],tile,tun:null}});
const steps=[];let gi=0;
for(const s of R.legs[0].steps){
const loc=s.maneuver.location;let best=gi,bd=1e9;
for(let j=gi;j<C.length;j++){const dd=Math.abs(C[j][0]-loc[1])+Math.abs(C[j][1]-loc[0]);if(dd<bd){bd=dd;best=j;if(dd<2e-6)break}}
gi=best;
const mod=s.maneuver.modifier||'straight';
steps.push({i:best,d:d[best],type:s.maneuver.type,mod,name:(s.name||'').split(';')[0].trim(),ref:(s.ref||'').split(';')[0].trim(),text:instr(s.maneuver.type,mod)});
}
const A={R,P,steps,T:t[t.length-1],D:d[d.length-1],tiles:[...used.values()]};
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
if(last&&last.l===p.l&&last.why===p.why)last.b=c;
else{if(last)last.b=c;ev.push({l:p.l,why:p.why,tn:!!p.tn,a:c,b:c,i})}
}
return ev;
}
function conflicts(ev){
const out=[];
st.meetings.forEach(mt=>ev.forEach(e=>{if(e.l!=='warn'&&e.l!=='bad')return;const a=Math.max(e.a,mt.s),b=Math.min(e.b,mt.e);if(b>a)out.push({mt,ev:e,a,b})}));
return out.sort((x,y)=>x.a-y.a);
}
const score=conf=>conf.reduce((s,c)=>s+(c.b-c.a)*(c.ev.l==='bad'?10:2)*(c.mt.imp?3:1),0);
function plan(i,dep){const A=routes[i],ev=events(A,0,dep),conf=conflicts(ev);return{i,dep,arr:dep+A.T/60,ev,conf,score:score(conf)}}
function bestRoute(dep){let b=0,bp=null;routes.forEach((A,i)=>{const p=plan(i,dep);if(!bp||p.score<bp.score-1e-9||(Math.abs(p.score-bp.score)<1e-9&&A.T<routes[b].T)){b=i;bp=p}});return b}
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
L.polyline(A.P.map(p=>p.ll),{color:MC.na,weight:6,opacity:.55}).on('click',()=>{if(nav.on)return;sel=i;userPicked=true;render()}).bindTooltip(rname(i)+'（押すと切り替え）',{sticky:true}).addTo(routeLayer);
});
const A=routes[sel],P=A.P;
L.polyline(P.map(p=>p.ll),{color:'#fff',weight:12,opacity:.95,interactive:false}).addTo(routeLayer);
let s=0;
for(let i=1;i<=P.length;i++){
if(i<P.length&&P[i].l===P[s].l&&P[i].why===P[s].why&&!!P[i].tun===!!P[s].tun)continue;
const seg=P.slice(s,Math.min(i+1,P.length)),p=P[s];
if(seg.length>1)L.polyline(seg.map(q=>q.ll),{color:MC[p.l],weight:7,opacity:1,dashArray:p.tun?'3 9':null,lineCap:p.tun?'butt':'round'}).bindTooltip(LV[p.l]+(p.l!=='na'&&p.why?'：'+p.why:''),{sticky:true}).addTo(routeLayer);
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
$('#dep').value=fmt2(st.depart);$('#dl').value=fmt2(st.deadline);$('#tunnelRule').value=st.tunnel;
$('#gmap').href=`https://www.google.com/maps/dir/?api=1&origin=${encodeURIComponent(st.from==='現在地'&&st.fromLL?st.fromLL.join(','):st.from)}&destination=${encodeURIComponent(st.to)}&travelmode=driving`;
$('#actions').hidden=!routes.length;
if(!routes.length||nav.on)return;
const plans=routes.map((_,i)=>plan(i,st.depart)),best=bestRoute(st.depart);
$('#routes').innerHTML=routes.map((A,i)=>{
const p=plans[i],w=p.conf.some(c=>c.ev.l==='bad')?'bad':p.conf.length?'warn':'ok';
return`<button type="button" data-i="${i}" aria-pressed="${i===sel}"><b>${rname(i)}</b>${i===best?'<em>おすすめ</em>':''}<small>約${Math.round(A.T/60)}分・${(A.D/1000).toFixed(1)}km・<i class="dot l-${w}"></i>${w==='ok'?'会議中は安定':w==='warn'?'会議中に不安定あり':'会議中に止まりそう'}</small></button>`;
}).join('');
const cur=plans[sel],imp=cur.conf.filter(c=>c.mt.imp),bad=imp.filter(c=>c.ev.l==='bad'),badMin=bad.reduce((s,c)=>s+c.b-c.a,0);
const v=$('#verdict');
if(bad.length){v.className='verdict bad';v.innerHTML=`<div class="big">${esc(bad[0].mt.n)}の途中で、${durTxt(badMin)}止まりそうです</div>`}
else if(cur.conf.length){v.className='verdict warn';v.innerHTML='<div class="big">会議中に不安定な時間があります</div>'}
else{v.className='verdict ok';v.innerHTML='<div class="big">会議中はずっと安定しそうです</div>'}
const naMin=cur.ev.filter(e=>e.l==='na').reduce((s,e)=>s+e.b-e.a,0);
v.innerHTML+=`<div class="meta">${rname(sel)}／${fmt(cur.dep)}発 → ${fmt(cur.arr)}着${cur.arr>st.deadline?'（次の予定に間に合いません）':''}${naMin>=1?`<br>測定データのない区間が${durTxt(naMin)}あります`:''}</div>`;
$('#conf').innerHTML=cur.conf.length?cur.conf.map(c=>`<li class="${c.ev.l}"><span class="t">${fmt(c.a)}–${fmt(c.b)}</span>　${esc(c.mt.n)}${c.mt.imp?'（重要）':''}<br>${esc(c.ev.tn?c.ev.why:'通信の弱い区間（'+c.ev.why+'）')}：${LV[c.ev.l]}</li>`).join(''):'<li class="ok">重なっているところはありません</li>';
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
$('#sug').onclick=e=>{const b=e.target.closest('[data-s]');if(!b)return;const o=sg[+b.dataset.s];sel=o.p.i;userPicked=true;st.depart=o.p.dep;save();render()};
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
const rs=await osrm(a,b,3);
if(id!==gen)return;
dest=b;
routes=await Promise.all(rs.map(analyse));
sel=bestRoute(st.depart);
map.fitBounds(L.latLngBounds(routes[sel].P.map(p=>p.ll)),{padding:[30,30]});
render();
go.disabled=false;
status(`${routes.length}本のルートが見つかりました。トンネルを調べています…`);
const tuns=await tunnelsNear(rs);
if(id!==gen)return;
if(tuns){
applyTunnels(routes,tuns);
if(!userPicked)sel=bestRoute(st.depart);
if(nav.on){drawMap();renderNav()}else render();
status(`${routes.length}本のルートが見つかりました。${rname(sel)}の途中にあるトンネル：${tunnelRuns(routes[sel])}か所。${dataNote()}`);
}else status(`${routes.length}本のルートが見つかりました。トンネルの情報は取得できませんでした。${dataNote()}`);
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
const rs=await osrm(ll,dest,false),As=await Promise.all(rs.map(analyse));
routes=[As[0]];sel=0;Object.assign(nav,{i:0,tp:0,d:0,off:0,alt:null,tick:0});nav.spoken.clear();nav.alerted.clear();
drawMap();speak('ルートを引き直しました');
tunnelsNear(rs).then(t=>{if(t&&routes[0]===As[0]){applyTunnels(routes,t);drawMap();renderNav()}});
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
const rs=await osrm(nav.pos,dest,3),As=await Promise.all(rs.map(analyse)),tuns=await tunnelsNear(rs);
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
render();
}

/* ---------- 操作 ---------- */
$('#search').addEventListener('submit',e=>{e.preventDefault();st.from=$('#from').value.trim();st.to=$('#to').value.trim();if(st.from!=='現在地')st.fromLL=null;save();run()});
$('#here').addEventListener('click',async()=>{
try{status('現在地を調べています…');st.fromLL=await getPos();st.from='現在地';$('#from').value='現在地';save();map.setView(st.fromLL,15);status('現在地を出発地にしました。「ルートを調べる」を押してください。')}
catch(e){status(e.message,true)}
});
$('#nowBtn').addEventListener('click',()=>{st.depart=Math.ceil(clockNow());save();render()});
$('#routes').addEventListener('click',e=>{const b=e.target.closest('[data-i]');if(b){sel=+b.dataset.i;userPicked=true;render()}});
$('#dep').addEventListener('change',e=>{if(e.target.value){st.depart=toM(e.target.value);save();render()}});
$('#dl').addEventListener('change',e=>{if(e.target.value){st.deadline=toM(e.target.value);save();render()}});
$('#tunnelRule').addEventListener('change',e=>{st.tunnel=e.target.value;save();routes.forEach(classify);render()});
$('#showTiles').addEventListener('change',()=>drawMap());
$('#mts').addEventListener('input',e=>{
const r=e.target.closest('[data-i]');if(!r)return;
const i=+r.dataset.i,m=st.meetings[i],t=e.target;
if(t.id==='mn'+i)m.n=t.value;else if(t.id==='ms'+i&&t.value)m.s=toM(t.value);else if(t.id==='me'+i&&t.value)m.e=toM(t.value);else if(t.id==='mi'+i)m.imp=t.checked;
if(m.e<=m.s)m.e=m.s+5;
save();render();
});
$('#mts').addEventListener('click',e=>{const b=e.target.closest('[data-del]');if(!b)return;st.meetings.splice(+b.dataset.del,1);save();render();renderMeetings()});
$('#add').addEventListener('click',()=>{const s=Math.min(Math.round(st.depart)+15,23*60);st.meetings.push({n:'新しい会議',s,e:s+20,imp:false});save();render();renderMeetings()});
$('#navGo').addEventListener('click',()=>startNav(false));
$('#demoGo').addEventListener('click',()=>startNav(true));
$('#nvEnd').addEventListener('click',stopNav);
$('#nvVoice').addEventListener('click',()=>{st.voice=!st.voice;save();if(st.voice)speak('音声で案内します');else try{speechSynthesis.cancel()}catch(e){}renderNav()});
$('#nvCenter').addEventListener('click',()=>{nav.follow=true;if(nav.show)map.setView(nav.show,Math.max(map.getZoom(),16))});
$('#nvAlt').addEventListener('click',()=>reconsider(true));
$('#nvSpeed').addEventListener('click',()=>{nav.speed=nav.speed===12?40:12;renderNav()});
$('#nvSwitch').addEventListener('click',()=>{
if(!nav.alt)return;
routes=[nav.alt.B];sel=0;Object.assign(nav,{i:0,tp:0,d:0,off:0,alt:null,tick:0});nav.spoken.clear();nav.alerted.clear();
drawMap();renderNav();speak('ルートを切り替えました');
});
document.addEventListener('visibilitychange',async()=>{if(document.visibilityState==='visible'&&nav.on&&!nav.sim){try{if(navigator.wakeLock)nav.lock=await navigator.wakeLock.request('screen')}catch(e){}}});

$('#from').value=st.from;$('#to').value=st.to;
renderMeetings();render();
loadMeta().then(run);
window.__tsunagari={nav,get routes(){return routes},get sel(){return sel}};
}
