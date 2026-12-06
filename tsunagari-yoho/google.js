/* Google Maps Platform をつかう部分（地図・混雑を考えた道順・場所の候補）。
   お金がかからないように、このブラウザで1日に使う回数に上限を置く。上限を超えたら、無料の地図・道順（地理院地図・OSRM）に戻る。
   Googleの決まりで、Googleの道順や場所の候補は Googleの地図の上でしか見せられない。なので Googleの地図が出ているときだけ使う。
   キーは https://yuta557.github.io/* からしか使えないように、Google Cloud 側で制限してある。 */
(function(root){
'use strict';
const KEY='AIzaSyDsofgfSYikWxXIY6M3jMrFS-f4fLhLCdg';
// 1日の上限（このブラウザで）。無料で使える回数：地図の表示は月10,000回、混雑を考えた道順は月5,000回、場所の候補は月10,000回
const LIM={maps:20,routes:100,places:150};
const SK='tsunagari.gquota';
const day=()=>{const n=new Date();return`${n.getFullYear()}-${n.getMonth()+1}-${n.getDate()}`};
let q={d:day(),maps:0,routes:0,places:0};
try{const s=JSON.parse(localStorage.getItem(SK)||'null');if(s&&s.d===q.d)q=Object.assign(q,s)}catch(e){}
const save=()=>{try{localStorage.setItem(SK,JSON.stringify(q))}catch(e){}};
const roll=()=>{if(q.d!==day())q={d:day(),maps:0,routes:0,places:0}};
const can=(k,n)=>{roll();return q[k]+(n||1)<=LIM[k]};
const use=(k,n)=>{roll();q[k]+=n||1;save()};
// localhost などでは キーが使えないので、最初から使わない
const allowedHost=/(^|\.)github\.io$/.test(location.hostname)||!!root.__tsGoogleTest;   // __tsGoogleTest：手元での試験用
let active=false;        // Googleの地図が出ているか

/* ---------- 地図（Leaflet の上に Googleの地図を出す） ---------- */
let loadP=null;
function loadMaps(){
if(!allowedHost)return Promise.resolve(false);
if(root.google&&root.google.maps)return Promise.resolve(true);
if(loadP)return loadP;
if(!can('maps'))return Promise.resolve(false);
loadP=new Promise(res=>{
const cb='__tsGmaps'+Date.now();
const done=ok=>{clearTimeout(to);delete root[cb];res(ok)};
const to=setTimeout(()=>done(false),12000);
root[cb]=()=>done(!!(root.google&&root.google.maps));
root.gm_authFailure=()=>{active=false;if(root.__tsOnGoogleFail)root.__tsOnGoogleFail()};   // キーが使えなかったとき
const s=document.createElement('script');
s.src=`https://maps.googleapis.com/maps/api/js?key=${KEY}&v=weekly&language=ja&region=JP&loading=async&callback=${cb}`;
s.async=true;s.onerror=()=>done(false);
document.head.appendChild(s);
}).then(ok=>{if(ok)use('maps');return ok});
return loadP;
}
// type: 'roadmap'（地図）か 'hybrid'（航空写真）
async function layer(type,attribution){
const ok=await loadMaps();
if(!ok||!(root.L&&L.gridLayer&&L.gridLayer.googleMutant))return null;
return L.gridLayer.googleMutant({type,maxZoom:20,attribution:attribution||''});
}

/* ---------- 道順（Routes API。混雑を考えた時間） ---------- */
function decode(str){
const out=[];let i=0,lat=0,lng=0;
while(i<str.length){
let b,sh=0,r=0;do{b=str.charCodeAt(i++)-63;r|=(b&31)<<sh;sh+=5}while(b>=32);lat+=r&1?~(r>>1):r>>1;
sh=0;r=0;do{b=str.charCodeAt(i++)-63;r|=(b&31)<<sh;sh+=5}while(b>=32);lng+=r&1?~(r>>1):r>>1;
out.push([lat/1e5,lng/1e5]);
}
return out;
}
const RAD=Math.PI/180;
const dist=(a,b)=>{const kx=Math.cos((a[0]+b[0])/2*RAD)*111320;return Math.hypot((b[1]-a[1])*kx,(b[0]-a[0])*110540)};
const MOD={TURN_LEFT:['turn','left'],TURN_RIGHT:['turn','right'],TURN_SLIGHT_LEFT:['turn','slight left'],TURN_SLIGHT_RIGHT:['turn','slight right'],
TURN_SHARP_LEFT:['turn','sharp left'],TURN_SHARP_RIGHT:['turn','sharp right'],UTURN_LEFT:['turn','uturn'],UTURN_RIGHT:['turn','uturn'],
STRAIGHT:['continue','straight'],RAMP_LEFT:['on ramp','left'],RAMP_RIGHT:['on ramp','right'],MERGE:['merge','straight'],
FORK_LEFT:['fork','slight left'],FORK_RIGHT:['fork','slight right'],ROUNDABOUT_LEFT:['roundabout','left'],ROUNDABOUT_RIGHT:['roundabout','right'],
ROUNDABOUT_SHARP_LEFT:['roundabout','left'],ROUNDABOUT_SHARP_RIGHT:['roundabout','right'],ROUNDABOUT_SLIGHT_LEFT:['roundabout','left'],
ROUNDABOUT_SLIGHT_RIGHT:['roundabout','right'],ROUNDABOUT_STRAIGHT:['roundabout','straight'],ROUNDABOUT_U_TURN:['roundabout','uturn'],
DEPART:['depart','straight'],NAME_CHANGE:['new name','straight']};
// 案内文から道の名前を取り出す（高速道路かどうかの見分けに使う）
const ROAD=/([^\s、。,()（）]*?(?:高速道路|自動車道|高速|国道\d+号線?|[都道府県]道\d+号線?|バイパス|有料道路|新道|ハイウェイ))/;
const nameOf=t=>{const m=(t||'').match(ROAD);return m?m[1].replace(/^.*[をにへ]/,''):''};
// Google の答えを、このサイトがもともと使っていた形（OSRM の形）に直す
function toRoute(r){
const dur=parseFloat(r.duration)||0,sdur=parseFloat(r.staticDuration)||dur,f=sdur>0?dur/sdur:1;
const coords=[],dd=[],dt=[],steps=[];
const legs=r.legs||[];
for(const leg of legs)for(const s of leg.steps||[]){
const pts=s.polyline&&s.polyline.encodedPolyline?decode(s.polyline.encodedPolyline):[];
if(!pts.length)continue;
const ni=s.navigationInstruction||{},[type,mod]=MOD[ni.maneuver]||(steps.length?['continue','straight']:['depart','straight']);
const at=coords.length?coords.length-1:0;
steps.push({maneuver:{type:steps.length?type:'depart',modifier:mod,location:[pts[0][1],pts[0][0]]},name:nameOf(ni.instructions),ref:'',_i:at});
let L=0;const seg=[];for(let i=1;i<pts.length;i++){const l=dist(pts[i-1],pts[i]);seg.push(l);L+=l}
const sd=parseFloat(s.staticDuration)||0,sm=s.distanceMeters||L;
pts.forEach((p,i)=>{
if(!coords.length){coords.push([p[1],p[0]]);return}
if(i===0){const c=coords[coords.length-1];if(c[0]===p[1]&&c[1]===p[0])return;dd.push(0);dt.push(0);coords.push([p[1],p[0]]);return}
const w=L>0?seg[i-1]/L:0;dd.push(sm*w);dt.push(sd*f*w);coords.push([p[1],p[0]]);
});
}
if(coords.length<2){const p=decode((r.polyline&&r.polyline.encodedPolyline)||'');for(const c of p)coords.push([c[1],c[0]])}
while(dd.length<coords.length-1){dd.push(0);dt.push(0)}
const last=coords[coords.length-1];
steps.push({maneuver:{type:'arrive',modifier:'straight',location:last},name:'',ref:''});
return{google:true,traffic:f,distance:r.distanceMeters||dd.reduce((a,b)=>a+b,0),duration:dur,
geometry:{coordinates:coords},legs:[{annotation:{duration:dt,distance:dd},steps}]};
}
// dep：出発（その日の0時からの分）。過去の時刻は使えないので、今より前なら null を返す
function depISO(dep){
const n=new Date(),d=new Date(n.getFullYear(),n.getMonth(),n.getDate(),0,0,0,0);
d.setTime(d.getTime()+dep*60000);
// 出発の時刻がもう過ぎているときは、来週の同じ曜日・同じ時刻で聞く（Googleは過去の時刻を受け付けない。いつもの混み方は曜日と時刻で決まるので、来週の同じ時刻で近い答えになる）
if(d.getTime()<n.getTime()-60000)d.setTime(d.getTime()+7*86400000);
if(d.getTime()<n.getTime()+60000)d.setTime(n.getTime()+60000);
return d.toISOString();
}
async function routes(a,b,dep,alts,noToll){
if(!active||!can('routes'))return null;
const iso=depISO(dep);
const body={origin:{location:{latLng:{latitude:a[0],longitude:a[1]}}},destination:{location:{latLng:{latitude:b[0],longitude:b[1]}}},
travelMode:'DRIVE',routingPreference:'TRAFFIC_AWARE',computeAlternativeRoutes:alts!==false,languageCode:'ja',regionCode:'JP',units:'METRIC',polylineQuality:'HIGH_QUALITY'};
if(iso)body.departureTime=iso;
if(noToll)body.routeModifiers={avoidTolls:true};
use('routes');
const r=await fetch('https://routes.googleapis.com/directions/v2:computeRoutes',{method:'POST',headers:{'Content-Type':'application/json','X-Goog-Api-Key':KEY,
'X-Goog-FieldMask':'routes.duration,routes.staticDuration,routes.distanceMeters,routes.polyline.encodedPolyline,routes.legs.steps.distanceMeters,routes.legs.steps.staticDuration,routes.legs.steps.polyline.encodedPolyline,routes.legs.steps.navigationInstruction'},
body:JSON.stringify(body)});
if(!r.ok)throw new Error('google routes '+r.status);
const j=await r.json();
if(!j.routes||!j.routes.length)return[];
return j.routes.map(toRoute);
}
// 所要時間（秒）と距離（m）だけを聞く。道の形は聞かないので答えが小さい。
// vias：この道を通ってほしい点（向きつき。10個まで。10個を超えると高い料金になる）。vias があるときは、その道1本だけを聞く
async function times(a,b,dep,vias,noToll){
if(!active||!can('routes'))return null;
const iso=depISO(dep);if(!iso)return null;
use('routes');
const body={origin:{location:{latLng:{latitude:a[0],longitude:a[1]}}},destination:{location:{latLng:{latitude:b[0],longitude:b[1]}}},
travelMode:'DRIVE',routingPreference:'TRAFFIC_AWARE',computeAlternativeRoutes:!vias,departureTime:iso,languageCode:'ja',regionCode:'JP'};
if(noToll)body.routeModifiers={avoidTolls:true};
if(vias&&vias.length)body.intermediates=vias.slice(0,10).map(v=>({via:true,location:{latLng:{latitude:v.ll[0],longitude:v.ll[1]},heading:v.h}}));
const r=await fetch('https://routes.googleapis.com/directions/v2:computeRoutes',{method:'POST',headers:{'Content-Type':'application/json','X-Goog-Api-Key':KEY,'X-Goog-FieldMask':'routes.duration,routes.distanceMeters'},
body:JSON.stringify(body)});
if(!r.ok)return null;
const j=await r.json();
return(j.routes||[]).map(x=>({T:parseFloat(x.duration)||0,D:x.distanceMeters||0}));
}

// 立ち寄り先（スマホのGoogleマップに渡す点）を通ったときの、区間ごとの距離（m）を聞く。
// 混雑を入れない聞き方なので安い料金の枠（Essentials）で済む
async function legs(a,b,pts){
if(!active||!can('routes'))return null;
use('routes');
const L=ll=>({location:{latLng:{latitude:ll[0],longitude:ll[1]}}});
const body={origin:L(a),destination:L(b),travelMode:'DRIVE',routingPreference:'TRAFFIC_UNAWARE',intermediates:pts.map(L),languageCode:'ja',regionCode:'JP'};
const r=await fetch('https://routes.googleapis.com/directions/v2:computeRoutes',{method:'POST',headers:{'Content-Type':'application/json','X-Goog-Api-Key':KEY,'X-Goog-FieldMask':'routes.legs.distanceMeters'},
body:JSON.stringify(body)});
if(!r.ok)return null;
const j=await r.json(),x=(j.routes||[])[0];
return x&&x.legs?x.legs.map(l=>l.distanceMeters||0):null;
}

/* ---------- 場所の候補（Places API (New)） ---------- */
let token=null;
const newToken=()=>(root.crypto&&crypto.randomUUID)?crypto.randomUUID():String(Date.now())+Math.random().toString(16).slice(2);
async function suggest(q,near,signal){
if(!active||!can('places'))return null;
if(!token)token=newToken();
const body={input:q,languageCode:'ja',regionCode:'jp',includedRegionCodes:['jp'],sessionToken:token};
if(near)body.locationBias={circle:{center:{latitude:near[0],longitude:near[1]},radius:50000}};
use('places');
const r=await fetch('https://places.googleapis.com/v1/places:autocomplete',{method:'POST',signal,headers:{'Content-Type':'application/json','X-Goog-Api-Key':KEY},body:JSON.stringify(body)});
if(!r.ok)return null;
const j=await r.json();
return(j.suggestions||[]).map(s=>s.placePrediction).filter(Boolean).map(p=>({t:(p.structuredFormat&&p.structuredFormat.mainText&&p.structuredFormat.mainText.text)||p.text.text,
h:(p.structuredFormat&&p.structuredFormat.secondaryText&&p.structuredFormat.secondaryText.text||'').replace(/^日本、\s*/,''),pid:p.placeId}));
}
// 候補を選んだときに、その場所の緯度経度を聞く（ここで1回の検索がひと区切り）
async function placeLL(pid){
const tk=token;token=null;
if(!active)return null;
const r=await fetch(`https://places.googleapis.com/v1/places/${encodeURIComponent(pid)}?languageCode=ja`+(tk?'&sessionToken='+encodeURIComponent(tk):''),{headers:{'X-Goog-Api-Key':KEY,'X-Goog-FieldMask':'location'}});
if(!r.ok)return null;
const j=await r.json();
return j.location?[j.location.latitude,j.location.longitude]:null;
}

root.TsGoogle={loadMaps,layer,routes,times,legs,suggest,placeLL,
get active(){return active},set active(v){active=!!v},
left:()=>{roll();return{maps:LIM.maps-q.maps,routes:LIM.routes-q.routes,places:LIM.places-q.places}},
can,allowedHost};
})(window);
