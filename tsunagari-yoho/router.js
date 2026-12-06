/* 道順を自分で探す部分。
   「大きな道だけの地図」（data/roads/）の上で、通信の弱い道ほど「時間が余計にかかる道」とみなし、
   いちばん軽い道順を探す（A* という探し方）。地図は必要なマスだけ、その場で読み込む。 */
(function(root){
'use strict';
const F_LINK=8,F_ONEWAY=16,F_TUNNEL=32,F_MOTORROAD=128;
const GEN_CAP=32,EXP_F=.85;
const fast=e=>(e.f&7)===0||!!(e.f&F_MOTORROAD);   // 高速道路・自動車専用道路
const RAD=Math.PI/180;
const distM=(a,b)=>{const kx=Math.cos((a[0]+b[0])/2*RAD)*111320;return Math.hypot((b[1]-a[1])*kx,(b[0]-a[0])*110540)};
const brg=(a,b)=>(Math.atan2((b[1]-a[1])*Math.cos(a[0]*RAD),b[0]-a[0])/RAD+360)%360;
const angDiff=(a,b)=>{const d=Math.abs(a-b)%360;return d>180?360-d:d};

/* 小さい順に取り出せる入れ物（二分ヒープ） */
class Heap{
constructor(){this.k=[];this.v=[]}
get size(){return this.k.length}
push(k,v){const K=this.k,V=this.v;let i=K.length;K.push(k);V.push(v);while(i>0){const p=(i-1)>>1;if(K[p]<=k)break;K[i]=K[p];V[i]=V[p];i=p}K[i]=k;V[i]=v}
pop(){const K=this.k,V=this.v,top=[K[0],V[0]],k=K.pop(),v=V.pop(),n=K.length;if(n){let i=0;for(;;){let c=2*i+1;if(c>=n)break;if(c+1<n&&K[c+1]<K[c])c++;if(K[c]>=k)break;K[i]=K[c];V[i]=V[c];i=c}K[i]=k;V[i]=v}return top}
}

function create(o){
const base=o.base||'data/roads/';
let index=null,ready=null,n2=2048,have=new Set();
const tileP=new Map(),loaded=new Set(),tileEdges=new Map(),adj=new Map(),nodeLL=new Map(),cross=new Set();
const txy=ll=>{const r=ll[0]*RAD;return[Math.floor((ll[1]+180)/360*n2),Math.floor((1-Math.log(Math.tan(r)+1/Math.cos(r))/Math.PI)/2*n2)]};
const tkey=ll=>txy(ll).join('_');

function init(){
if(!ready)ready=Promise.resolve(o.fetchJson(base+'index.json')).then(j=>{
if(!j||!j.tiles||!j.tiles.length)return false;
index=j;n2=2**(j.z||11);have=new Set(j.tiles);return true;
}).catch(()=>false);
return ready;
}

/* 道の途中の点（a から dm メートル）の位置 */
function at(e,dm){
const c=e.cum;let i=1;while(i<c.length-1&&c[i]<dm)i++;
const f=c[i]>c[i-1]?Math.min(1,Math.max(0,(dm-c[i-1])/(c[i]-c[i-1]))):0,p=e.pts[i-1],q=e.pts[i];
return[p[0]+(q[0]-p[0])*f,p[1]+(q[1]-p[1])*f];
}
/* 道ごとに、通信が「止まりそう／不安定／データなし」の区間の割合を出しておく */
async function weigh(list){
const need=new Set(),smp=[];
for(const e of list){
const n=Math.max(1,Math.round(e.len/250)),ps=[];
for(let k=0;k<n;k++){const p=at(e,e.len*(k+.5)/n);ps.push(p);for(const key of o.shardKeys(p[0],p[1]))need.add(key)}
smp.push(ps);
}
await o.loadShards([...need]);
list.forEach((e,i)=>{
let b=0,w=0,n=0;
for(const p of smp[i]){const l=o.levelAt(p[0],p[1]);if(l==='bad')b++;else if(l==='warn')w++;else if(l==='na')n++}
const m=smp[i].length;e.fb=b/m;e.fw=w/m;e.fn=n/m;
});
}
function loadTile(k){
if(tileP.has(k))return tileP.get(k);
const p=(async()=>{
const list=[];
if(have.has(k)){
let j=null;
try{j=await o.fetchJson(base+k+'.json')}catch(err){}
if(j&&j.e)for(const r of j.e){
const raw=r[6],n=raw.length/2;if(n<2)continue;
const pts=new Array(n);let la=raw[0],lo=raw[1];pts[0]=[la/1e5,lo/1e5];
for(let i=1;i<n;i++){la+=raw[2*i];lo+=raw[2*i+1];pts[i]=[la/1e5,lo/1e5]}
if(tkey(pts[0])!==tkey(pts[n-1])){const id=r[0]+'_'+r[1]+'_'+r[5]+'_'+raw[0]+'_'+raw[1]+'_'+n;if(cross.has(id))continue;cross.add(id)}
const cum=[0];for(let i=1;i<n;i++)cum.push(cum[i-1]+distM(pts[i-1],pts[i]));
const len=Math.max(1,r[5]),sc=cum[n-1]>0?len/cum[n-1]:1;for(let i=1;i<n;i++)cum[i]*=sc;
const e={a:r[0],b:r[1],f:r[2],spd:r[3],name:j.names[r[4]]||'',len,pts,cum,b0:brg(pts[0],pts[1]),b1:brg(pts[n-2],pts[n-1]),fb:0,fw:0,fn:0};
list.push(e);
nodeLL.set(e.a,pts[0]);nodeLL.set(e.b,pts[n-1]);
if(!adj.has(e.a))adj.set(e.a,[]);adj.get(e.a).push({e,fwd:true});
if(!(e.f&F_ONEWAY)){if(!adj.has(e.b))adj.set(e.b,[]);adj.get(e.b).push({e,fwd:false})}
}
if(list.length)await weigh(list);
}
tileEdges.set(k,list);loaded.add(k);
})();
tileP.set(k,p);return p;
}
/* 出発地と目的地を結ぶ帯の上のマスを、先にまとめて読み込む */
function prefetch(a,b){
const n=Math.max(1,Math.ceil(distM(a,b)/6000)),keys=new Set();
for(let i=0;i<=n;i++){const p=[a[0]+(b[0]-a[0])*i/n,a[1]+(b[1]-a[1])*i/n],[x,y]=txy(p);keys.add(x+'_'+y)}
return Promise.all([...keys].map(loadTile));
}

/* 場所の近くにある「大きな道」の上の点を、近い順にいくつか返す（高速道路とトンネルの中には直接は入れないので除く）。
   一番近い道が行き止まりや一方通行で使えないことがあるので、候補を複数持っておく */
async function snap(ll,max){
const keys=new Set(),dl=3000/110540,dn=3000/(111320*Math.cos(ll[0]*RAD));
for(const p of[[ll[0],ll[1]],[ll[0]+dl,ll[1]+dn],[ll[0]+dl,ll[1]-dn],[ll[0]-dl,ll[1]+dn],[ll[0]-dl,ll[1]-dn]])keys.add(tkey(p));
await Promise.all([...keys].map(loadTile));
const kx=Math.cos(ll[0]*RAD)*111320,ky=110540,out=[];
for(const k of keys)for(const e of tileEdges.get(k)||[]){
if(fast(e)||(e.f&F_TUNNEL)||((e.f&F_LINK)&&(e.f&7)<=1))continue;
let best=null;
for(let i=0;i<e.pts.length-1;i++){
const p=e.pts[i],q=e.pts[i+1],px=(p[1]-ll[1])*kx,py=(p[0]-ll[0])*ky,vx=(q[1]-p[1])*kx,vy=(q[0]-p[0])*ky,L2=vx*vx+vy*vy;
const t=L2>0?Math.min(1,Math.max(0,-(px*vx+py*vy)/L2)):0,d=Math.hypot(px+vx*t,py+vy*t);
if(!best||d<best.d)best={e,d,pos:e.cum[i]+(e.cum[i+1]-e.cum[i])*t,ll:[p[0]+(q[0]-p[0])*t,p[1]+(q[1]-p[1])*t]};
}
if(best&&best.d<8000)out.push(best);
}
out.sort((x,y)=>x.d-y.d);
return out.length?out.filter(c=>c.d<=Math.max(700,out[0].d*2.5+300)).slice(0,max||8):[];
}

/* 道の一部（a から s0〜s1 メートル）の形。back なら逆向きに並べる */
function slice(e,s0,s1,back){
const out=[at(e,s0)];
for(let i=1;i<e.pts.length-1;i++)if(e.cum[i]>s0+.5&&e.cum[i]<s1-.5)out.push(e.pts[i]);
out.push(at(e,s1));
return back?out.reverse():out;
}

/* 道順を探す。opt.lambda が大きいほど、通信の弱い道を強く避ける */
async function search(SA,SB,opt){
if(!Array.isArray(SA))SA=[SA];if(!Array.isArray(SB))SB=[SB];
if(!SA.length||!SB.length)return null;
const lam=opt.lambda||0,dep=opt.depart||0,meet=opt.meetings||[],rule=opt.tunnel||'std',tgt=SB[0].ll,VM=110/3.6,pen=opt.pen||null;   // pen：すでに見つけた道に重みを足して、別の通り道を探させる
const ACC=15/3.6;                                // 出発地・目的地と大きな道のあいだは、時速15kmで進むとみなす
const slack=Math.max(...SB.map(c=>distM(c.ll,tgt)));
const mult=c=>{let m=.25;for(const x of meet)if(c>=x.s&&c<x.e)m=Math.max(m,10*(({高:3,中:1,低:.4})[x.pr]||(x.imp?3:1)));return m};
const wf=e=>(e.f&F_TUNNEL)&&rule!=='off'?((rule==='strict'||!fast(e))?1:.3):e.fb+e.fw*.3+e.fn*.2;
// 道1本ぶんの [かかる秒, 重さ]。信号などの分として、高速道路以外は1本あたり5秒を足す
// 所要時間は app.js と同じ直し方：一般道は時速32kmを上限に、高速道路・自動車専用道路は時間を0.85倍（Googleマップの「渋滞なし」の時間に合わせた値）
const cost=(e,frac,el)=>{const t=(fast(e)?e.len*frac/(e.spd/3.6)*EXP_F:e.len*frac/(Math.min(e.spd,GEN_CAP)/3.6))+((e.f&7)===0?0:5*frac);return[t,(t+lam*t*wf(e)*mult(dep+(el+t/2)/60))*(pen&&pen.get(e)||1)]};
const L=new Map(),heap=new Heap();
const relax=(u,g,el,prev,ref,src)=>{const l=L.get(u);if(l&&l.g<=g)return;L.set(u,{g,el,prev,ref,src,done:false});heap.push(g+Math.max(0,distM(nodeLL.get(u),tgt)-slack)/VM,u)};
const goal=new Map(),addGoal=(n,o)=>{if(!goal.has(n))goal.set(n,[]);goal.get(n).push(o)};
for(const sb of SB){const te=sb.e,ft=sb.pos/te.len,acc=sb.d/ACC;addGoal(te.a,{sb,fwd:true,frac:ft,acc});if(!(te.f&F_ONEWAY))addGoal(te.b,{sb,fwd:false,frac:1-ft,acc})}
let best=null;                                   // {g, el, node(-1なら出発と同じ道の上), fwd, sa, sb}
for(const sa of SA){
const se=sa.e,fs=sa.pos/se.len,acc=sa.d/ACC;
for(const sb of SB)if(sb.e===se){const ft=sb.pos/se.len;if(ft>=fs||!(se.f&F_ONEWAY)){const c=cost(se,Math.abs(ft-fs),acc),g=acc+c[1]+sb.d/ACC;if(!best||g<best.g)best={g,el:acc+c[0]+sb.d/ACC,node:-1,sa,sb}}}
{const c=cost(se,1-fs,acc);relax(se.b,acc+c[1],acc+c[0],-1,{e:se,fwd:true},sa)}
if(!(se.f&F_ONEWAY)){const c=cost(se,fs,acc);relax(se.a,acc+c[1],acc+c[0],-1,{e:se,fwd:false},sa)}
}
let pops=0;
while(heap.size){
const [f,u]=heap.pop(),l=L.get(u);
if(l.done)continue;
if(best&&f>=best.g)break;
l.done=true;
if(++pops>1500000)return null;
const gs=goal.get(u);
if(gs)for(const o of gs){const c=cost(o.sb.e,o.frac,l.el),g=l.g+c[1]+o.acc;if(!best||g<best.g)best={g,el:l.el+c[0]+o.acc,node:u,fwd:o.fwd,sb:o.sb}}
const [tx,ty]=txy(nodeLL.get(u)),k=tx+'_'+ty;
if(!loaded.has(k)){
for(let dx=-1;dx<=1;dx++)for(let dy=-1;dy<=1;dy++)if(dx||dy)loadTile((tx+dx)+'_'+(ty+dy));   // となりのマスも先に読み始めておく
await loadTile(k);
}
const inB=l.ref.fwd?l.ref.e.b1:(l.ref.e.b0+180)%360;
for(const r of adj.get(u)||[]){
if(r.e===l.ref.e)continue;                       // 同じ道をすぐ引き返さない
if(opt.noFast&&fast(r.e))continue;               // 高速道路を使わない道を探すとき
const v=r.fwd?r.e.b:r.e.a;if(v===u)continue;
const d=angDiff(inB,r.fwd?r.e.b0:(r.e.b1+180)%360),pen=d>150?150:d>60?8:0,c=cost(r.e,1,l.el+pen);   // 交差点での折り返し（Uターン）は強く避ける
relax(v,l.g+pen+c[1],l.el+pen+c[0],u,r,l.src);
}
}
if(!best)return null;
// たどった道を、出発側から順に並べ直す
const segs=[];let sa,sb=best.sb;
if(best.node<0){sa=best.sa;segs.push({e:sa.e,s0:Math.min(sa.pos,sb.pos),s1:Math.max(sa.pos,sb.pos),back:sb.pos<sa.pos})}
else{
const te=sb.e;
segs.push(best.fwd?{e:te,s0:0,s1:sb.pos,back:false}:{e:te,s0:sb.pos,s1:te.len,back:true});
let u=best.node;
for(;;){const l=L.get(u);if(l.prev<0){sa=l.src;segs.push(l.ref.fwd?{e:sa.e,s0:sa.pos,s1:sa.e.len,back:false}:{e:sa.e,s0:0,s1:sa.pos,back:true});break}
segs.push({e:l.ref.e,s0:0,s1:l.ref.e.len,back:!l.ref.fwd});u=l.prev}
segs.reverse();
}
const pts=[];let D=0;
let EL=0;
for(const s of segs){const g=slice(s.e,s.s0,s.s1,s.back);s.d0=D;D+=s.s1-s.s0;s.t0=EL;EL+=cost(s.e,(s.s1-s.s0)/s.e.len,EL)[0];s.t1=EL;for(const p of g){const q=pts[pts.length-1];if(!q||q[0]!==p[0]||q[1]!==p[1])pts.push(p)}}
const by=new Map();for(const s of segs)if(s.e.name)by.set(s.e.name,(by.get(s.e.name)||0)+s.s1-s.s0);
return{segs,pts,D,T:best.el,cost:best.g,lambda:lam,noFast:!!opt.noFast,pops,sa,sb,
key:segs.map(s=>s.e.a+(s.back?'<':'>')+s.e.b+':'+s.e.len).join('|'),
roads:[...by].filter(r=>r[1]>=D*.08).sort((x,y)=>y[1]-x[1]).slice(0,2).map(r=>r[0])};
}

/* 探した道順を、道順サービスに「この点を、この向きで通って」と伝えるための通過点を選ぶ。
   点は必ず大きな道の上（地図の点そのもの）に置くので、細い道に引っぱられない */
function vias(path,max){
const D=path.D,S=Math.min(30000,Math.max(1200,D/(max||40))),cand=[];
for(const s of path.segs){
if(s.e.f&F_LINK)continue;                          // 出入口や連絡路には置かない（道順サービスが迷いやすい）
const e=s.e,n=e.pts.length,add=(dm,ll,i)=>{
if(dm<s.s0+60||dm>s.s1-60||dm<60||dm>e.len-60)return;
const p=e.pts[Math.max(0,i-1)],q=e.pts[Math.min(n-1,i+1)],b=s.back?brg(q,p):brg(p,q);
cand.push({ll,b:Math.round(b),d:s.d0+(s.back?s.s1-dm:dm-s.s0),soft:!!(e.f&F_TUNNEL)});
};
if(n>2)for(let i=1;i<n-1;i++)add(e.cum[i],e.pts[i],i);
else if(e.len>=200){const m=e.len/2;if(m>=s.s0+60&&m<=s.s1-60)cand.push({ll:at(e,m),b:Math.round(s.back?brg(e.pts[1],e.pts[0]):brg(e.pts[0],e.pts[1])),d:s.d0+(s.back?s.s1-m:m-s.s0),soft:!!(e.f&F_TUNNEL),mid:true})}
}
cand.sort((x,y)=>x.d-y.d);
const out=[],tail=Math.min(700,D*.15);         // 目的地の手前は道順サービスにまかせる
let next=Math.min(S,Math.max(250,D*.08));
while(next<D-tail){
let pick=null,ps=1e18;
for(const c of cand){if(c.d<next-S*.45||c.d>D-tail)continue;if(c.d>next+S*.45)break;const sc=Math.abs(c.d-next)+(c.soft?S*.3:0)+(c.mid?S*.1:0);if(sc<ps){ps=sc;pick=c}}
if(pick&&(!out.length||pick.d>out[out.length-1].d+200)){out.push(pick);next=pick.d+S}else next+=S*.5;
}
return out;
}

/* ルートが通るあたりのトンネル（大きな道の分）を、地図から取り出す。lines：ルートごとの点の列 */
async function tunnels(lines){
const keys=new Set();
for(const pts of lines)for(let i=0;i<pts.length;i++)keys.add(tkey(pts[i]));
await Promise.all([...keys].map(loadTile));
const out=[],seen=new Set();
for(const k of keys)for(const e of tileEdges.get(k)||[])if((e.f&F_TUNNEL)&&!seen.has(e)){seen.add(e);out.push({name:e.name,mw:fast(e),pts:e.pts})}
return out;
}

return{init,snap,prefetch,search,vias,tunnels,stats:()=>({tiles:loaded.size,nodes:nodeLL.size,index})};
}
const api={create,distM,brg};
if(typeof module!=='undefined'&&module.exports)module.exports=api;else root.TsRouter=api;
})(typeof window!=='undefined'?window:globalThis);
