/* カレンダーとのやりとり。
   読み込み：カレンダーアプリから書き出した予定ファイル（.ics）を読んで、今日の時間の決まった予定を取り出す。
   書き出し：移動の予定（出発〜到着と、通信が弱くなりそうな時間のメモ）を .ics ファイルや Googleカレンダーのリンクにする。
   どこにもデータは送らない（ファイルは、この端末の中だけで読む）。 */
(function(root){
'use strict';
// 予定の名前・場所・説明にこれが入っていたら「オンライン会議」とみなす
const ONLINE=/zoom\.us|meet\.google\.com|teams\.microsoft\.com|teams\.live\.com|webex\.com|whereby\.com|skype\.com|オンライン|リモート|ウェブ会議|web ?会議|ビデオ会議|\bzoom\b|\bteams\b|google ?meet|\bwebex\b/i;
const WD=['SU','MO','TU','WE','TH','FR','SA'];
const pad=n=>String(n).padStart(2,'0');
const dayKey=d=>d.getFullYear()*10000+(d.getMonth()+1)*100+d.getDate();
const midnight=d=>new Date(d.getFullYear(),d.getMonth(),d.getDate());
const unesc=s=>s.replace(/\\n/gi,'\n').replace(/\\([,;\\])/g,'$1');
// 長い行は次の行の頭に空白を置いて続ける決まりなので、元の1行に戻す
const unfold=text=>text.replace(/\r\n/g,'\n').replace(/\r/g,'\n').replace(/\n[ \t]/g,'').split('\n');

/* ある時刻に、その時間帯（例：Asia/Tokyo）の時計が世界標準時から何ミリ秒ずれているか */
function tzOffsetMs(utcMs,tz){
const p=new Intl.DateTimeFormat('en-US',{timeZone:tz,hourCycle:'h23',year:'numeric',month:'2-digit',day:'2-digit',hour:'2-digit',minute:'2-digit',second:'2-digit'}).formatToParts(new Date(utcMs));
const g=t=>+p.find(x=>x.type===t).value;
return Date.UTC(g('year'),g('month')-1,g('day'),g('hour'),g('minute'),g('second'))-utcMs;
}
/* 20261204T133000Z ／ 20261204T133000（TZID付き・なし）／ 20261204（終日）を日時に直す */
function parseDate(val,params){
const m=/^(\d{4})(\d{2})(\d{2})(?:T(\d{2})(\d{2})(\d{2})?(Z)?)?$/.exec(String(val).trim());
if(!m)return null;
const y=+m[1],mo=+m[2]-1,d=+m[3];
if(m[4]==null)return{date:new Date(y,mo,d),allDay:true};
const h=+m[4],mi=+m[5],s=+(m[6]||0);
if(m[7])return{date:new Date(Date.UTC(y,mo,d,h,mi,s)),allDay:false};
const tz=params&&params.TZID;
if(tz){try{const guess=Date.UTC(y,mo,d,h,mi,s);let off=tzOffsetMs(guess,tz);off=tzOffsetMs(guess-off,tz);return{date:new Date(guess-off),allDay:false}}catch(e){}}
return{date:new Date(y,mo,d,h,mi,s),allDay:false};
}

/* .ics の中身から予定を取り出す */
function parse(text){
const out=[];let cur=null,nest=0;
for(const line of unfold(text)){
if(/^BEGIN:VEVENT/i.test(line)){cur={exdates:[]};nest=0;continue}
if(!cur)continue;
if(/^END:VEVENT/i.test(line)){if(cur.start)out.push(cur);cur=null;continue}
if(/^BEGIN:/i.test(line)){nest++;continue}          // 予定の中の通知（VALARM）などは読み飛ばす
if(/^END:/i.test(line)){nest--;continue}
if(nest>0)continue;
const i=line.indexOf(':');if(i<0)continue;
const head=line.slice(0,i).split(';'),name=head[0].toUpperCase(),val=line.slice(i+1),params={};
for(const h of head.slice(1)){const k=h.indexOf('=');if(k>0)params[h.slice(0,k).toUpperCase()]=h.slice(k+1).replace(/^"|"$/g,'')}
if(name==='SUMMARY')cur.summary=unesc(val);
else if(name==='LOCATION')cur.location=unesc(val);
else if(name==='DESCRIPTION')cur.description=unesc(val);
else if(name==='URL'||name==='CONFERENCE'||name==='X-GOOGLE-CONFERENCE'||name==='X-MICROSOFT-SKYPETEAMSMEETINGURL'||name==='X-MICROSOFT-ONLINEMEETINGCONFLINK')cur.link=(cur.link?cur.link+' ':'')+val;
else if(name==='UID')cur.uid=val;
else if(name==='STATUS')cur.status=val.toUpperCase();
else if(name==='DTSTART'){const p=parseDate(val,params);if(p){cur.start=p.date;cur.allDay=p.allDay}}
else if(name==='DTEND'){const p=parseDate(val,params);if(p)cur.end=p.date}
else if(name==='DURATION'){const m=/^P(?:(\d+)W)?(?:(\d+)D)?(?:T(?:(\d+)H)?(?:(\d+)M)?(?:(\d+)S)?)?$/.exec(val.trim());if(m)cur.durMin=(+(m[1]||0))*10080+(+(m[2]||0))*1440+(+(m[3]||0))*60+(+(m[4]||0))}
else if(name==='RRULE'){cur.rrule={};for(const kv of val.split(';')){const k=kv.indexOf('=');if(k>0)cur.rrule[kv.slice(0,k).toUpperCase()]=kv.slice(k+1)}}
else if(name==='EXDATE'){for(const v of val.split(',')){const p=parseDate(v,params);if(p)cur.exdates.push(p.date)}}
else if(name==='RECURRENCE-ID'){const p=parseDate(val,params);if(p)cur.recId=p.date}
}
return out;
}

/* くり返しの予定が、その日にあるかどうか（毎日・毎週・毎月・毎年の、よくある形だけ）。あれば、その日の開始時刻を返す */
function occursOn(ev,day){
const s=ev.start,d0=midnight(day);
if(dayKey(s)===dayKey(d0))return s;
const r=ev.rrule;
if(!r||midnight(s)>d0)return null;
const occ=new Date(d0.getFullYear(),d0.getMonth(),d0.getDate(),s.getHours(),s.getMinutes(),s.getSeconds());
if(r.UNTIL){const u=parseDate(r.UNTIL,{});if(u&&occ>new Date(u.date.getTime()+(u.allDay?86399000:0)))return null}
const iv=Math.max(1,+(r.INTERVAL||1)),days=Math.round((d0-midnight(s))/864e5);
let ok=false;
if(r.FREQ==='DAILY')ok=days%iv===0;
else if(r.FREQ==='WEEKLY'){
const by=(r.BYDAY||WD[s.getDay()]).split(',').map(x=>x.replace(/^[+-]?\d+/,''));
const w0=new Date(s.getFullYear(),s.getMonth(),s.getDate()-s.getDay()),w=Math.floor(Math.round((d0-w0)/864e5)/7);
ok=by.includes(WD[d0.getDay()])&&w%iv===0;
}else if(r.FREQ==='MONTHLY'){
const mo=(d0.getFullYear()-s.getFullYear())*12+d0.getMonth()-s.getMonth();
if(r.BYDAY){
const m=/^([+-]?\d+)?([A-Z]{2})$/.exec(r.BYDAY.split(',')[0]);
if(m){const nth=+(m[1]||r.BYSETPOS||0),n=Math.ceil(d0.getDate()/7),last=d0.getDate()+7>new Date(d0.getFullYear(),d0.getMonth()+1,0).getDate();
ok=d0.getDay()===WD.indexOf(m[2])&&(nth===0||nth===n||(nth===-1&&last))&&mo%iv===0}
}else ok=d0.getDate()===+(r.BYMONTHDAY||s.getDate())&&mo%iv===0;
}else if(r.FREQ==='YEARLY')ok=d0.getMonth()===s.getMonth()&&d0.getDate()===s.getDate()&&(d0.getFullYear()-s.getFullYear())%iv===0;
if(!ok)return null;
if(r.COUNT){                                       // 回数の決まったくり返し：最初から数えて、回数を超えていないか
const bare={start:s,exdates:[],rrule:Object.assign({},r,{COUNT:null,UNTIL:null})},lim=+r.COUNT;let n=0;
for(let i=0;i<=days&&n<=lim&&i<4000;i++)if(occursOn(bare,new Date(s.getFullYear(),s.getMonth(),s.getDate()+i)))n++;
if(n>lim)return null;
}
if((ev.exdates||[]).some(x=>dayKey(x)===dayKey(d0)))return null;
return occ;
}

/* その日の、時間の決まった予定を、開始の早い順に返す。{n:名前, s:開始（0時からの分）, e:終了, online:オンライン会議らしいか, loc:場所} */
function onDay(events,day){
const k=dayKey(day),moved=new Set();
for(const e of events)if(e.recId&&e.uid)moved.add(e.uid+'|'+dayKey(e.recId));   // くり返しのうち、その回だけ変更された分
const out=[];
for(const e of events){
if(e.allDay||e.status==='CANCELLED')continue;
let st=null;
if(e.recId){if(dayKey(e.start)===k)st=e.start}
else{st=occursOn(e,day);if(st&&e.rrule&&e.uid&&moved.has(e.uid+'|'+k))st=null}
if(!st)continue;
const dur=e.end?Math.round((e.end-e.start)/6e4):(e.durMin||30),s=st.getHours()*60+st.getMinutes();
const text=[e.summary,e.location,e.description,e.link].filter(Boolean).join(' ');
out.push({n:(e.summary||'（名前なし）').trim().slice(0,40),s,e:Math.min(1439,s+Math.max(5,dur)),online:ONLINE.test(text),loc:e.location&&!/^https?:/i.test(e.location.trim())?e.location.trim():''});
}
out.sort((a,b)=>a.s-b.s||a.e-b.e);
return out.filter((x,i)=>!out.slice(0,i).some(y=>y.n===x.n&&y.s===x.s&&y.e===x.e));
}

/* 書き出し */
const stamp=(day,min)=>{const m=Math.round(min);return`${day.getFullYear()}${pad(day.getMonth()+1)}${pad(day.getDate())}T${pad(Math.floor(m/60)%24)}${pad(m%60)}00`};
const esc=s=>String(s).replace(/\\/g,'\\\\').replace(/\r?\n/g,'\\n').replace(/([,;])/g,'\\$1');
// 1行は75バイトまでの決まり。日本語は1文字3バイトなので、24文字ごとに折り返す
const fold=line=>{const out=[];let s=line;while(s.length>24){out.push(s.slice(0,24));s=' '+s.slice(24)}out.push(s);return out.join('\r\n')};
/* o：{title, day（日付）, start・end（0時からの分）, desc, loc} */
function toICS(o){
const n=new Date(),dt=`${n.getUTCFullYear()}${pad(n.getUTCMonth()+1)}${pad(n.getUTCDate())}T${pad(n.getUTCHours())}${pad(n.getUTCMinutes())}${pad(n.getUTCSeconds())}Z`;
return['BEGIN:VCALENDAR','VERSION:2.0','PRODID:-//tsunagari-yoho//JA','CALSCALE:GREGORIAN','BEGIN:VEVENT',
`UID:${o.uid||(n.getTime()+'-'+Math.round(o.start)+'@tsunagari-yoho')}`,`DTSTAMP:${dt}`,`DTSTART:${stamp(o.day,o.start)}`,`DTEND:${stamp(o.day,Math.max(o.end,o.start+1))}`,
fold('SUMMARY:'+esc(o.title)),fold('DESCRIPTION:'+esc(o.desc||'')),...(o.loc?[fold('LOCATION:'+esc(o.loc))]:[]),'END:VEVENT','END:VCALENDAR'].join('\r\n')+'\r\n';
}
function gcalUrl(o){
return'https://calendar.google.com/calendar/render?action=TEMPLATE&text='+encodeURIComponent(o.title)+'&dates='+stamp(o.day,o.start)+'/'+stamp(o.day,Math.max(o.end,o.start+1))
+(o.tz?'&ctz='+encodeURIComponent(o.tz):'')+'&details='+encodeURIComponent(o.desc||'')+(o.loc?'&location='+encodeURIComponent(o.loc):'');
}

const api={parse,onDay,occursOn,parseDate,toICS,gcalUrl,ONLINE};
if(typeof module!=='undefined'&&module.exports)module.exports=api;else root.TsCal=api;
})(typeof window!=='undefined'?window:globalThis);
