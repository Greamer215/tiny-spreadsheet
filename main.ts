import{readdirSync as R,readFileSync as B,mkdirSync as M,writeFileSync as W}from'node:fs';
const I=process.env.MAKEFUN_INPUT_DIR??'/input',O=process.env.MAKEFUN_OUTPUT_DIR??'/output';
const V={e:'#VALUE!'},D={e:'#DIV/0!'},T={e:'#REF!'},N={e:'#NAME?'},A={e:'#N/A'},U={e:'#NUM!'},K={e:'#CIRC!'};
const TK=/\s*(?:(\d+(?:\.\d+)?)|("(?:[^"]|"")*")|(\$?[A-Z]\$?[1-9]\d{0,2}(?::\$?[A-Z]\$?[1-9]\d{0,2})?)(?![A-Za-z0-9_.(])|([A-Za-z_][A-Za-z0-9_.]*)|(<>|<=|>=|[-+*/^&=<>%(),]))/y;
const at=s=>[s.charCodeAt(0)-64,+s.slice(1)];
const E=v=>v&&typeof v==='object'&&'e'in v;
const z=x=>Number.isFinite(x)?x:U;
let S,Y;
const tn=v=>v===+v?v:v===null?0:E(v)?v:typeof v==='boolean'?v?1:0:/^\s*[+-]?(\d+\.?\d*|\.\d+)([eE][+-]?\d+)?\s*%?\s*$/.test(v)?(v=v.trim(),v.endsWith('%')?+v.slice(0,-1)/100:+v):V;
const tx=v=>v===v+''?v:v===null?'':E(v)?v:v===+v?+v.toPrecision(15)+'':v?'TRUE':'FALSE';
const tb=v=>typeof v==='boolean'?v:E(v)?v:v===null?false:v===+v?!!v:(v=v.toUpperCase())==='TRUE'?true:v==='FALSE'?false:V;
const rk=v=>v===+v?0:v===v+''?1:2;
const z0=v=>v===+v?0:v===v+''?'':false;
const od=(a,b)=>{if(a===null)a=z0(b);if(b===null)b=z0(a);const x=rk(a),y=rk(b);if(x!==y)return x<y?-1:1;if(x===1){a=a.toLowerCase();b=b.toLowerCase();}return a<b?-1:a>b?1:0;};
const gt=(c,r)=>{const x=S.get(r*32+c);if(!x)return null;if(!x.f)return x.v;if(Y.has(x))return K;if(x.v===undefined)x.v=ev(x.a)??0;return x.v;};
const al=q=>{const o=[];for(let r=q[1];r<=q[3];r++)for(let c=q[0];c<=q[2];c++)o.push(gt(c,r));return o;};
const rc=n=>n[0]==='g'?n[1]:null;
const nm=a=>{const o=[];for(const n of a){const q=rc(n);if(q){for(const v of al(q)){if(E(v))return v;if(v===+v)o.push(v);}}else{const v=tn(ev(n));if(E(v))return v;o.push(v);}}return o;};
const lk=(v,l,t)=>{let f=-1;for(let k=0;k<l.length;k++){const x=l[k];if(x===null||E(x)||rk(x)!==rk(v))continue;const o=od(x,v);if(!t&&!o)return k;if(t&&(t<0?o<0:o>0))break;if(t)f=k;}return f;};
const wh=v=>E(v)?v:Math.trunc(v);
const Z=n=>wh(tn(ev(n)));
const ct=(a,l,h)=>a.length>=l&&a.length<=h;
const su=x=>x.reduce((a,b)=>a+b,0);
const ex=(a,h)=>{const x=nm(a);if(E(x))return x;let m=x.length?x[0]:0;for(const v of x)if(h?v>m:v<m)m=v;return m;};
function sd(a,l){if(!ct(a,1,2))return V;const t=tx(ev(a[0]));if(E(t))return t;const n=a.length===2?Z(a[1]):1;if(E(n))return n;if(n<0)return V;return l?t.slice(0,n):n===0?'':t.slice(-n);}
function pt(a,k){if(!ct(a,1,1))return V;let n=tn(ev(a[0]));if(E(n))return n;n=Math.floor(n);if(n<61||n>2958465)return U;const d=new Date((n-25569)*864e5);return[d.getUTCFullYear(),d.getUTCMonth()+1,d.getUTCDate()][k];}
const F={
SUM:a=>{const x=nm(a);return E(x)?x:z(su(x));},
AVERAGE:a=>{const x=nm(a);return E(x)?x:!x.length?D:z(su(x)/x.length);},
MIN:a=>ex(a,0),MAX:a=>ex(a,1),
COUNT:a=>{let n=0;for(const x of a){const q=rc(x);if(q){for(const v of al(q))if(v===+v)n++;continue;}const v=ev(x);n+=v===+v||typeof v==='boolean'||v===v+''&&!E(tn(v))?1:0;}return n;},
IF:a=>{if(!ct(a,2,3))return V;const c=tb(ev(a[0]));if(E(c))return c;return c?ev(a[1]):a.length===3?ev(a[2]):false;},
VLOOKUP:a=>{if(!ct(a,3,4))return V;const v=ev(a[0]);if(E(v))return v;if(v===null)return A;const q=rc(a[1]);if(!q)return V;const c=Z(a[2]);if(E(c))return c;const p=a.length===4?tb(ev(a[3])):true;if(E(p))return p;if(c<1)return V;if(c>q[2]-q[0]+1)return T;const k=lk(v,al([q[0],q[1],q[0],q[3]]),p?1:0);return k<0?A:gt(q[0]+c-1,q[1]+k);},
INDEX:a=>{if(!ct(a,2,3))return V;const q=rc(a[0]);if(!q)return V;let r=Z(a[1]);if(E(r))return r;let c=1;if(a.length===3){c=Z(a[2]);if(E(c))return c;}else if(q[1]===q[3]&&q[2]>q[0]){c=r;r=1;}if(r<1||c<1)return V;if(r>q[3]-q[1]+1||c>q[2]-q[0]+1)return T;return gt(q[0]+c-1,q[1]+r-1);},
MATCH:a=>{if(!ct(a,2,3))return V;const v=ev(a[0]);if(E(v))return v;if(v===null)return A;const q=rc(a[1]);if(!q)return V;let t=1;if(a.length===3){t=Z(a[2]);if(E(t))return t;t=Math.sign(t);}if(q[1]!==q[3]&&q[0]!==q[2])return A;const k=lk(v,al(q),t);return k<0?A:k+1;},
CONCAT:a=>{let s='';for(const x of a){const q=rc(x);for(const v of q?al(q):[ev(x)]){const t=tx(v);if(E(t))return t;s+=t;}}return s;},
LEFT:a=>sd(a,1),RIGHT:a=>sd(a,0),
LEN:a=>{if(!ct(a,1,1))return V;const t=tx(ev(a[0]));return E(t)?t:t.length;},
DATE:a=>{if(!ct(a,3,3))return V;const p=a.map(Z);for(const v of p)if(E(v))return v;const[y,mo,d]=p;if(y<1900||y>9999)return U;const t=y*12+mo-1,yy=Math.floor(t/12),dt=new Date(0);dt.setUTCFullYear(yy,t-yy*12,1);const s=dt.getTime()/864e5+d+25568;if(!Number.isFinite(s))return U;return s<61||s>2958465?U:s;},
YEAR:a=>pt(a,0),MONTH:a=>pt(a,1),DAY:a=>pt(a,2),
};
function bn(op,a,b){
if(op==='&'){const s=tx(a);if(E(s))return s;const t=tx(b);return E(t)?t:s+t;}
if('<>='.includes(op[0])){if(E(a))return a;if(E(b))return b;const o=od(a,b);return op==='='?o===0:op==='<>'?o!==0:op==='<'?o<0:op==='>'?o>0:op==='<='?o<=0:o>=0;}
const x=tn(a);if(E(x))return x;const y=tn(b);if(E(y))return y;
if(op==='/')return y===0?D:z(x/y);
if(op==='^'){if(x===0&&y===0)return U;if(x===0&&y<0)return D;const p=Math.pow(x,y);return Number.isNaN(p)?U:z(p);}
return z(op==='+'?x+y:op==='-'?x-y:x*y);
}
function ev(n){
const k=n[0];
if(k==='l')return n[1];
if(k==='g')return n[2]?gt(n[1][0],n[1][1]):V;
if(k==='m')return N;
if(k==='n'){const v=ev(n[2]),x=tn(v);if(n[1]==='+')return v;if(E(x))return x;return n[1]==='%'?x/100:x===0?0:-x;}
if(k==='f')return(F[n[1]]||(_=>N))(n[2]);
return bn(n[1],ev(n[2]),ev(n[3]));
}
function ps(src){
const ts=[];let q;for(TK.lastIndex=0;q=TK.exec(src);)ts.push(q);
let i=0;
const op=v=>ts[i]?.[5]===v;
const bn=(n,o)=>()=>{let a=n();while(o.includes(ts[i]?.[5]))a=['b',ts[i++][5],a,n()];return a;};
const pr=()=>{
const t=ts[i++];
if(t[1])return['l',+t[1]];
if(t[2])return['l',t[2].slice(1,-1).replaceAll('""','"')];
if(t[3]){const s=t[3].replaceAll('$',''),[p,r]=s.split(':');const a=at(p),b=r?at(r):a;return['g',[Math.min(a[0],b[0]),Math.min(a[1],b[1]),Math.max(a[0],b[0]),Math.max(a[1],b[1])],!r];}
if(t[4]){const w=t[4].toUpperCase();if(op('(')){i++;const a=[];if(!op(')')){a.push(cm());while(op(',')){i++;a.push(cm());}}i++;return['f',w,a];}return w==='TRUE'?['l',true]:w==='FALSE'?['l',false]:['m',w];}
const e=cm();return i++,e;
};
const un=()=>(op('-')||op('+'))?['n',ts[i++][5],un()]:pr();
const pc=()=>{let a=un();for(;op('%');i++)a=['n','%',a];return a;};
const cm=bn(bn(bn(bn(bn(pc,'^'),'*/'),'+-'),'&'),'=<> < > <= >=');
return cm();
}
function wb(text){
S=new Map();Y=new Set();
const ord=[],fs=[];
for(const line of text.split('\n')){
if(!line)continue;
const p=line.split('\t'),[c,r]=at(p[0]),s=p[1],x={c,r};
if(s[0]==='='){x.a=ps(s.slice(1));x.f=1;ord.push(p[0]);fs.push(x);}else x.v=s[0]==="'"?s.slice(1):s==='TRUE'?true:s==='FALSE'?false:/^-?\d+(\.\d+)?$/.test(s)?+s:s;
S.set(r*32+c,x);
}
const rcs=[];
const wk=n=>{if(n[0]==='g')rcs.push(n[1]);else if(n[0]==='b'){wk(n[2]);wk(n[3]);}else if(n[0]==='n')wk(n[2]);else if(n[0]==='f')n[2].forEach(wk);};
const cyc=f=>{const s=new Set([f]),q=[f];while(q.length){const v=q.pop();rcs.length=0;wk(v.a);for(const r of rcs)for(const g of fs)if(g.c>=r[0]&&g.c<=r[2]&&g.r>=r[1]&&g.r<=r[3]){if(g===f)return 1;if(!s.has(g))s.add(g),q.push(g);}}return 0;};
for(const f of fs)if(cyc(f))Y.add(f);
const fm=v=>E(v)?v.e:v===v+''?JSON.stringify(v):v===+v?v:v?'TRUE':'FALSE';
return ord.map(ref=>{const[c,r]=at(ref);return ref+'\t'+fm(gt(c,r))+'\n';}).join('');
}
for(const id of R(I)){M(O+'/'+id,{recursive:true});W(O+'/'+id+'/values.txt',wb(B(I+'/'+id+'/workbook.txt','utf8')));}
