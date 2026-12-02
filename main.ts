import{readdirSync as rd,readFileSync as rf,writeFileSync as wf,mkdirSync as mk}from'node:fs';
const E=c=>({e:c}),isE=v=>v&&v.e!==undefined;
const DIV=E('#DIV/0!'),VAL=E('#VALUE!'),REF=E('#REF!'),NA=E('#N/A'),NUM=E('#NUM!');
let cells,edges,cyc,memo,S,J;
const AR={SUM:19,AVERAGE:19,MIN:19,MAX:19,COUNT:19,CONCAT:19,IF:23,VLOOKUP:34,INDEX:23,MATCH:23,LEFT:12,RIGHT:12,LEN:11,DATE:33,YEAR:11,MONTH:11,DAY:11};
function N(v){if(typeof v!='string')return+v||0;let t=v.trim(),p=t.slice(-1)=='%';if(p)t=t.slice(0,-1);if(!/^[+-]?(\d+\.?\d*|\.\d+)([eE][+-]?\d+)?$/.test(t))throw VAL;return p?+t/100:+t}
function T(v){return v===null?'':typeof v=='string'?v:typeof v=='boolean'?v?'TRUE':'FALSE':''+(+v.toPrecision(15))}
function B(v){if(typeof v=='boolean')return v;if(v===null)return false;if(typeof v=='number')return v!==0;let t=v.toLowerCase();if(t!='true'&&t!='false')throw VAL;return t=='true'}
const rk=v=>typeof v=='number'?0:typeof v=='string'?1:2;
function cv(a,b){if(typeof a=='number')return a<b?-1:a>b?1:0;if(typeof a=='string')return(a=a.toLowerCase())<(b=b.toLowerCase())?-1:a>b?1:0;return a==b?0:a?1:-1}
function C(a,b,o){if(a===null)a=rk(b)?rk(b)==1?'':false:0;if(b===null)b=rk(a)?rk(a)==1?'':false:0;let d=rk(a)-rk(b),r=d?d<0?-1:1:cv(a,b);return o=='='?r==0:o=='<>'?r!=0:o=='<'?r<0:o=='>'?r>0:o=='<='?r<=0:r>=0}
function lk(v,cs,t){let b=-1;for(let i=0;i<cs.length;i++){let c=cs[i];if(c===null||isE(c)||rk(c)!=rk(v))continue;let d=cv(c,v);if(!t){if(!d)return i}else{if(d*t>0)break;b=i}}return b}
const ra=(x,y)=>String.fromCharCode(65+x)+y;
function geo(n){let a=n[1],b=n[0]=='g'?n[2]:n[1],x=a.charCodeAt(0)-65,y=b.charCodeAt(0)-65,p=+a.slice(1),q=+b.slice(1);return[x<y?x:y,p<q?p:q,x<y?y:x,p<q?q:p]}
function csOf(n){let g=geo(n),o=[];for(let y=g[1];y<=g[3];y++)for(let x=g[0];x<=g[2];x++)o.push(ra(x,y));return o}
function ws(){while(S[J]==' ')J++}
function wd(){let s=J;while(/[A-Za-z0-9$]/.test(S[J]||''))J++;return S.slice(s,J).replace(/\$/g,'').toUpperCase()}
function pr(){ws();let c=S[J];if(c=='('){J++;let e=cmp();ws();if(S[J]==')')J++;return e}if(c=='"'){J++;let t='';while(J<S.length){if(S[J]=='"'){if(S[J+1]=='"'){t+='"';J+=2}else{J++;break}}else t+=S[J++]}return['s',t]}if(c>='0'&&c<='9'||c=='.'){let m=/^[\d.]+/.exec(S.slice(J));J+=m[0].length;return['n',+m[0]]}if(/[A-Za-z$]/.test(c)){let u=wd();ws();if(S[J]=='('){J++;let a=[];ws();while(S[J]!=')'){a.push(cmp());ws();if(S[J]==',')J++;ws()}J++;return AR[u]?['f',u,a]:['e','#NAME?']}if(/^[A-Z][1-9]\d{0,2}$/.test(u)){if(S[J]==':'){J++;ws();return['g',u,wd()]}return['r',u]}if(u=='TRUE')return['b',true];if(u=='FALSE')return['b',false];return['e','#NAME?']}return['e','#NAME?']}
function sg(){ws();let c=S[J];if(c=='-'||c=='+'){J++;let e=sg();return c=='-'?['neg',e]:e}let e=pr();ws();while(S[J]=='%'){J++;e=['pct',e];ws()}return e}
function bi(f,cs){let e=f();for(;;){ws();if(cs.indexOf(S[J])<0)break;e=[S[J++],e,f()]}return e}
const pw=()=>bi(sg,'^'),ml=()=>bi(pw,'*/'),ad=()=>bi(ml,'+-'),ct=()=>bi(ad,'&');
function cmp(){let e=ct();for(;;){ws();let m=/^(<>|[<>]=?|=)/.exec(S.slice(J));if(!m)break;J+=m[0].length;e=['c',m[0],e,ct()]}return e}
function IA(a){return Math.trunc(N(ev(a)))}
function ev(n){let k=n[0];if(k=='n'||k=='s'||k=='b')return n[1];if(k=='e')throw E(n[1]);if(k=='r')return V(n[1]);if(k=='g')throw VAL;if(k=='neg')return-N(ev(n[1]));if(k=='pct')return N(ev(n[1]))/100;if(k=='&')return T(ev(n[1]))+T(ev(n[2]));if(k=='c')return C(ev(n[2]),ev(n[3]),n[1]);if(k=='f')return call(n[1],n[2]);return bin(n)}
function bin(n){let a=N(ev(n[1])),b=N(ev(n[2])),o=n[0],x;if(o=='/'){if(b==0)throw DIV;x=a/b}else if(o=='^'){if(a==0&&b==0)throw NUM;if(a==0&&b<0)throw DIV;x=Math.pow(a,b)}else x=o=='+'?a+b:o=='-'?a-b:a*b;if(!isFinite(x))throw NUM;return x}
function cl(A,fn){let o=[];for(let a of A){let r=a[0]=='r'||a[0]=='g',vs=r?csOf(a).map(V):[ev(a)];for(let v of vs){let x=fn(v,r);x!==undefined&&o.push(x)}}return o}
function call(f,A){let r=AR[f];if(A.length<(r/10|0)||A.length>r%10)throw VAL;
if(f=='IF')return B(ev(A[0]))?ev(A[1]):A[2]?ev(A[2]):false;
if('SUMAVERAGEMINMAX'.includes(f)){let v=cl(A,(v,r)=>r?typeof v=='number'?v:undefined:N(v));if(f=='MIN')return v.length?Math.min(...v):0;if(f=='MAX')return v.length?Math.max(...v):0;let s=0;for(let x of v){s+=x;if(!isFinite(s))throw NUM}return f=='SUM'?s:v.length?s/v.length:DIV}
if(f=='COUNT'){let n=0;for(let a of A){if(a[0]=='r'||a[0]=='g'){for(let q of csOf(a))if(typeof G(q)=='number')n++}else{try{let v=ev(a);if(typeof v=='number'||typeof v=='boolean'||typeof v=='string'&&(N(v),1))n++}catch(e){}}}return n}
if(f=='CONCAT')return cl(A,v=>T(v)).join('');
if(f=='VLOOKUP'){let v=ev(A[0]);if(v===null)throw NA;let t=A[1];if(t[0]!='r'&&t[0]!='g')throw VAL;let c=IA(A[2]),ap=true;if(A[3])ap=B(ev(A[3]));if(c<1)throw VAL;let g=geo(t),w=g[2]-g[0]+1;if(c>w)throw REF;let F=[];for(let y=g[1];y<=g[3];y++)F.push(G(ra(g[0],y)));let p=lk(v,F,ap?1:0);if(p<0)throw NA;return V(ra(g[0]+c-1,g[1]+p))}
if(f=='INDEX'){let t=A[0];if(t[0]!='r'&&t[0]!='g')throw VAL;let g=geo(t),R=g[3]-g[1]+1,W=g[2]-g[0]+1,r=IA(A[1]),c=A[2]?IA(A[2]):R==1&&W>1?0:1;if(A.length==2&&R==1&&W>1){c=r;r=1}if(r<1||c<1)throw VAL;if(r>R||c>W)throw REF;return V(ra(g[0]+c-1,g[1]+r-1))}
if(f=='MATCH'){let v=ev(A[0]);if(v===null)throw NA;let t=A[1];if(t[0]!='r'&&t[0]!='g')throw VAL;let y=1;if(A[2]){y=IA(A[2]);y=y>0?1:y<0?-1:0}let g=geo(t);if(g[3]-g[1]>0&&g[2]-g[0]>0)throw NA;let p=lk(v,csOf(t).map(G),y);if(p<0)throw NA;return p+1}
if(f=='LEFT'||f=='RIGHT'){let v=T(ev(A[0])),n=1;if(A[1])n=IA(A[1]);if(n<0)throw VAL;return f=='LEFT'?v.slice(0,n):n>=v.length?v:v.slice(v.length-n)}
if(f=='LEN')return T(ev(A[0])).length;
if(f=='DATE'){let y=IA(A[0]),m=IA(A[1]),d=IA(A[2]);if(y<1900||y>9999)throw NUM;let s=Math.round((Date.UTC(y,m-1,d)-D0)/864e5);if(!isFinite(s)||s<61||s>2958465)throw NUM;return s}
let v=Math.floor(N(ev(A[0])));if(v<61||v>2958465)throw NUM;let d=new Date(D0+v*864e5);return f=='YEAR'?d.getUTCFullYear():f=='MONTH'?d.getUTCMonth()+1:d.getUTCDate()}
function G(r){try{return V(r)}catch(e){return e}}
function refs(n,o){if(!Array.isArray(n))return;if(n[0]=='r'){if(cells.has(n[1]))o.push(n[1])}else if(n[0]=='g'){for(let q of csOf(n))if(cells.has(q))o.push(q)}else for(let x of n)if(Array.isArray(x))refs(x,o)}
function sr(st){let s=new Set([st]),q=[st];while(q.length){let u=q.pop();for(let w of edges.get(u)||[]){if(w==st)return true;if(!s.has(w)){s.add(w);q.push(w)}}}return false}
function V(r){let c=cells.get(r);if(!c)return null;if(!c.f)return c.v;if(cyc.has(r))throw E('#CIRC!');let v=memo.get(r);if(v!==undefined){if(isE(v))throw v;return v}try{v=ev(c.f)}catch(e){memo.set(r,e);throw e}memo.set(r,v);return v}
function fm(v){return v===null?'0':typeof v=='number'?String(v):typeof v=='string'?JSON.stringify(v):typeof v=='boolean'?v?'TRUE':'FALSE':v.e}
const D0=Date.UTC(1899,11,30),IN=process.env.MAKEFUN_INPUT_DIR||'/input',OU=process.env.MAKEFUN_OUTPUT_DIR||'/output';
for(let id of rd(IN).sort()){let t=rf(IN+'/'+id+'/workbook.txt','utf8');cells=new Map();let od=[];for(let ln of t.split('\n')){if(!ln)continue;let i=ln.indexOf('\t'),ref=ln.slice(0,i),ct=ln.slice(i+1),v;if(ct[0]=='='){S=ct.slice(1);J=0;v={f:cmp()};od.push(ref)}else v={v:ct[0]=="'"?ct.slice(1):ct=='TRUE'?true:ct=='FALSE'?false:/^-?\d+(\.\d+)?$/.test(ct)?+ct:ct};cells.set(ref,v)}edges=new Map();cyc=new Set();memo=new Map();for(let[ref,c]of cells)if(c.f){let o=[];refs(c.f,o);edges.set(ref,o)}for(let ref of edges.keys())if(sr(ref))cyc.add(ref);let o='';for(let ref of od)o+=ref+'\t'+fm(G(ref))+'\n';mk(OU+'/'+id,{recursive:true});wf(OU+'/'+id+'/values.txt',o)}
