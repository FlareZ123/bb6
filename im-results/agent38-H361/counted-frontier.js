// Counted H361 right-frontier evaluator. See RecursiveFrontier.md.
const T=["1RB","0LE","1LC","0RA","1LD","0RC","1LE","1LF","1LA","0LC","0LA","---"];
let stats=makeStats();
function st(c){let [q,a,l,r]=c;let t=T[2*q+Number(a)];if(!t||t==="---")return null;let b=t[0],p=t.charCodeAt(2)-65;return t[1]==="R"?[p,r[0]||"0",b+l,r.slice(1),1]:[p,l[0]||"0",l.slice(1),b+r,-1]}

function w(L){return "0".repeat(L.z)+L.v.map(a=>"1"+"01".repeat(a)).join("")}

function enc(s){s=s.replace(/0+$/,"");if(!s)return {z:0,v:[]};let z=s.match(/^0*/)[0].length;s=s.slice(z);if(/00/.test(s))throw Error("internal00");let v=[],a=0;for(let i=1;i<s.length;){if(s[i]==="1"){v.push(a);a=0;i++}else{if(s[i+1]!=="1")throw Error("bad W");a++;i+=2}}v.push(a);return {z,v}}

function rawExit(q,a,L,cap=1000000){let c=[q,String(a),w(L),"x"],p=0,k=0;while(p<1){let s=st(c);if(!s)throw Error("raw halt or frame read");c=s.slice(0,4);p+=s[4];k++;if(k>cap)throw Error("raw cap");}return {q:c[0],L:enc(c[2]),n:BigInt(k)}}

function sum(v){let s=v.reduce((s,n)=>s+n,0);if(!Number.isSafeInteger(s)||s<0)throw Error("unsafe exponent sum");return s}

function good(v){return v.slice(1,-1).every(n=>n>=2)}

function makeStats(cap=200000){return {calls:0,maxDepth:0,maxLength:0,maxSum:0,cap,types:{},baseCalls:0,outerCycles:0,packetCycles:0,pairCycles:0}}

function exitR(q,a,L,depth=0){if(++stats.calls>stats.cap||depth>1000)throw Error("macro cap");stats.maxDepth=Math.max(stats.maxDepth,depth);let {z,v}=L,first=v[0],last=v.at(-1),m=v.length-1;
stats.maxLength=Math.max(stats.maxLength,v.length);let typ=[q,a,z].join(":");stats.types[typ]=(stats.types[typ]||0)+1;
const ret=(q,L,n)=>({q,L,n:BigInt(n)});
const raw=()=>{stats.baseCalls++;return rawExit(q,a,L)};
if(!v.length)return raw();
if(q===0&&a===0){if(z===0)return ret(1,{z:0,v:[0,...v]},1);if(z===1)return ret(1,{z:0,v:[first+1,...v.slice(1)]},1)}
if((q===1||q===2)&&a===1)return ret(q===1?0:2,{z:z+1,v},1);
if(q===1&&a===0&&z===0){if(first>0)return ret(2,{z:3,v:[first-1,...v.slice(1)]},3);return ret(2,m===0?{z:0,v:[]}:{z:2,v:v.slice(1)},3)}
if(q===0&&a===1&&z===2)return ret(1,{z:0,v:[1,...v]},5);
if(q===0&&a===1&&z===3)return ret(1,{z:0,v:[first+2,...v.slice(1)]},5);
if(q===2&&a===0&&z===5)return ret(0,{z:1,v:[2,...v]},15);
if(q===2&&a===0&&z===6)return ret(0,{z:1,v:[first+3,...v.slice(1)]},15);
let mode=q===0&&a===1&&z===1?"A":q===2&&a===0&&z===3?"C":q===2&&a===0&&z===4?"D":"";
if(mode==="C"&&first<2&&m===0)return raw();
if(!mode||(mode==="C"&&first<2)||!good(v))throw Error("unhandled macro domain "+JSON.stringify({q,a,z,v:v.slice(0,10),last,m}));
const S=sum(v);stats.maxSum=Math.max(stats.maxSum,S);
let base=mode==="A"?9:mode==="C"?33:19;
if(m===0||last>=1){let n=BigInt(base)+4n*BigInt(S)+18n*BigInt(m),u;
 if(m===0)u=mode==="A"?[first+2]:mode==="C"?[4,first-2]:[first+3];
 else if(last>=2)u=mode==="A"?[first+4,...v.slice(1,-1),last-2]:mode==="C"?[4,...v.slice(0,-1),last-2]:[first+5,...v.slice(1,-1),last-2];
 else {n+=0n; // replacing terminal's usual 22 cost by terminal-one surcharge 22 leaves same formula
 u=mode==="A"?[first+4,...v.slice(1,-1)]:mode==="C"?[4,...v.slice(0,-1)]:[first+5,...v.slice(1,-1)];}
 return {q:mode==="A"?1:0,L:{z:mode==="A"?0:1,v:u},n}
}
// Exact left scan: P-mode prefix, all interior Q blocks, terminal-zero one step.
let n=2n*BigInt(S)+BigInt(m)+BigInt(mode==="A"?3:mode==="C"?9:10);
let s=consume({q:2,L:{z:0,v:[]},n:0n},0,"00",depth+1);
for(let i=v.length-2;i>=1;){
 let p=packetPrefix(s,v,i);if(p.i<i){s=p.s;i=p.i}
 else{s=packet(s,v[i],depth+1);i--}}

let p=mode==="A"?[first+1,"0"]:mode==="C"?[first-2,"001100101"]:[first+3,""];
s=consume(s,p[0],p[1],depth+1);return {q:s.q,L:s.L,n:n+s.n}}

function evenPackets(s,x,r){let v=s.L.v,S=sum(v),m=v.length-1,t=v.at(-1),X=BigInt(x),R=BigInt(r);
if(!(s.q===2&&s.L.z===3&&m>=1&&v[0]>=2&&good(v)&&x>=4&&x%2===0&&t>=2*x*r))throw Error("packet precondition");
let base=4n*X*BigInt(S)+18n*X*BigInt(m)+4n*X*X+28n*X+5n;
let n=R*base+(8n*X*X+18n*X)*R*(R-1n)/2n;stats.packetCycles+=r;
if(v.length+r>2000000)throw Error("vector cap");return {q:2,L:{z:3,v:[...Array(r).fill(4*x),...v.slice(0,-1),t-2*x*r]},n:s.n+n}}

// Exact Q packet laws with sufficient terminal capacity; see PacketArithmetic.md.
function fullPacket(s,x){
 const {q,L}=s,{z,v}=L,m=v.length-1,a=v[0],t=v.at(-1),U=v.slice(1,-1),X=BigInt(x),S=BigInt(sum(v)),M=BigInt(m),odd=x%2===1;
 if(!Number.isSafeInteger(x)||x<2||!v.length||!good(v))return null;
 const C=q===2&&z===3,B=q===1&&z===0,D=q===2&&z===4;
 if(!C&&!B&&!D||a<(B?3:2))return null;
 let cost,out,qq,zz;
 if(C){
   let d=2*x+(odd?2:0);if(t<d)return null;
   let tail=m?[a,...U,t-d]:[t-d];
   out=odd?[9,4*x-5,...tail]:[4*x,...tail];
   qq=odd?1:2;zz=odd?0:3;
   let f=X+(odd?1n:0n);
   cost=4n*f*S+18n*f*M+4n*X*X+(odd?36n:28n)*X+(odd?57n:5n);
 }else if(B){
   let d=2*x-(odd?2:0);if(m&&t<d)return null;
   let a1=a+4*x-(odd?4:9);
   let tail=m?[a1,...U,t-d]:[a1-d];
   if(tail[0]<0)return null;
   out=odd?tail:[9,...tail];qq=odd?2:1;zz=odd?3:0;
   let f=X-(odd?1n:0n);
   cost=4n*f*S+18n*f*M+4n*X*X+(odd?2n:10n)*X+(odd?3n:29n);
 }else{
   let d=2*x+(odd?2:0);if(m&&t<d)return null;
   let a1=a+4*x+(odd?-4:1);
   let tail=m?[a1,...U,t-d]:[a1-d];
   out=odd?[9,...tail]:tail;qq=odd?1:2;zz=odd?0:3;
   let f=X+(odd?1n:0n);
   cost=4n*f*S+18n*f*M+4n*X*X+(odd?22n:14n)*X+(odd?43n:5n);
 }
 sum(out);if(!good(out))return null;
 return {q:qq,L:{z:zz,v:out},n:s.n+cost};
}

// Consume maximal sufficient-capacity Q prefix, reading input exponents backwards.
// No growing-vector copy until the entire prefix is finished.
function packetPrefix(s,input,i){
 let {q,L}=s,{z,v}=L,m=v.length-1,first=v[0],t=v.at(-1),b=q===1?1:0;
 if(m<1||!good(v)||!((q===1&&z===0&&first>=3)||(q===2&&z===3&&first>=2)))return {s,i};
 const b0=b,J=4n*BigInt(sum(v))+18n*BigInt(m-b)+28n;
 let K=0n,weighted=0n,Bsum=0n,count=0,added=[];
 while(i>=1){
   let x=input[i];if(!Number.isSafeInteger(x)||x<2)throw Error("bad packet exponent");
   let bn=x%2?1-b:b,d=2*x+2*(bn-b);
   if(!Number.isSafeInteger(d)||t<d)break;
   let F=BigInt(d)/2n;K+=F;weighted+=BigInt(count)*F;Bsum+=BigInt(b);
   if(!b){if(bn){added.push(first,4*x-5);first=9}else{added.push(first);first=4*x}}
   else {if(bn){added.push(first+4*x-9);first=9}else first+=4*x-4}
   if(!Number.isSafeInteger(first)||!added.slice(-2).every(Number.isSafeInteger))throw Error("unsafe exponent");
   b=bn;t-=d;i--;count++;
   if(v.length+added.length>2000000)throw Error("vector cap");
 }
 if(!count)return {s,i};
 let out=[first,...added.reverse(),...v.slice(1,-1),t];sum(out);
 let n=K*J+4n*K*K+18n*weighted+5n*BigInt(count)+24n*Bsum+20n*BigInt(b-b0);
 stats.packetCycles+=count;
 return {s:{q:b?1:2,L:{z:b?0:3,v:out},n:s.n+n},i};
}

function packet(s,x,depth){if(s.q===0&&s.L.z===1&&s.L.v.length){let v=s.L.v;return {q:0,L:{z:1,v:[2,x-2+v[0],...v.slice(1)]},n:s.n+BigInt(2*x+17)}}
if(s.q===2&&s.L.z===3&&s.L.v.length>=2&&s.L.v[0]>=2&&good(s.L.v)&&x>=4&&x%2===0&&s.L.v.at(-1)>=2*x)return evenPackets(s,x,1);
return fullPacket(s,x)||consume(s,x-2,"00110",depth)}

function consume(s,k,suffix,depth){let q=s.q,L=s.L,n=s.n;
function bit(a){let x=exitR(q,a,L,depth);q=x.q;L=x.L;n+=x.n}
while(k>0){if(q===0&&L.z<=1){let v=L.v;if(!v.length)L={z:1,v:[k-1]};else if(L.z===0)L={z:1,v:[k-1,...v]};else L={z:1,v:[v[0]+k,...v.slice(1)]};n+=2n*BigInt(k);k=0;break}
let v=L.v;if(q===2&&L.z===4&&v.length>=2&&good(v)&&k>=2&&v.at(-1)>=4){let j=Math.min(Math.floor(k/2),Math.floor(v.at(-1)/4)),J=BigInt(j),base=44n+8n*BigInt(sum(v))+36n*BigInt(v.length-1);n+=J*base+16n*J*(J-1n);L={z:4,v:[v[0]+8*j,...v.slice(1,-1),v.at(-1)-4*j]};k-=2*j;stats.pairCycles+=j;continue}bit(0);bit(1);k--}
for(let b of suffix)bit(+b);return {q,L,n}}

function runRoot(root,cap=200000,maxOuter=1000){stats=makeStats(cap);let q=root,L={z:0,v:[]},n=0n,frontier=0n,log=[],error=null;try{for(let i=0;i<maxOuter;i++){let v=L.v,t=v.at(-1);if(q===2&&L.z===3&&v.length>=2&&v[0]>=2&&t>=2&&good(v)){let k=Math.floor(t/2),K=BigInt(k),base=37n+4n*BigInt(sum(v))+18n*BigInt(v.length-1);if(v.length+k>2000000)throw Error("vector cap");n+=K*base+13n*K*(K-1n);L={z:3,v:[...Array(k).fill(4),...v.slice(0,-1),t-2*k]};frontier+=3n*K;stats.outerCycles+=k}
else{let x=exitR(q,0,L);q=x.q;L=x.L;n+=x.n;frontier++}
if(i<15||i%20===0)log.push({i,q,z:L.z,len:L.v.length,first:L.v.slice(0,5),last:L.v.slice(-5),n:String(n),frontier:String(frontier)})}}
catch(e){error=String(e)}return {root,frontier:String(frontier),steps:String(n),q,z:L.z,len:L.v.length,first:L.v.slice(0,8),last:L.v.slice(-8),error,stats,log:log.slice(-4)}}

function check(){stats=makeStats(2000000);let tested=0;
function eq(x,y){if(x.q!==y.q||x.n!==y.n||JSON.stringify(x.L)!==JSON.stringify(y.L))throw Error("mismatch "+JSON.stringify({x:{...x,n:String(x.n)},y:{...y,n:String(y.n)}}))}
for(let [q,a,z] of [[0,1,1],[2,0,3],[2,0,4],[2,0,5],[2,0,6],[1,0,0]])for(let v of [[2],[3],[5],[2,2],[5,4,0],[4,2,1],[4,4,4],[5,4,4,0],[7,4,6,12]]){let L={z,v};eq(exitR(q,a,L),rawExit(q,a,L));tested++}
for(let x of [4,6,8,10])for(let r of [1,2,3]){let L={z:3,v:[4,5,2*x*r+4]},s={q:2,L,n:0n},y=s;for(let j=0;j<r;j++){for(let b of "01".repeat(x-2)+"00110"){let z=rawExit(y.q,+b,y.L);y={q:z.q,L:z.L,n:y.n+z.n}}}eq(evenPackets(s,x,r),y);tested++}
for(let k of [1,2,5]){let L={z:4,v:[5,4,4*k+2]},s={q:2,L,n:0n},y=s;for(let b of "01".repeat(2*k)){let z=rawExit(y.q,+b,y.L);y={q:z.q,L:z.L,n:y.n+z.n}}eq(consume(s,2*k,"",0),y);tested++}
for(let [q,z] of [[1,0],[2,3],[2,4]])for(let x=2;x<=14;x++)for(let v of [[40],[3,40],[5,4,40],[7,2,3,4,40],[3,2*x],[4,2*x+2]]){let s={q,L:{z,v},n:0n},got=fullPacket(s,x);if(!got)continue;let e=s;for(let b of "01".repeat(x-2)+"00110"){let t=rawExit(e.q,+b,e.L);e={q:t.q,L:t.L,n:e.n+t.n}}eq(got,e);tested++}
for(let [q,z] of [[1,0],[2,3]])for(let a of [3,7])for(let seq of [[2,3,4,5],[5,7,3],[2,2,2,2],[8,3,10],[3,4,5,6,7]])for(let t of [4,20,100]){
 let s={q,L:{z,v:[a,3,t]},n:0n},input=[0,...seq.slice().reverse()],got=packetPrefix(s,input,seq.length),e=s;
 for(let j=seq.length;j>got.i;j--){let x=input[j];for(let b of "01".repeat(x-2)+"00110"){let z=rawExit(e.q,+b,e.L);e={q:z.q,L:z.L,n:e.n+z.n}}}
 eq(got.s,e);tested++;
}
return tested}

if (require.main===module) { console.log('checks',check()); for(const root of [0,1,3]) console.log(JSON.stringify(runRoot(root, Number(process.argv[2]||100000),Number(process.argv[3]||500)))); }
module.exports={exitR,packet,consume,evenPackets,fullPacket,packetPrefix,runRoot,check};
