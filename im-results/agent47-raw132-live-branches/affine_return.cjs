// Exact affine symbolic section explorer; see AFFINE_RETURN.md.
function affineCoverage(maxDepth=12,maxOps=600,focus=null) {
 if(!Number.isInteger(maxDepth)||maxDepth<0||maxDepth>30)throw Error("depth must be 0..30");
 const C=c=>[0n,0n,BigInt(c)],add=(a,b)=>a.map((v,i)=>v+b[i]),neg=a=>a.map(v=>-v),sub=(a,b)=>add(a,neg(b)),mul=(a,k)=>a.map(v=>v*BigInt(k));
 const eq=(a,b)=>a.every((v,i)=>v===b[i]),fmt=a=>a.map(String);
 function engine(cell,trace=false){
  const [n0,ns,m0,ms]=cell.map(BigInt),N=[ns,0n,n0],M=[0n,ms,m0];
  const cs=[[1n,0n,0n],[0n,1n,0n],sub(add(N,M),C(100)),add(sub(mul(N,3),M),C(9)),add(sub(mul(M,13),mul(N,3)),C(9))];
  function ge(a){if(a.every(v=>v>=0n))return true;
   for(let i=0;i<cs.length;i++)for(let j=i+1;j<cs.length;j++){const u=cs[i],v=cs[j];let d=u[0]*v[1]-u[1]*v[0];if(!d)continue;let l=a[0]*v[1]-a[1]*v[0],k=u[0]*a[1]-u[1]*a[0];if(d<0n){d=-d;l=-l;k=-k}if(l>=0n&&k>=0n&&a[2]*d-l*u[2]-k*v[2]>=0n)return true;}return false;}
  const zero=a=>eq(a,C(0))||(ge(a)&&ge(neg(a))),positive=a=>ge(sub(a,C(1)));
  function fail(kind,data){throw {kind,data}}
  function sign(a){if(zero(a))return 0;if(positive(a))return 1;fail("boundary",fmt(a))}
  function parity(a){if(a[0]%2n)fail("split",0);if(a[1]%2n)fail("split",1);return Number((a[2]%2n+2n)%2n)}
  function half(a){const p=parity(a);return[a[0]/2n,a[1]/2n,(a[2]-BigInt(p))/2n]}
  let L=[],R=[N,M],g=1,maxR=2,renewals=0,events=[],rules=[],op=0;
  const fmtL=()=>L.map(p=>[fmt(p.v),fmt(p.k)]),fmtR=()=>R.map(fmt);
  function emit(kind,args){if(trace)rules.push({kind,...args})}
  function snap(rule){if(trace)events.push({op,rule,g,L:L.map(x=>[fmt(x.v),fmt(x.k)]),R:R.map(fmt)})}
  function push(v,k=C(1)){if(!sign(k))return;if(!sign(v)&&!L.length)return;if(L.length&&eq(L[0].v,v))L[0]={v,k:add(L[0].k,k)};else L.unshift({v,k});}
  function pop(){if(!L.length)return C(0);const p=L[0],k=sub(p.k,C(1));if(sign(k))L[0]={v:p.v,k};else L.shift();return p.v;}
  function boost(q){let a=mul(q,3);if(R.length)R[0]=add(R[0],a);else if(sign(a))R=[a]}
  function checkPair(){const[a,b]=R;const fs=[sub(a,C(1)),sub(b,C(1)),sub(add(a,b),C(100)),add(sub(mul(a,3),b),C(9)),add(sub(mul(b,13),mul(a,3)),C(9))];if(b.some(v=>v%3n!==0n)||fs.some(x=>!ge(x)))fail("cone",{R:R.map(fmt),violations:fs.map(x=>[fmt(x),ge(x)])});}
  try{for(op=0;op<maxOps;op++){maxR=Math.max(maxR,R.length);
   if(op&&g===1&&!L.length){renewals++;if(R.length===2){checkPair();snap("return");return {kind:"return",op,renewals,maxR,R:R.map(fmt),events,rules}}}
   if(g===1&&R.length===3&&L.length&&eq(L[0].v,C(1))&&R.every((x,i)=>eq(x,C([6,24,6][i])))){snap("pump");return{kind:"pump",op,renewals,maxR,events}}
   if(g===0||g===3||g===4){
    if(g===0&&R.length)fail("halt","nonblank gap0");let a=pop(),ap=sign(a);
    if(g!==4&&ap&&L.length&&eq(L[0].v,C(1))&&positive(sub(L[0].k,C(1)))){let p=L[0],q=half(p.k),k=sub(p.k,mul(q,2));if(sign(k))L[0]={v:p.v,k};else L.shift();emit("pairs",{a:fmt(a),q:fmt(q),L:fmtL(),R:fmtR()});push(add(a,q));boost(q);g=3;snap("pairs");continue;}
    let b=pop();if(b[0]||b[1])fail("variable gap",fmt(b));emit(ap?"resetPos":"resetZero",{a:fmt(a),b:Number(b[2]),L:fmtL(),R:fmtR(),four:g===4});if(g===4)R.unshift(C(3));else boost(C(1));if(ap)R.unshift(a);g=Number(b[2])+(ap?1:2);if(g>4)fail("gap",g);snap("reset");
   }else if(g===2){if(!R.length)fail("empty2",null);let a=pop(),p=R.shift();if(!sign(p))fail("zero run",fmt(p));emit("transfer",{a:fmt(a),n:fmt(p),L:fmtL(),R:fmtR()});push(add(a,p));g=R.length?3:0;snap("transfer")}
   else if(g===1){if(!R.length)fail("empty1",null);let a=pop(),p=R.shift();if(!sign(p))fail("zero run",fmt(p));let k=half(p),odd=parity(p),tail=fmtL();push(add(a,C(1)));if(!odd){emit("even",{k:fmt(sub(k,C(1))),a:fmt(a),L:tail,R:fmtR()});push(C(1),sub(k,C(1)));push(C(0),C(2));g=R.length?1:0;snap("even")}else if(!R.length){emit("oddEnd",{k:fmt(k),a:fmt(a),L:tail});push(C(1),k);push(C(0));push(C(1));g=0;snap("oddEnd")}else{let b=R.shift();if(!sign(b))fail("zero run",fmt(b));emit("oddInner",{k:fmt(k),m:fmt(sub(b,C(1))),a:fmt(a),L:tail,R:fmtR()});push(C(1),k);push(sub(b,C(1)));g=R.length?3:0;snap("oddInner")}}
   else fail("gap",g);
  }return{kind:"limit",op,renewals,maxR,events};}catch(e){if(!e.kind)throw e;return{...e,op,renewals,maxR,events};}
 }
 if(focus)return engine(focus,true);
 const stack=[{cell:[23,1,21,3],depth:0}],counts={},weights={},examples={},leaves=[],max={op:0,depth:0,renewals:0,R:0};
 let nodes=0;
 while(stack.length){const{cell,depth}=stack.pop(),r=engine(cell);nodes++;if(r.kind==="split"&&depth<maxDepth){const i=r.data===0?0:2,lo=cell.slice(),hi=cell.slice();hi[i]+=hi[i+1];lo[i+1]*=2;hi[i+1]*=2;stack.push({cell:hi,depth:depth+1},{cell:lo,depth:depth+1});continue;}counts[r.kind]=(counts[r.kind]??0)+1;weights[r.kind]=(weights[r.kind]??0)+2**(maxDepth-depth);examples[r.kind]??={cell,depth,...r,events:undefined};max.op=Math.max(max.op,r.op);max.depth=Math.max(max.depth,depth);max.renewals=Math.max(max.renewals,r.renewals);max.R=Math.max(max.R,r.maxR);leaves.push({cell,depth,kind:r.kind,R:r.R,op:r.op,renewals:r.renewals,data:r.data});}
 return{maxDepth,nodes,counts,weights,denominator:2**maxDepth,examples,max,leaves};
}
module.exports={affineCoverage};
if(require.main===module){const a=process.argv.slice(2);if(a[0]==="--cell"){console.log(JSON.stringify(affineCoverage(0,600,a.slice(1).map(Number)),null,2));}else{const {leaves,...s}=affineCoverage(Number(a[0]||12));console.log(JSON.stringify(a.includes("--leaves")?{...s,leaves}:s,null,2));}}
