'use strict';
// Exact one-group extension classification, independent of the source clock.
function run(w) {
  let x=0n,b=0n,o=[];
  for(const u of w){
    const z=x+u,e=z%2n,y=(z-2n+5n*e)/2n;
    b+=z-y; x=y;
    if(e===0n){o.push(b);b=0n;}
  }
  return {x,b,o};
}
function direct(w){
  for(let d=0;;d++){
    if(!w.length)return {kind:'empty',d};
    if(w[0]===6n)return {kind:'hit',d};
    w=run(w).o;
  }
}
function profile(w){
  let A=0n,D=1n,d=0;
  while(w.length){
    if(w[0]===6n)return null;
    const {x,b,o}=run(w);
    A+=D*(x+2n*b);D*=2n;d++;w=o;
  }
  return {A,D,d};
}
function classify(p,u){
  if(u<6n)throw Error('append mass must be at least six');
  const B=u-2n+p.A;
  let t=B,v=0;
  while(t%2n===0n){t/=2n;v++;}
  if(v<p.d)return {kind:'empty',d:p.d};
  if(t===1n){
    if(v<p.d+2)throw Error('impossible small singleton for good safe prefix');
    return {kind:'hit',d:v-2};
  }
  return {kind:'empty',d:v+1};
}
// Independent prefix profile update: retained rows are local (state,pending)
// after consuming the shorter prefix at each layer. Empty higher rows are 0,0.
function incremental(rows,u) {
  let x, b, j=0;
  const out=rows.map(r=>r.slice());
  for(;;j++){
    [x,b]=out[j]||[0n,0n];
    const z=x+u,e=z%2n,y=(z-2n+5n*e)/2n,m=z-y;
    if(e===1n){out[j]=[y,b+m];return out;}
    out[j]=[y,0n];u=b+m;
    if(j+1>=rows.length&&u===6n)return null;
  }
}
function rowsOf(w) {
  const rows=[];
  while(w.length){
    if(w[0]===6n)return null;
    const {x,b,o}=run(w);
    rows.push([x,b]);w=o;
  }
  return rows;
}
function test(){
  let count=0,safe=0,hits=0,coalesce=0,survive=0;
  const same=(a,b)=>a.kind===b.kind&&a.d===b.d;
  function check(w){
    const p=profile(w);if(!p)return;safe++;
    for(let n=6n;n<=110n;n++){
      const a=classify(p,n),b=direct([...w,n]);
      if(!same(a,b))throw Error('extension mismatch');
      count++;if(a.kind==='hit')hits++;
      if((n-2n+p.A)%p.D===0n)survive++;else coalesce++;
    }
  }
  for(let a=5n;a<=20n;a++){
    check([a]);for(let b=6n;b<=20n;b++){
      check([a,b]);for(let c=6n;c<=12n;c++)check([a,b,c]);
    }
  }
  let seed=1234567;
  const rand=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed};
  for(let j=0;j<800;j++){
    const w=Array.from({length:1+rand()%12},(_,i)=>BigInt((i?6:5)+rand()%100));
    check(w);
  }
  const roots=[];
  let rows=rowsOf([25n,18n,75n]);
  for(let k=0;k<256;k++){
    const w=[25n,18n,75n,...Array(k).fill(64n)],p=profile(w);
    if(!p)throw Error('unexpected root hit');
    const a=classify(p,64n),b=direct([...w,64n]);
    if(!same(a,b))throw Error('root mismatch');
    let next=incremental(rows,64n),truth=rowsOf([...w,64n]);
    if(!next||!truth||next.length!==truth.length||next.some((r,i)=>r[0]!==truth[i][0]||r[1]!==truth[i][1]))throw Error('incremental mismatch');
    rows=next;
    if(k<12||k===255)roots.push({k,d:p.d,A:String(p.A),B:String(p.A+62n),kind:a.kind,end:a.d});
  }
  let adversarial=0;
  for(const w of [[25n,18n,75n],[5n,6n],[7n,9n,23n],[8n,64n,64n],[]]){
    const p=profile(w);if(!p)continue;
    for(const m of [32,128,512,1024]){
      const u=(1n<<BigInt(m))+2n-p.A;
      if(u<6n)throw Error('bad test input');
      const a=classify(p,u),b=direct([...w,u]);
      if(!same(a,b)||a.kind!=='hit'||a.d!==m-2)throw Error('constructed hit mismatch');
      const c=classify(p,u+1n),d=direct([...w,u+1n]);
      if(!same(c,d)||c.kind!=='empty')throw Error('neighbor mismatch');
      adversarial+=2;
    }
  }
  return {safe,count,hits,coalesce,survive,rootChecks:256,adversarial,roots};
}
if(require.main===module)console.log(JSON.stringify(test(),null,2));
module.exports={run,direct,profile,classify,incremental,rowsOf,test};
