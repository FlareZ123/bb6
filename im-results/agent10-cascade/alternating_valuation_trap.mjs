// Exact outward-rounded component trapping for two split phases of #746.
// Node.js >= 18; all arithmetic is integer (Number at p=24, BigInt at p=96).
function main(N=4096) {
  if (!Number.isSafeInteger(N)||N<1||N>100000) throw Error("invalid valuation cap");
  const p=24, ONE=2**p, HALF=ONE/2, OB=BigInt(ONE);
  const S=[]; let r=1n;
  for(let a=1;a<=N;a++){
    r*=3n; const d=r.toString(2).length-1-a, den=1n<<BigInt(a+1+d);
    if(3n*r<2n*den) S.push({a,d,cs:[den,2n*den].map(P=>[Number(r*OB/P),Number((r*OB+P-1n)/P)])});
  }
  // Exact integer operations: each product is < 2^49, and division is by 2^24.
  function step(U,cs){
    let V=[],det=true;
    for(const [l,h] of U){
      let n=0;
      for(const [c,C] of cs){
        let lo=Math.max(HALF,Math.floor(c*(l+ONE)/ONE)-1),hi=Math.min(ONE,Math.ceil(C*(h+ONE)/ONE)+1);
        if(lo<=hi){V.push([lo,hi]);n++;}
      }
      if(n!==1)det=false;
    }
    V.sort((x,y)=>x[0]-y[0]);let W=[];
    for(const v of V){const w=W[W.length-1];if(w&&v[0]<=w[1]){if(v[1]>w[1])w[1]=v[1];}else W.push(v);}
    return [W,det];
  }
  function test(a,b,lim=100){
    let U=[[HALF,ONE]];
    for(let i=0;i<lim;i++){
      const [V,d1]=step(U,a.cs),[W,d2]=step(V,b.cs);
      if(d1&&d2&&U.length&&V.length)return {ok:true,iter:i,components:U.length+V.length};
      U=W;
      if(U.length===0)return {ok:true,iter:i,components:0};
    }
    return {ok:false};
  }
  const q=96n,M=1n<<q,H=M/2n;
  function fineOpts(a){
    const R=3n**BigInt(a),d=R.toString(2).length-1-a,den=1n<<BigInt(a+1+d);
    return [den,2n*den].map(P=>[R*M/P,(R*M+P-1n)/P]);
  }
  function fineStep(U,cs){
    let V=[],det=true;
    for(const [l,h] of U){
      let n=0;
      for(const [c,C] of cs){
        let lo=(c*(l+M)>>q)-1n,hi=((C*(h+M)+M-1n)>>q)+1n;
        lo=lo<H?H:lo;hi=hi>M?M:hi;
        if(lo<=hi){V.push([lo,hi]);n++;}
      }
      if(n!==1)det=false;
    }
    V.sort((x,y)=>x[0]<y[0]?-1:x[0]>y[0]?1:0);
    let W=[];
    for(const v of V){const w=W[W.length-1];if(w&&v[0]<=w[1]){if(v[1]>w[1])w[1]=v[1];}else W.push(v);}
    return [W,det];
  }
  function fineTest(a,b,lim=150){
    let U=[[H,M]],A=fineOpts(a),B=fineOpts(b);
    for(let i=0;i<lim;i++){
      const [V,d1]=fineStep(U,A),[W,d2]=fineStep(V,B);
      if(d1&&d2&&U.length&&V.length)return {ok:true,iter:i,components:U.length+V.length};
      U=W;
      if(!U.length)return {ok:true,iter:i,components:0};
    }
    return {ok:false};
  }
  let coarse={maxIter:0,maxComponents:0,hist:{}}, fine={maxIter:0,maxComponents:0,hist:{}},retry=[],fail=[];
  function rec(o,t){o.maxIter=Math.max(o.maxIter,t.iter);o.maxComponents=Math.max(o.maxComponents,t.components);o.hist[t.iter]=(o.hist[t.iter]||0)+1;}
  for(let i=0;i<S.length;i++)for(let j=i+1;j<S.length;j++){
    const a=S[i],b=S[j],t=test(a,b);
    if(t.ok)rec(coarse,t);else retry.push([a.a,b.a]);
  }
  for(const [a,b] of retry){const t=fineTest(a,b);if(t.ok)rec(fine,t);else fail.push([a,b]);}
  return {N,splitCount:S.length,pairCount:S.length*(S.length-1)/2,refined:retry.length,coarse,fine,fail};
}
const result=main(process.argv[2]===undefined?4096:Number(process.argv[2]));
console.log(JSON.stringify(result,null,2));
if(result.fail.length)process.exitCode=1;
