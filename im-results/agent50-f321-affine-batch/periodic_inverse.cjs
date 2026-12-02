'use strict';
// See PeriodicInverse.md for mathematical completeness and exactness bounds.
function classify(){
  const MAX=601776;
  const phi=new Int32Array(MAX+1),spf=new Int32Array(MAX+1);
  for(let i=0;i<=MAX;i++)phi[i]=i;
  for(let i=2;i<=MAX;i++)if(!spf[i])for(let j=i;j<=MAX;j+=i){
    phi[j]-=phi[j]/i;if(!spf[j])spf[j]=i;
  }
  function pow2(k,d){let x=2,y=1;while(k){if(k%2)y=y*x%d;x=x*x%d;k=Math.floor(k/2)}return y;}
  function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
  const fib=[0,1];for(let i=2;i<32;i++)fib.push(fib[i-1]+fib[i-2]);
  let candidates=0,orbits=0,legal=[],eligible=[];
  for(let d=3;d<=MAX;d+=2){
    let t=phi[d];if(21*t<d)continue;
    let f=t;
    while(f>1){let p=spf[f];while(f%p===0)f/=p;while(t%p===0&&pow2(t/p,d)===1)t/=p;}
    const n=32-Math.clz32(d-1);
    if(21*t<d||t>fib[n+3]-1)continue;
    const ss=[];
    for(let j=Math.ceil(7*t/d);j*d<21*t;j++){
      if(j*d%7)continue;let S=j*d/7;
      if(S>t&&S<3*t&&(S-t)%4===0)ss.push(S);
    }
    if(!ss.length)continue;
    candidates++;
    const seen=new Uint8Array(d);
    for(let q=1;q<d;q++){
      if(seen[q]||gcd(q,d)!==1)continue;
      orbits++;
      let r=q,ones=0,run=0,first=-1,good=true,bits="";
      for(let i=0;i<t;i++){
        seen[r]=1;r*=2;const b=r>=d;if(b)r-=d;
        if(b){ones++;run++;}else{if(first<0)first=run;else if(run%2)good=false;run=0;}
        if(good)bits+=b?"1":"0";
      }
      if(r!==q)throw Error("order");
      if(!good||first<0||(first+run)%2||!ones)continue;
      const S=t+2*ones,row={d,t,q,S,bits};
      legal.push(row);if(ss.includes(S))eligible.push(row);
    }
  }
  return {MAX,candidates,orbits,legal,eligible};
}
const result=classify();
console.log(JSON.stringify(result,null,2));
if(result.eligible.length!==1||result.eligible[0].d!==7||result.eligible[0].bits!=='011')throw Error('unexpected surviving primitive orbit');
