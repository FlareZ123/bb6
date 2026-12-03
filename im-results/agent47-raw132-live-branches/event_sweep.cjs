// Deterministic accelerated exact section simulation for H081 literal 2.
// Run: node event_sweep.cjs 1000000
// Uses paired reset lemma: a 1^(2q) W / gap3 / nR ->
// (a+q) W / gap3 / (n+3q)R, primitive cost 6aq+3q²+6q.
// Blank right is the same identity with n=0 and implicit zeros.
// This finite experiment does NOT establish an all-time invariant.
"use strict";
function run(N, batch=true) {
  let L=[[1,1]],R=[],g=0,mac=0n,steps=1n,returns=0;
  let births=[],copies=[],threats=[],hist=[],smallHeadCounts={};
  let maxDepth=0,peakR=0,peakLen=0;
  function pop(){if(!L.length)return 0;let p=L.at(-1),v=p[0];if(--p[1]===0)L.pop();return v}
  function push(v,n=1){if(!n||(!v&&!L.length))return;if(L.length&&L.at(-1)[0]===v)L.at(-1)[1]+=n;else L.push([v,n])}
  function at(i){for(let j=L.length-1;j>=0;j--){if(i<L[j][1])return L[j][0];i-=L[j][1]}return 0}
  function snap(){return {mac:String(mac),steps:String(steps),g,r:R.slice(),l:L.slice().reverse().map(x=>x.slice())}}
  function add(t){steps+=BigInt(t);mac++}
  for(let op=0;op<N;op++){
    let a=at(0),b=at(1),n=R[0]??0;
    if(!Number.isSafeInteger(a)||!Number.isSafeInteger(n))throw Error("integer overflow");
    if(g===1){
      if(!L.length)returns++;
      if(a===1){const ds=[at(1),at(2),at(3),at(4)];if(ds.includes(2)||ds.join("")==="1110"){threats.push(snap());break}}
      if((a===1&&n>=4&&n<=10&&n%2===0)||(a===0&&n===8&&!L.length))births.push({state:snap(),predecessor:hist.at(-1)});
      if(a===0&&(n===4||n===3&&R.length===1)&&at(1)===0&&at(2)===1&&at(3)===2)copies.push(snap());
      if(n<=10){const key=[a,n,R.length].join("/");smallHeadCounts[key]=(smallHeadCounts[key]??0)+1}
    }
    hist.push(snap());if(hist.length>2)hist.shift();
    if(g===0||g===3){
      pop();
      if(batch&&a&&b===1&&L.length&&L.at(-1)[0]===1&&L.at(-1)[1]>=2){
        const q=Math.floor(L.at(-1)[1]/2),p=L.at(-1);p[1]-=2*q;if(!p[1])L.pop();push(a+q);
        steps+=6n*BigInt(a)*BigInt(q)+3n*BigInt(q)**2n+6n*BigInt(q);
        mac+=2n*BigInt(q);if(R.length)R[0]+=3*q;else R=[3*q];g=3;
      }else{
        if(pop()!==b)throw Error("left mismatch");
        if(g===0){if(R.length)throw Error("nonblank right");R=[3]}else R[0]+=3;
        if(a)R.unshift(a);g=b+(a?1:2);add(8+a+b)
      }
    }else if(g===2){
      if(!n)throw Error("empty transfer");pop();R.shift();push(a+n);g=R.length?3:0;add(5*n)
    }else if(g===1){
      if(!n)throw Error("empty sweep");pop();R.shift();
      if(n%2===0){push(a+1);push(1,n/2-1);push(0,2);g=R.length?1:0;add(3*n-1)}
      else if(!R.length){push(a+1);push(1,(n-1)/2);push(0);push(1);g=0;add(3*n+1)}
      else{const m=R.shift();if(m===0)throw Error("zero next run");push(a+1);push(1,(n-1)/2);push(m-1);g=R.length?3:0;add(3*n+3+5*(m-1))}
    }else throw Error("gap "+g+" at macro "+mac);
    maxDepth=Math.max(maxDepth,R.length);peakR=Math.max(peakR,...R);peakLen=Math.max(peakLen,L.length);
  }
  return {N,batch,mac:String(mac),steps:String(steps),returns,births,copies,threats,maxDepth,peakR,peakLen,smallHeadCounts,final:snap()};
}
if(require.main===module)console.log(JSON.stringify(run(Number(process.argv[2]??1000000),process.argv[3]!=="unbatched"),null,2));
module.exports={run};
