// Exact compressed ordinary-section simulation. Integers must stay safe.
// Stops on a gap outside 0..3, rather than calling it a halt.
// node pair_renewal.cjs [nmax=800] [mmax=1500]
// node pair_renewal.cjs deep [count=50000] [seed=91827364]
'use strict';
function episode(R0,limit=5000) {
  let L=[],R=R0.slice(),g=1,maxDepth=R.length,ret=0,steps=0,primitive=0n;
  let firstUnsafe=null,firstSmall=null,firstSpacing=null;
  function pop(){if(!L.length)return 0;let p=L.at(-1),v=p[0];if(--p[1]===0)L.pop();return v}
  function push(v,n=1){if(!n||(!v&&!L.length))return;if(L.length&&L.at(-1)[0]===v)L.at(-1)[1]+=n;else L.push([v,n])}
  function at(i){for(let j=L.length-1;j>=0;j--){if(i<L[j][1])return L[j][0];i-=L[j][1]}return 0}
  function snap(){return {g,R:R.slice(),L:L.slice().reverse().map(x=>x.slice()),steps,primitive:String(primitive),ret}}
  for(let op=0;op<limit;op++){
    let a=at(0),b=at(1),c=at(2),p=R[0]??0;
    if(![a,b,c,p,steps,...R,...L.flat()].every(Number.isSafeInteger))return {error:'integer overflow',...snap()};
    if(op&&g===1&&!L.length){
      ret++;
      if(!firstSmall&&R.slice(1,-1).some(x=>x<9))firstSmall=snap();
      if(R.length===2)return {R,ret,maxDepth,steps,primitive:String(primitive),firstUnsafe,firstSmall,firstSpacing};
    }
    if(g===1&&a===1&&R.length===3&&p===6&&R[1]===24&&R[2]===6)return {pump:true,ret,maxDepth,firstUnsafe,firstSmall,firstSpacing};
    if((g===0||g===3)&&a===2&&b===0&&c===1&&!firstUnsafe)firstUnsafe=snap();
    if(g===1&&a===1&&!firstSpacing){
      const tail=[at(1),at(2),at(3),at(4)];
      if(tail.includes(2)||tail.join('')==='1110')firstSpacing=snap();
    }
    if(g===0||g===3){
      pop();
      if(a&&b===1&&L.length&&L.at(-1)[0]===1&&L.at(-1)[1]>=2){
        const q=Math.floor(L.at(-1)[1]/2),t=L.at(-1);t[1]-=2*q;if(!t[1])L.pop();push(a+q);
        steps+=2*q;primitive+=3n*BigInt(q)**2n+6n*BigInt(a+1)*BigInt(q);
        if(R.length)R[0]+=3*q;else R=[3*q];g=3;
      }else{
        pop();if(g===0){if(R.length)return {error:'g0',...snap()};R=[3]}else R[0]+=3;
        if(a)R.unshift(a);g=b+(a?1:2);steps++;primitive+=BigInt(8+a+b);
      }
    }else if(g===2){
      if(!p)return {error:'empty2',...snap()};pop();R.shift();push(a+p);g=R.length?3:0;steps++;primitive+=5n*BigInt(p);
    }else if(g===1){
      if(!p)return {error:'empty1',...snap()};pop();R.shift();
      if(p%2===0){push(a+1);push(1,p/2-1);push(0,2);g=R.length?1:0;steps++;primitive+=BigInt(3*p-1)}
      else if(!R.length){push(a+1);push(1,(p-1)/2);push(0);push(1);g=0;steps++;primitive+=BigInt(3*p+1)}
      else{const q=R.shift();push(a+1);push(1,(p-1)/2);push(q-1);g=R.length?3:0;steps++;primitive+=BigInt(3*p+3)+5n*BigInt(q-1)}
    }else return {error:'gap',...snap(),firstUnsafe,firstSmall,firstSpacing};
    maxDepth=Math.max(maxDepth,R.length);
  }return {error:'timeout',...snap(),firstUnsafe,firstSmall,firstSpacing}
}
function balanced(n,m){return n>0&&m>0&&m%3===0&&n+m>=100&&m<=3*n+9&&3*n<=13*m+9}
function census(seeds){
  let count=0,maxRet=0,maxDepth=0,totals={},examples={},byParity={};
  function event(k,R,result){totals[k]=(totals[k]??0)+1;examples[k]??={seed:R,result}}
  for(const R of seeds){
    const r=episode(R);count++;maxRet=Math.max(maxRet,r.ret??0);maxDepth=Math.max(maxDepth,r.maxDepth??0);
    if(r.error)event(r.error,R,r);else if(r.pump)event('pump',R,r);else {
      event('returned',R,r);
      if(!balanced(...r.R))event('outside',R,r);
      if(R.length===2){let k=R[0]%2+','+R[1]%4;byParity[k]??={count:0,maxRet:0};byParity[k].count++;byParity[k].maxRet=Math.max(byParity[k].maxRet,r.ret);}
    }
    if(r.firstUnsafe)event('201',R,r);if(r.firstSmall)event('smallInterior',R,r);if(r.firstSpacing)event('spacing',R,r);
  }
  return {count,totals,maxRet,maxDepth,byParity,examples};
}
function* pairs(nmax,mmax){for(let n=1;n<=nmax;n++)for(let m=3;m<=mmax;m+=3)if(balanced(n,m))yield [n,m]}
function* deep(count,seed){function rand(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n}for(let i=0;i<count;i++){let d=3+rand(98);yield [1+rand(40),...Array.from({length:d-2},()=>9+rand(30)),3*(1+rand(15))]}}
if(require.main===module){
  let a=process.argv.slice(2);
  console.log(JSON.stringify(census(a[0]==='deep'?deep(Number(a[1]??50000),Number(a[2]??91827364)):pairs(Number(a[0]??800),Number(a[1]??1500))),null,2))
}
module.exports={episode,balanced,census,pairs,deep};
