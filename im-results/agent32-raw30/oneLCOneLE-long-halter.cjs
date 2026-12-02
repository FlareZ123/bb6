// Exact run-list accelerator for the Raw30 C1=1LC/D1=1LE F0-hole leaf.
// No native oracle or claimed kernel proof. BigInt transition counts.
"use strict";
const TABLE = "1RB0LC1RC0RF0RD1LC1LB1LE1LA1RE---0RE";
const moves = Array.from({length:12},(_,i)=>TABLE[3*i]==="-"?null:
  [+TABLE[3*i],TABLE[3*i+1]==="R"?1:-1,TABLE.charCodeAt(3*i+2)-65]);
const check=(x,msg)=>{if(!x)throw Error(msg)};
function epoch(ls) {
  check(ls.length>0&&ls.every(n=>Number.isSafeInteger(n)&&n>=2),"bad boundary");
  const P=[], R=ls.slice();
  let cost=0n;
  for (;;) {
    const n=R.shift();
    check(Number.isSafeInteger(n)&&n>=1,"bad active run");
    if(n===1) return {halt:true,cost:cost+2n,P,R};
    const t=Math.floor((n-2)/2);
    // Transfer (a,n,m) -> (a+1,n-2,m+1) costs 2n+3.
    cost+=BigInt(t)*(2n*BigInt(n)+3n-2n*BigInt(t-1));
    if(!R.length)R.push(0);
    R[0]+=t;
    if(n%2===0){
      // A0 -> A0 at the second of a double gap, four transitions.
      cost+=4n; P.push(t+1); R[0]++; continue;
    }
    // n=3: 15 transitions to C, clearing the marker, right run m+4.
    cost+=15n; R[0]+=4; let a=t;
    for(;;){
      // C return: prepend a+1 if a>0, otherwise merge the two zeros.
      if(a>0){R.unshift(a+1);cost+=BigInt(a+3);}
      else{const b=P.pop()??0;R[0]+=b+3;cost+=BigInt(b+8);}
      if(!P.length){check(R.every(n=>n>=2),"bad returned section");return {halt:false,ls:R,cost};}
      a=P.pop()-1; cost++; // A1 clears last bit of preceding run.
    }
  }
}
function weight(ls){return ls.reduce((s,n,i)=>s+(BigInt(n)<<BigInt(i)),0n)}
// Independent literal primitive simulator. It never uses the macro recurrences.
function direct(ls,limit=1e8){
  const sum=ls.reduce((a,b)=>a+b,0),base=32+sum+ls.length;
  const tape=new Uint8Array(4*base+32);
  let h=base,q=0,lo=base,hi=base,j=base+1;
  for(const n of ls){tape.fill(1,j,j+n);j+=n+1;hi=j-2;}
  for(let t=0;t<=limit;t++){
    const m=moves[2*q+tape[h]];
    if(!m)return {halt:true,cost:BigInt(t)};
    if(t&&q===0&&tape[h]===0&&tape[h+1]===1){
      let left=false;for(let i=lo;i<h;i++)if(tape[i]){left=true;break;}
      if(!left){
        const R=[];let k=h+1;
        while(k<=hi&&tape[k]){
          let n=0;while(tape[k]){n++;k++;}
          R.push(n);k++;
        }
        for(let i=k;i<=hi;i++)check(!tape[i],"unexpected right gap");
        return {halt:false,ls:R,cost:BigInt(t)};
      }
    }
    tape[h]=m[0];h+=m[1];q=m[2];
    check(h>=0&&h+1<tape.length,"direct tape bound");
    if(h<lo)lo=h;if(h>hi)hi=h;
  }
  throw Error("direct time bound");
}
function verify(){
  // Check literal blank entry; 12 moves, A0, five ones immediately right.
  const a=new Uint8Array(64);let h=32,q=0;
  for(let i=0;i<12;i++){const m=moves[2*q+a[h]];check(m,"entry hole");a[h]=m[0];h+=m[1];q=m[2];}
  check(q===0&&a[h]===0&&a.slice(h+1,h+6).every(x=>x===1)
     &&a.reduce((s,x)=>s+x,0)===5,"entry");
  let tests=0;
  function compare(ls){
    const e=epoch(ls),d=direct(ls);
    check(e.halt===d.halt&&e.cost===d.cost&&
      (e.halt||JSON.stringify(e.ls)===JSON.stringify(d.ls)),"mismatch "+JSON.stringify(ls));
    tests++;
  }
  function enumerate(ls,depth){if(ls.length)compare(ls);if(depth)for(let n=2;n<=8;n++)enumerate([...ls,n],depth-1);}
  enumerate([],3);
  let ls=[5];for(let i=0;i<200;i++){compare(ls);const e=epoch(ls);check(!e.halt,"early halt");ls=e.ls;}
  return tests;
}
function solve(){
  let ls=[5],time=12n;
  for(let i=0;i<=20000;i++){
    const e=epoch(ls),w=weight(ls);
    check(e.halt===((w&(w-1n))===0n),"weighted criterion");
    if(e.halt)return {epoch:i,section:ls,weight:w.toString(),entry:time.toString(),
      finalCost:e.cost.toString(),query:(time+e.cost).toString(),
      haltIncludingUndefinedTransition:(time+e.cost+1n).toString(),prefix:e.P};
    ls=e.ls;time+=e.cost;
  }
  throw Error("not decided");
}
if(typeof module!=="undefined")module.exports={epoch,weight,direct,verify,solve};
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify({tests:verify(),...solve()},null,2));
