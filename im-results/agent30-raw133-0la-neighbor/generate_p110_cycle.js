// Untrusted discovery/reproduction only. The Lean guarded checker validates each primitive replay.
// node generate_p110_cycle.js > F22P110CycleData.lean
function generateCycle(){
  const table="1RB0LF1RC0RB0RD0RF1LE0RD0LA---1LA1RE";
  const trans=table.match(/.../g).map(s=>s==="---"?null:[+s[0],s[1]==="R",s.charCodeAt(2)-65]);
  const seen=new Map(),rows=[];
  let w="11",n=1,cycleStart=-1,cycleN=-1,steps=0,maxBits=w.length,maxCost=0;
  while(!seen.has(w)){
    seen.set(w,[rows.length,n]);
    let q=1,l=[1,1],r=[0,...w].map(Number),t=0;
    while(!(q===0 && l.length===1 && l[0]===1)){
      if(!l.length) throw Error("left context read");
      const op=trans[2*q+l[0]];
      if(!op)throw Error("undefined entry");
      const [b,dr,nq]=op;q=nq;
      if(dr){l=[r[0]??0,b,...l.slice(1)];r=r.slice(1)}
      else {l=l.slice(1);r=[b,...r]}
      if(++t>1000000)throw Error("return budget");
    }
    const raw=r.join("");let next=raw.replace(/0+$/,""),pad=raw.length-next.length,m=0;
    while(next.startsWith("100")){next=next.slice(3);m++}
    const x=next?BigInt("0b"+[...next].reverse().join("")):0n;
    rows.push({src:w,next,cost:t,inc:m,pad,lean:`(${t}, ${m}, ${pad}, word ${next.length} ${x})`});
    n+=m;w=next;steps+=t;maxBits=Math.max(maxBits,w.length);maxCost=Math.max(maxCost,t);
    if(rows.length>10000)throw Error("cycle budget");
  }
  [cycleStart,cycleN]=seen.get(w);
  if(cycleStart!==289||rows.length!==578||cycleN!==221||n!==449||w!=="001000001001001000001001001000001010001001101001"||steps!==43750||maxBits!==69||maxCost!==519)throw Error("unexpected certificate");
  const head=`import F22P110CycleCore

namespace BB6.Agent10F22P110Cycle
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump BB6.CorrelatedMacro BB6.TernaryCounter BB6.BinaryGrowth
open BB6.Agent10F22P110Macro
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Least significant tape cell first. Length is explicit, so the
certificate is checked without any trust in the discovery evaluator. -/
def word : Nat → Nat → W
  | 0,_ => []
  | n+1,x => (x % 2 == 1) :: word n (x / 2)

def startWord : W := word 2 3
def cycleWord : W := word 48 165223173474564

`;
  const make=(name,rs)=>`def ${name} : List Row := [\n  ${rs.map(r=>r.lean).join(",\n  ")}\n]\n`;
  const tail=`
theorem prefixChecked : checkChain startWord prefixRows = true := by decide +kernel
theorem cycleChecked : checkChain cycleWord cycleRows = true := by decide +kernel
theorem prefixGrowth : growth prefixRows = 220 := by decide +kernel
theorem cycleGrowth : growth cycleRows = 228 := by decide +kernel
theorem prefixFinal : finalWord startWord prefixRows = cycleWord := by decide +kernel
theorem cycleFinal : finalWord cycleWord cycleRows = cycleWord := by decide +kernel
theorem entryExact : run0 parent 26 ⟨0,[],[]⟩ = some (cfg 1 startWord) := by decide +kernel

#print axioms prefixChecked
#print axioms cycleChecked
#print axioms entryExact
end BB6.Agent10F22P110Cycle
`;
  return {data:head+make("prefixRows",rows.slice(0,cycleStart))+make("cycleRows",rows.slice(cycleStart))+tail, stats:{cycleStart,cycleN,n,steps,maxBits,maxCost,rows:rows.length,prefixCost:rows.slice(0,cycleStart).reduce((a,r)=>a+r.cost,0),cycleCost:rows.slice(cycleStart).reduce((a,r)=>a+r.cost,0)}};
}
const result=generateCycle(); process.stdout.write(result.data); process.stderr.write(JSON.stringify(result.stats)+'\n');
