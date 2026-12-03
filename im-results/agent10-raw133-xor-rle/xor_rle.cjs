// Deterministic FAR certificate discovery for exact residuals in Raw133.
// The trusted proof is the existing Lean TwoSidedAutomata checker, not this learner.
const d = require("../agent30-raw133-0la-neighbor/discover.cjs");
const fs = require("node:fs");
function xorRle(lag,n,cap,mod) {
  if (!Number.isInteger(lag) || lag < 1 || lag > 30) throw Error("lag");
  const x = d.rle(n,cap,mod);
  return [[0,x[0]], ([g,s],b) => [
    (2*g+b) & ((1<<lag)-1),
    x[1](s,b ^ ((g>>(lag-1))&1))
  ], JSON.stringify];
}
const rows = [
  ["XorRaw13308A","1RB0LF1RC0RC0RD1RB1LE1RE0LA---0RE1LA",[2,3,2,2]],
  ["XorRaw13308B","1RB0LF1RC0RC0RD1RB1LE1RE0LA---1RB1LA",[2,3,2,2]],
  ["XorRaw13310","1RB0LF1RC0RE0RD0RB1LE0LF0LA---0LC1LA",[1,2,1,2]]
];
function emit(name,t,c) {
  const arr = xs => "#["+xs.join(", ")+"]";
  const trie = xs => !xs.length ? ".empty" : xs.length===1 && xs[0]===0 ? ".leaf" :
    "(.branch "+trie(xs.filter(x=>x%2===0).map(x=>Math.floor(x/2)))+" "+trie(xs.filter(x=>x%2===1).map(x=>Math.floor(x/2)))+")";
  const stacks = [0,1].map(d => "⟨"+arr(c.edges[d].map(es=>"["+es.map(([b,i])=>"("+!!b+", "+i+")").join(", ")+"]"))+", "+arr(c.pushes[d].map(([a,b])=>"("+a+", "+b+")"))+"⟩");
  const groups = Array.from({length:12},()=>[]);
  for (const [q,b,l,r] of c.seen) groups[2*q+b].push(r+c.edges[1].length*l);
  const cert = "⟨"+stacks.join(", ")+", "+arr(groups.map(xs=>trie([...new Set(xs)].sort((a,b)=>a-b))))+"⟩";
  const table = "forgetHaltRows (literal ["+d.parse(t).map(x=>x<0?"none":"some ⟨"+(x>=12)+","+(x%12>=6)+","+x%6+"⟩").join(", ")+"])";
  return ["import HardRootChecks","import TwoSidedAutomata","", "namespace BB6.Agent10"+name,
    "open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot",
    "set_option maxRecDepth 100000","set_option maxHeartbeats 0","",
    "def table : PartialMachine := "+table,
    "def cert : BB6.Agent4Automata.Cert := "+cert,
    "theorem safe (B : Nat) (m : Machine) (hm : compatible table m) : WeightedBound B m :=",
    "  weighted_never B m (BB6.Agent4Automata.never table cert (by decide +kernel) m hm)",
    "theorem cover (B : Nat) : Cover (WeightedBound B) table := by",
    "  apply Cover.leaf", "  intro m hm", "  exact safe B m hm",
    "#print axioms cover", "end BB6.Agent10"+name,""].join("\n");
}
module.exports={xorRle,rows,emit};
if (require.main===module) for (const [name,t,spec] of rows) {
  const c=d.learn(d.parse(t),xorRle(...spec),12000);
  if (!c) throw Error("certificate discovery failed: "+name);
  const src=emit(name,t,c);
  fs.writeFileSync(__dirname+"/"+name+".lean",src);
  console.log(name, t, spec, c.seen.length, c.edges.map(x=>x.length), src.length);
}
