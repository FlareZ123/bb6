'use strict';
const list=(xs,f=x=>String(x))=>'['+xs.map(f).join(',')+']', L=x=>list(x), R=x=>list(x,y=>'('+y.join(',')+')'), S=x=>'('+x[0]+','+L(x[1])+','+R(x[2])+')';
const encode=t=>t.match(/.{3}/g).map(x=>x==='---'?24:4*(x.charCodeAt(2)-65)+2*Number(x[0])+Number(x[1]==='R'));
function cmp(a,b){if(typeof a==='number')return a-b;for(let i=0;i<Math.min(a.length,b.length);i++){let c=cmp(a[i],b[i]);if(c)return c}return a.length-b.length}
function tree(xs,key,val){xs=[...xs].sort((a,b)=>cmp(a[0],b[0]));function t(lo,hi){if(lo>=hi)return '.empty';let m=(lo+hi)>>1;return `(.node ${key(xs[m][0])} ${val(xs[m][1])}\n${t(lo,m)}\n${t(m+1,hi)})`}return t(0,xs.length)}
function grouped(edges){let m=new Map();for(let [a,b] of edges){let k=JSON.stringify(a);if(!m.has(k))m.set(k,[a,[]]);m.get(k)[1].push(b)}return [...m.values()]}
function emitSplit(row,cap=10){let {id,t,cert}=row;let {depth:d,dlmax:dl,drmax:dr}=cert;
  if(d===undefined){({d,dl,dr}=row);cert={...cert,states:cert.states.map(x=>[0,...x]),plans:cert.plans.map(([s,p])=>[[0,...s],{...p,phase:0,dl,dr}])}}
  let xs=[...cert.states].map(s=>[s,0]).sort((a,b)=>cmp(a[0],b[0]));let defs=[],checks=[],serial=0;
  function make(lo,hi){let name='part'+serial++;if(hi-lo<=cap){defs.push(`def ${name} : Dict BB6.Agent2RunStackGeneric.Stacks Unit := ${tree(xs.slice(lo,hi),S,()=> '()')}`);checks.push(`theorem ${name}_checked : ${name}.all (fun s _ => checkState cert s) = true := by decide`);return name}
    let m=(lo+hi)>>1,l=make(lo,m),r=make(m+1,hi),key=S(xs[m][0]);defs.push(`def ${name} : Dict BB6.Agent2RunStackGeneric.Stacks Unit := .node ${key} () ${l} ${r}`);
    checks.push(`theorem ${name}_key : checkState cert ${key} = true := by decide\ntheorem ${name}_checked : ${name}.all (fun s _ => checkState cert s) = true :=\n  Dict.all_node (fun s _ => checkState cert s) ${key} () ${l} ${r} ${name}_key ${l}_checked ${r}_checked`);return name}
  let root=make(0,xs.length);
  return `import Raw132LCFastBridge
import Raw132RunStackFastChunks
import FARCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent2Raw132LCFastBank.L${id}
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
open BB6.Agent2RunStackFast BB6.Agent2RunStackEncoding
/-- ${t}; generated from a finite unbounded-stack closure. -/
def table : PartialMachine := FAR.fromCodes ${L(encode(t))}
${defs.join('\n')}

def cert : Certificate := {
  depth := ${d}
  ctxL := ${dl}
  ctxR := ${dr}
  states := ${root}
  leftEdges := ${tree(grouped(cert.edges[0]),L,x=>list(x,L))}
  rightEdges := ${tree(grouped(cert.edges[1]),R,x=>list(x,R))}
  plans := ${tree(cert.plans,S,p=>'⟨'+p.phase+','+p.dl+','+p.dr+','+L(p.lp)+','+R(p.rp)+','+p.n+'⟩')}
}
${checks.join('\n')}

theorem graph_checked : check cert = true :=
  check_from_parts cert (by decide) ${root}_checked
theorem local_checked : checkLocalAll chunkEncoding table cert = true := by decide
theorem cover (B : Nat) : Cover (WeightedBound B) (FAR.fromCodes ${L(encode(t))}) := by
  apply Cover.leaf
  intro m hm
  exact weighted_of_never B m (never_of_cert chunkEncoding table cert graph_checked local_checked m hm)
#print axioms cover
end BB6.Agent2Raw132LCFastBank.L${id}
`;
}
module.exports={emitSplit};
if(require.main===module){const fs=require('fs');const files=process.argv.slice(2);for(let file of files){let data=JSON.parse(fs.readFileSync(file,'utf8'));for(let row of Array.isArray(data)?data:[data])fs.writeFileSync('Raw132LCFastL'+row.id+'.lean',emitSplit(row))}}
