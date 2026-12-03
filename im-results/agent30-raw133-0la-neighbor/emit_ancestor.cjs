function emitSources(e,batch,prefix,namespace,d,opts={}){
  if(batch.length!==e.open.length||batch.some((x,i)=>x.t!==e.open[i]||!x.cert))throw Error("FAR roster mismatch");
  const bool=b=>b?"true":"false",arr=xs=>"#["+xs.join(", ")+"]";
  function trie(xs){if(!xs.length)return ".empty";if(xs.length===1&&xs[0]===0)return ".leaf";return "(.branch "+trie(xs.filter(x=>x%2===0).map(x=>Math.floor(x/2)))+" "+trie(xs.filter(x=>x%2===1).map(x=>Math.floor(x/2)))+")"}
  function cert(c){let stacks=[0,1].map(d=>"⟨"+arr(c.edges[d].map(es=>"["+es.map(([b,i])=>`(${bool(b)}, ${i})`).join(", ")+"]"))+", "+arr(c.pushes[d].map(([a,b])=>`(${a}, ${b})`))+"⟩");let rows=Array.from({length:12},()=>[]);for(let [q,b,l,r] of c.seen)rows[2*q+b].push(r+c.edges[1].length*l);return "⟨"+stacks.join(", ")+", "+arr(rows.map(xs=>trie([...new Set(xs)].sort((a,b)=>a-b))))+"⟩"}
  function table(t){let p=d.parse(t);return "forgetHaltRows (literal ["+p.map(x=>x<0?"none":`some ⟨${bool(x>=12)},${bool(x%12>=6)},${x%6}⟩`).join(", ")+"])"} 
  const out={},bankMap=[],farNames=[],id=i=>String(i).padStart(4,"0"),head=`\nnamespace ${namespace}\nopen BB6Coverage BB6.Agent13BlankDelay\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n`,tail=`end ${namespace}\n`;
  let bank=[],bankStates=0;
  function flush(){if(!bank.length)return;let name=prefix+"Far"+String(farNames.length).padStart(3,"0");farNames.push(name);let s=`import HardRootChecks\nimport TwoSidedAutomata\n`+head+"open BB6.Agent47WeightedHalt BB6.Agent19HardRoot\n\n";for(const x of bank){let i=id(x.i);bankMap[x.i]=name;s+=`def table${i} : PartialMachine := ${table(x.t)}\ndef cert${i} : BB6.Agent4Automata.Cert := ${cert(x.cert)}\ntheorem safe${i} (m : Machine) (hm : compatible table${i} m) : WeightedBound 1000 m :=\n  weighted_never 1000 m (BB6.Agent4Automata.never table${i} cert${i} (by decide +kernel) m hm)\n#print axioms safe${i}\n\n`}out[name+".lean"]=s+tail;bank=[];bankStates=0}
  if(opts.emitBank){
    const shared=opts.emitBank(batch,prefix,namespace,d);
    Object.assign(out,shared.out);Object.assign(bankMap,shared.bankMap);
  }else{for(const x of batch){if(bank.length>=16||bankStates+x.states>1800)flush();bank.push(x);bankStates+=x.states}flush();}
  const [tag,n,slot,kids]=e.tree;if(tag!=="split"||kids.length!==24)throw Error("invalid root");
  const st=s=>`(${Math.floor(s/2)},${bool(s%2)})`,move=i=>`⟨${bool(i>=12)},${bool(i%12>=6)},${i%6}⟩`;
  out[prefix+"Base.lean"]=`import HardRootChecks\nimport Raw133Base\nimport Raw131Adapter\n`+head+`open BB6.Agent47WeightedHalt BB6.Agent19HardRoot\nopen BB6.Agent46CanonicalCut BB6.Agent31ThreeHole BB6.Agent50TNFPilot\n\ndef parent : PartialMachine := ${table(e.root)}\ndef targetTable : PartialMachine := ${table(e.target)}\ndef child (mv : Move) : PartialMachine := refine parent ${st(slot)} (some mv)\ntheorem parent_root : parent initialSlot = some (some ⟨true,true,1⟩) := by decide +kernel\ntheorem parent_nohalt : weightedTNFNoAssignedHalt parent := ordinaryParentCheck_sound _ (by decide +kernel)\ntheorem parent_support : TNFSupport parent 6 := support6 parent\ntheorem parent_query : BB6.Agent10ZipAudit.zipQueryOK 1000 parent ${n} ${st(slot)} = true := by decide +kernel\n`+tail;
  let ix=new Map(batch.map(x=>[x.t,x.i]));
  function render(t){let [tag,...a]=t;switch(tag){case "target":return ".unresolved";case "open":{let i=id(ix.get(a[0]));return `.bounded table${i} 1000 safe${i}`}case "state":return `.state ${a[0]}`;case "cycle":return `.closed (.cycle ${a[0]} ${a[1]} ${bool(a[2])} (${a[3]}))`;case "last":return `.closed (.last ${a[0]} ${st(a[1])})`;case "split":return `.split ${a[0]} ${st(a[1])} (byCutMove [\n${a[2].map(render).join(",\n")}\n])`;default:throw Error(tag)}}
  function refs(t,set=new Set()){if(t[0]==="open")set.add(bankMap[ix.get(t[1])]);if(t[0]==="split")for(let x of t[3])refs(x,set);return set}
  // A cut is checked compositionally: expensive simulations occur only at
  // small terminal subtrees, while interior nodes consume proof constants.
  const nodeCount=t=>1+(t[0]==="split"?t[3].reduce((n,k)=>n+nodeCount(k),0):0);
  function splitCut(t,name,decl,checked,p){
    const imports=new Set([prefix+"Base"]);
    let body="";
    function leaf(t,decl,checked,p){
      for(const ref of refs(t))imports.add(ref);
      body+=`def ${decl} : Cut := ${render(t)}\ntheorem ${checked} : check 1000 ${p} 6 ${decl} = true := by decide +kernel\n`;
    }
    if(t[0]!=="split"||nodeCount(t)<=opts.cutBudget){leaf(t,decl,checked,p)}
    else{
      const [,n,s,kids]=t,ds=[],cs=[];
      for(let j=0;j<24;j++){
        const d2=decl+"S"+String(j).padStart(2,"0"),c2="checked_"+d2;
        const p2=`(refine ${p} ${st(s)} (some ${move(j)}))`;
        if(nodeCount(kids[j])>opts.cutBudget){
          const sub=name+"S"+String(j).padStart(2,"0");
          splitCut(kids[j],sub,d2,c2,p2);imports.add(sub);
        }else leaf(kids[j],d2,c2,p2);
        ds.push(d2);cs.push(c2);
      }
      body+=`def ${decl}Kids : Move → Cut := byCutMove [${ds.join(", ")}]\n`;
      body+=`theorem ${decl}Kids_checked (mv : Move) : check 1000 (refine ${p} ${st(s)} (some mv)) 6 (${decl}Kids mv) = true := by\n  rcases mv with ⟨w,r,q⟩\n  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega\n  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl\n  all_goals cases w <;> cases r\n`;
      body+=Array.from({length:6},(_,q)=>[q,q+6,q+12,q+18].map(j=>`  · exact ${cs[j]}\n`).join("")).join("");
      body+=`def ${decl} : Cut := .split ${n} ${st(s)} ${decl}Kids\ntheorem ${checked} : check 1000 ${p} 6 ${decl} = true := by\n  change (BB6.Agent10ZipAudit.zipQueryOK 1000 ${p} ${n} ${st(s)} &&\n    BB6.Agent31ThreeHole.allMoves (fun mv =>\n      if mv.next.val ≤ 6 then check 1000 (refine ${p} ${st(s)} (some mv)) (nextCut 6 mv) (${decl}Kids mv) else true)) = true\n  simp only [Bool.and_eq_true]\n  refine ⟨by decide +kernel, BB6.Agent31ThreeHole.allMoves_of _ ?_⟩\n  intro mv\n  have h : mv.next.val ≤ 6 := by omega\n  have hc : nextCut 6 mv = 6 := by unfold nextCut; omega\n  simpa only [if_pos h, hc] using ${decl}Kids_checked mv\n`;
    }
    out[name+".lean"]=[...imports].sort().map(k=>"import "+k+"\n").join("")+head+"open BB6.Agent46CanonicalCut\n\n"+body+"#print axioms "+checked+"\n"+tail;
  }
  const joinNames=[];
  for(let i=0;i<24;i++){let kidid=String(i).padStart(2,"0"),name=prefix+"Kid"+kidid;joinNames.push(name);if(opts.cutBudget&&nodeCount(kids[i])>opts.cutBudget){splitCut(kids[i],name,"kid"+kidid,"checked"+kidid,`(child ${move(i)})`);continue;}out[name+".lean"]=`import ${prefix}Base\n`+[...refs(kids[i])].sort().map(k=>`import ${k}\n`).join("")+head+`open BB6.Agent46CanonicalCut\n\ndef kid${kidid} : Cut := ${render(kids[i])}\ntheorem checked${kidid} : check 1000 (child ${move(i)}) 6 kid${kidid} = true := by decide +kernel\n#print axioms checked${kidid}\n`+tail}
  const holes=d.parse(e.root).filter(x=>x<0).length,targetHoles=d.parse(e.target).filter(x=>x<0).length;
  out[prefix+".lean"]=joinNames.map(x=>`import ${x}\n`).join("")+head+`open BB6.Agent46CanonicalCut\n\ndef kids : Move → Cut := byCutMove [${kids.map((_,i)=>"kid"+String(i).padStart(2,"0")).join(", ")}]\ntheorem kids_checked (mv : Move) : check 1000 (child mv) 6 (kids mv) = true := by\n  rcases mv with ⟨w,r,q⟩\n  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega\n  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl\n  all_goals cases w <;> cases r\n`+Array.from({length:6},(_,q)=>[q,q+6,q+12,q+18].map(i=>`  · exact checked${String(i).padStart(2,"0")}\n`).join("")).join("")+`
def parentCut : Cut := .split ${n} ${st(slot)} kids
theorem parent_checked : check 1000 parent 6 parentCut = true := by
  change (BB6.Agent10ZipAudit.zipQueryOK 1000 parent ${n} ${st(slot)} &&
    BB6.Agent31ThreeHole.allMoves (fun mv =>
      if mv.next.val ≤ 6 then check 1000 (child mv) (nextCut 6 mv) (kids mv) else true)) = true
  simp only [Bool.and_eq_true]
  refine ⟨parent_query, BB6.Agent31ThreeHole.allMoves_of _ ?_⟩
  intro mv
  have h : mv.next.val ≤ 6 := by omega
  have hc : nextCut 6 mv = 6 := by unfold nextCut; omega
  simpa only [if_pos h, hc] using kids_checked mv

def frontier := residuals parent 6 parentCut
theorem frontier_count : frontier.length = 1 := by decide +kernel
theorem frontier_mass : openMass ${holes} 6 parentCut = ${25**targetHoles} := by decide +kernel
theorem frontier_exact : frontier.all (fun e => BB6.Agent31ThreeHole.tableOK e.2 targetTable) = true := by decide +kernel

theorem parent_cover_of_child (T : Nat) (hT : 1000 ≤ T)
    (hh : Cover (WeightedBound T) targetTable) :
    Cover (WeightedBound T) parent := by
  apply Cover.leaf
  intro m hm
  apply bound_of_residuals 1000 T parent 6 parentCut hT (by omega)
    parent_support parent_root parent_nohalt parent_checked
  · intro e he m' hm'
    have htab := BB6.Agent31ThreeHole.tableOK_sound _ _ (List.all_eq_true.mp frontier_exact e he)
    exact hh.sound m' (htab ▸ hm')
  · exact BB6.Agent1Raw133.compatible_quotient_of_compatible parent m hm

#print axioms parent_checked
#print axioms frontier_count
#print axioms frontier_mass
#print axioms frontier_exact
#print axioms parent_cover_of_child
`+tail;
  return out;
}
module.exports={emitSources};
if(require.main===module){
  const fs=require("node:fs"),path=require("node:path"),d=require("./discover.cjs");
  const n=Number(process.argv[2]||4); if(![4,5,6].includes(n))throw Error("unsupported ancestor");
  const read=p=>JSON.parse(fs.readFileSync(path.join(__dirname,p),"utf8"));
  const e=read("ancestor"+n+"-tree.json"), b=read("ancestor"+n+"-far.json");
  const prefix="Raw133A30Ancestor"+n, namespace="BB6.Agent30Raw133A"+n;
  const out=emitSources(e,b,prefix,namespace,d), dir=path.join(__dirname,"generated-ancestor"+n);
  fs.mkdirSync(dir,{recursive:true});
  for(const [name,content] of Object.entries(out)){
    const p=name===prefix+".lean"?path.join(__dirname,name):path.join(dir,name);
    if(name===prefix+".lean"&&fs.existsSync(p)&&fs.readFileSync(p,"utf8")!==content)throw Error("committed root mismatch: "+p);
    fs.writeFileSync(p,content);
  }
  console.log(Object.keys(out).length+" exact generated Lean modules");
}
