function generator(aids){
 const visitBudget=Number(process.env.F412_TREE_VISIT_BUDGET||5000);
 if(!Number.isSafeInteger(visitBudget)||visitBudget<1) throw new Error('F412_TREE_VISIT_BUDGET must be a positive safe integer');
 const move=i=>`${+(i>=12)}${i%12>=6?"R":"L"}${"ABCDEF"[i%6]}`, moves=Array.from({length:24},(_,i)=>move(i)), leanMove=i=>`⟨${i>=12},${i%12>=6},${i%6}⟩`, slot=s=>`(${s>>1},${!!(s&1)})`, base=["1RB","---","1LC","---","1RF","0LD","0RE","1LB","1RC","---","---","0RA"];
 const known=[{"key":"1RB1LB1LC1LD1RF0LD0RE1LB1RC---0LA1RF","mod":"F412F1FiveUnary","ns":"BB6.Agent26F412F1FiveUnary","p":"p .a","never":"never .a"},{"key":"1RB---1LC1LD1RF0LD0RE1LB1RC---0LD1RF","mod":"F412F1FiveUnary","ns":"BB6.Agent26F412F1FiveUnary","p":"p .b","never":"never .b"},{"key":"1RB1RC1LC1LD1RF0LD0RE1LB1RC---1LA1RF","mod":"F412F1FiveUnary","ns":"BB6.Agent26F412F1FiveUnary","p":"p .c","never":"never .c"},{"key":"1RB1RC1LC1LD1RF0LD0RE1LB1RC---0LD0LA","mod":"F412F1FiveUnary","ns":"BB6.Agent26F412F1FiveUnary","p":"p .d","never":"never .d"},{"key":"1RB1RC1LC1LD1RF0LD0RE1LB1RC---1LA0LA","mod":"F412F1FiveUnary","ns":"BB6.Agent26F412F1FiveUnary","p":"p .e","never":"never .e"},{"key":"1RB1RD1LC---1RF0LD0RE1LB1RC1RF0RA0LA","mod":"F412F1Alternating","ns":"BB6.Agent26F412F1Alternating","p":"p .a","never":"never .a"},{"key":"1RB1RD1LC---1RF0LD0RE1LB1RC1RF0RA0LE","mod":"F412F1Alternating","ns":"BB6.Agent26F412F1Alternating","p":"p .b","never":"never .b"},{"key":"1RB0RB1LC---1RF0LD0RE1LB1RC1RF0RA0RE","mod":"F412F1Alternating","ns":"BB6.Agent26F412F1Alternating","p":"p .c","never":"never .c"},{"key":"1RB1RD1LC---1RF0LD0RE1LB1RC1RF0RA0RE","mod":"F412F1Alternating","ns":"BB6.Agent26F412F1Alternating","p":"p .d","never":"never .d"},{"key":"1RB1RE1LC1LD1RF0LD0RE1LB1RC1RA---0LB","mod":"F412F1UnaryFamily","ns":"BB6.Agent26F412F1Unary","p":"p .zeroLB","never":"never .zeroLB"},{"key":"1RB1RE1LC1LD1RF0LD0RE1LB1RC1RA---0LE","mod":"F412F1UnaryFamily","ns":"BB6.Agent26F412F1Unary","p":"p .zeroLE","never":"never .zeroLE"},{"key":"1RB1RE1LC1LD1RF0LD0RE1LB1RC1RA---1LB","mod":"F412F1UnaryFamily","ns":"BB6.Agent26F412F1Unary","p":"p .oneLB","never":"never .oneLB"},{"key":"1RB1RE1LC1LD1RF0LD0RE1LB1RC1RA---1LE","mod":"F412F1UnaryFamily","ns":"BB6.Agent26F412F1Unary","p":"p .oneLE","never":"never .oneLE"},{"key":"1RB1RE1LC1LD1RF0LD0RE1LB1RC1RA---1RB","mod":"F412F1UnaryFamily","ns":"BB6.Agent26F412F1Unary","p":"p .oneRB","never":"never .oneRB"}];
 const sim=(t,max=10000)=>{let h=0,q=0,o=new Set();for(let n=0;n<=max;n++){let s=q*2+Number(o.has(h)),m=t[s];if(m==="---")return {n,s};if(n===max)return null;if(m[0]==="1")o.add(h);else o.delete(h);h+=m[1]==="R"?1:-1;q=m.charCodeAt(2)-65;}return null};
 function ngram(t,k,cap=120000){const M=1<<k,mask=M-1,MM=M*M,tr=t.map(m=>m==="---"?-1:12*Number(m[0])+6*(m[1]==="R")+m.charCodeAt(2)-65), edges=[new Uint8Array(M),new Uint8Array(M)], waits=[[],[]], seen=new Set(),todo=[];edges[0][0]=edges[1][0]=1;let fail=false;
 const add=(s,l,r)=>{let id=s*MM+l*M+r;if(seen.has(id))return;seen.add(id);todo.push(id);if(tr[s]<0||todo.length>cap)fail=true;};
 const pop=(id,e)=>{let r=id&mask,l=(id>>k)&mask,s=Math.floor(id/MM),m=tr[s],q=m%6,w=Math.floor(m/12),R=m%12>=6;if(R)add(2*q+(r&1),((l<<1)|w)&mask,(r>>1)|(e<<(k-1)));else add(2*q+(l&1),(l>>1)|(e<<(k-1)),((r<<1)|w)&mask);};
 function edge(d,x,e){if(edges[d][x]&(1<<e))return;edges[d][x]|=1<<e;for(const id of waits[d][x]||[]) {pop(id,e);if(fail)return;}}
 add(0,0,0);for(let i=0;i<todo.length&&!fail;i++){let id=todo[i],r=id&mask,l=(id>>k)&mask,s=Math.floor(id/MM),m=tr[s],R=m%12>=6,w=Math.floor(m/12),d=R?0:1,push=R?l:r,popx=R?r:l;edge(d,((push<<1)|w)&mask,push>>(k-1));if(fail)break;d=1-d;(waits[d][popx]??=[]).push(id);let v=edges[d][popx];for(let e=0;e<2;e++)if(v&(1<<e)){pop(id,e);if(fail)break}}
 if(fail)return null;
 const rows=Array.from({length:12},()=>[]);for(const id of todo)rows[Math.floor(id/MM)].push(id%MM);
 function trie(xs){if(xs.length===0)return ".empty";if(xs.length===1&&xs[0]===0)return ".leaf";const ev=[],od=[];for(const x of xs)(x&1?od:ev).push(x>>1);return `(.branch ${trie(ev)} ${trie(od)})`;}
 const bitset=es=>"0x"+es.reduce((v,x,j)=>v|(BigInt(x)<<BigInt(2*j)),0n).toString(16);
 return {data:`⟨${k-1},${bitset(edges[0])},${bitset(edges[1])},#[${rows.map(trie).join(",")}]⟩`,states:todo.length,k};}
 const output=[];
 for(const a of aids){const externals=[],stats={window:0,last:0,split:0,external:0,open:0,maxWidth:0,maxSteps:0,states:0};const p0=base.slice();p0[11]=move(a);let visited=0;const label=move(a),ns=`BB6.Agent26F412TreeF1${label}`, fname=`F412TreeF1${label}.lean`, pexpr=t=>{let s=`fChild (5 : Fin 9) ${leanMove(a)}`;for(const j of [1,3,9,10])if(t[j]!=="---")s=`refine (${s}) ${slot(j)} (some ${leanMove(moves.indexOf(t[j]))})`;return s;};
 function visit(t){visited++;const key=t.join(""),x=known.find(v=>v.key===key);if(x){const i=externals.length;externals.push({...x,key,expr:`${x.ns}.${x.p}`});stats.external++;return `.external ${i}`;}
 const h=visited<=visitBudget?sim(t):null;if(h){stats.maxSteps=Math.max(stats.maxSteps,h.n);if(t.filter(x=>x==="---").length===1){stats.last++;return `.last ${h.n} ${slot(h.s)}`;}stats.split++;let children=moves.map(m=>{const u=t.slice();u[h.s]=m;return visit(u)});return `.split ${h.n} ${slot(h.s)} [${children.join(",\n")}]`;}
 for(let k=1;k<=(visited<=visitBudget?12:0);k++){const c=ngram(t,k);if(c){stats.window++;stats.maxWidth=Math.max(stats.maxWidth,k);stats.states+=c.states;return `.localWindow ${c.data}`;}}
 const i=externals.length;externals.push({key,expr:pexpr(t),open:true});stats.open++;return `.external ${i}`;}
 let root=sim(p0);let children=[],rootExpr=null;if(root&&p0.filter(x=>x==="---").length>1){stats.split++;stats.maxSteps=Math.max(stats.maxSteps,root.n);children=moves.map(m=>{const t=p0.slice();t[root.s]=m;return visit(t)});}else rootExpr=visit(p0);
 let imports=["F412Tree",...new Set(externals.filter(x=>!x.open).map(x=>x.mod))];
 let src=imports.map(x=>`import ${x}`).join("\n")+`\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nnamespace ${ns}\nopen BB6Coverage BB6.Agent13BlankDelay BB6.Agent26F412Graft BB6.Agent26F412Tree BB6.Agent26F412TwoHole\n\ndef parent : PartialMachine := fChild (5 : Fin 9) ${leanMove(a)}\n`;
 externals.forEach((x,i)=>{src+=`def e${i} : PartialMachine := ${x.expr}\n`;});
 src+=`def ext : List PartialMachine := [${externals.map((_,i)=>"e"+i).join(",")}]\n`;
 const opens=externals.map((x,i)=>x.open?i:null).filter(x=>x!==null),args=opens.map(i=>`(h${i} : ∀ m, compatible e${i} m → WeightedBound B m)`).join("\n    "),vars=opens.map(i=>"h"+i).join(" ");
 src+=`theorem ext_sound (B : Nat) ${args} :\n    ∀ p ∈ ext, ∀ m, compatible p m → WeightedBound B m := by\n  intro p hp m hm\n`;
 if(externals.length===0)src+=`  simp [ext] at hp\n`;else{src+=`  have he : ${externals.map((_,i)=>`p = e${i}`).join(" ∨ ")} := by simpa [ext] using hp\n`;if(externals.length>1)src+=`  rcases he with ${externals.map(()=>"h").join(" | ")}\n`;else src+=`  have h := he\n`;
 externals.forEach((x,i)=>{src+=`${externals.length>1?"  · ":"  "}subst p\n${externals.length>1?"    ":"  "}${x.open?`exact h${i} m hm`:`exact weighted_never B m (${x.ns}.${x.never} m hm)`}\n`});}
 if(rootExpr!==null){src+=`def tree : Tree := ${rootExpr}\ntheorem checked : BB6.Agent26F412Tree.check ext parent tree 5 = true := by decide\ntheorem parent_sound (B : Nat) (hB : 10008 ≤ B) ${args} (m : Machine) (hm : compatible parent m) : WeightedBound B m :=\n  BB6.Agent26F412Tree.sound B hB ext (ext_sound B ${vars}) parent tree 5 checked m hm\n`;}else{
 src+=`def branch (mv : Move) : PartialMachine := refine parent ${slot(root.s)} (some mv)\n`;
 children.forEach((d,i)=>{src+=`def t${i} : Tree := ${d}\ntheorem checked${i} : BB6.Agent26F412Tree.check ext (branch ${leanMove(i)}) t${i} 4 = true := by decide\n`;});
 src+=`theorem all_children (B : Nat) (hB : 10008 ≤ B) ${args} (mv : Move) (m : Machine)\n    (hm : compatible (branch mv) m) : WeightedBound B m := by\n  rcases mv with ⟨w,d,q⟩\n  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega\n  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> cases w <;> cases d <;>\n    first\n${moves.map((_,i)=>`    | exact BB6.Agent26F412Tree.sound B hB ext (ext_sound B ${vars}) _ t${i} 4 checked${i} m hm`).join("\n")}\n`;
 src+=`theorem parent_sound (B : Nat) (hB : 10008 ≤ B) ${args} (m : Machine) (hm : compatible parent m) : WeightedBound B m := by\n  apply split_at_hole_at B parent ${slot(root.s)} ${root.n} (by omega) (by decide) (by decide) (by decide) (by decide)\n  · intro mv m' hc\n    exact all_children B hB ${vars} mv m' hc\n  · exact hm\n`;}
 if(opens.length){
  src=src.replace("import F412Tree\n","import F412TreePointwise\n");
  src+="\ndef openTables : List PartialMachine := ["+opens.map(i=>"e"+i).join(",")+"]\n";
  src+="theorem parent_disposition (B : Nat) (hB : 10008 ≤ B) (m : Machine) (hm : compatible parent m) :\n    WeightedBound B m ∨ ∃ p ∈ openTables, compatible p m := by\n  by_cases ho : ∃ p ∈ openTables, compatible p m\n  · exact Or.inr ho\n  · left\n    have hext : ∀ p ∈ ext, compatible p m → WeightedBound B m := by\n      intro p hp hc\n";
  src+="      have he : "+externals.map((_,i)=>"p = e"+i).join(" ∨ ")+" := by simpa [ext] using hp\n";
  if(externals.length>1)src+="      rcases he with "+externals.map(()=>"h").join(" | ")+"\n";
  else src+="      have h := he\n";
  externals.forEach((x,i)=>{
    const indent=externals.length>1?"        ":"      ";
    src+=(externals.length>1?"      · ":"      ")+"subst p\n"+indent+(x.open?"exact False.elim (ho ⟨e"+i+", by simp [openTables], hc⟩)":"exact weighted_never B m ("+x.ns+"."+x.never+" m hc)")+"\n";
  });
  if(rootExpr!==null)src+="    exact soundAt B hB ext m hext parent tree 5 checked hm\n";
  else{
    src+="    apply split_at_hole_fixed B parent "+slot(root.s)+" "+root.n+" (by omega) (by decide) (by decide) (by decide) (by decide) m hm\n    intro mv hc\n    rcases mv with ⟨w,d,q⟩\n    have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega\n    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> cases w <;> cases d <;>\n      first\n"+moves.map((_,i)=>"      | exact soundAt B hB ext m hext _ t"+i+" 4 checked"+i+" hc").join("\n")+"\n";
  }
  src+="#print axioms parent_disposition\n";
 }

 src+=`#print axioms ext_sound\n#print axioms parent_sound\nend ${ns}\n`;
 output.push({fname,src,stats,open:externals.filter(x=>x.open).map(x=>x.key),external:externals.filter(x=>!x.open).map(x=>x.key)});
 }
 return output;
}
if (typeof module !== "undefined") { module.exports = generator; if (require.main === module) {const fs=require("node:fs");const ids=process.argv.slice(2).map(Number); for(const o of generator(ids)){fs.writeFileSync(o.fname,o.src);console.log(JSON.stringify({file:o.fname,stats:o.stats,open:o.open}));}}}
