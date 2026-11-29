// Reproduce source from Agent38's compressed finite certificates.
function emitCrossing(cert){
 const fail=m=>{throw Error(m)}, req=(x,m)=>{if(!x)fail(m)}, b=x=>x?"true":"false", word=w=>"["+w.map(b).join(",")+"]", list=w=>"["+w.join(",")+"]";
 const hstr=h=>list(Array.from({length:h.length/2},(_,i)=>`(${h[2*i]},${h[2*i+1]})`));
 const literal=cert.table.replaceAll("_","").match(/.{3}/g);
 const moves=literal.map(t=>t==="---"?null:[+t[0],t[1]==="R",t.charCodeAt(2)-65]);
 req(moves.length===12&&cert.period===3,"literal or phase count");
 req(cert.table===({76:"1RB1RE_1RC0LB_0RD0RA_1LD1LB_---1RF_1RC0RB",163:"1RB1RF_1RC0LB_0RD0RE_1LD1LB_---1LF_0RA1RA"})[cert.id],"wrong literal");
 const ns=`BB6Coverage.Agent35.CrossingLeaf${cert.id}`, prefix=`Raw44Cross${cert.id}`,files={};
 const setup=`set_option maxHeartbeats 0\nset_option maxRecDepth 1000000\nnamespace ${ns}\nopen BB6Coverage Agent35.CrossingHistory Agent35.CrossingRegular Agent35.ScanInvariant Agent35.CrossingPackedFrontier\n`;
 const finish=`\nend ${ns}\n`;
 let table=`def table : PartialMachine := fun s => match s.1.val,s.2 with\n`;
 moves.forEach((m,i)=>{if(m)table+=`  | ${i>>1},${b(i%2)} => some (some ⟨${b(m[0])},${b(m[1])},${m[2]}⟩)\n`});table+="  | _,_ => none\n";
 files[prefix+"Table.lean"]=`import CrossingPackedFrontier\n${setup}${table}${finish}`;
 const dfa=cert.languages.map(([rows,accept])=>({rows:[[0,0],...rows.map(r=>r.map(j=>j+1))],accept:new Set(accept.map(j=>j+1))}));
 const step=(d,q,x)=>d.rows[q]?.[x]??0;
 // Convert each valid local row directly to an inductive Cell proof.
 function proveCell(l,x,y,r){
   req(l.length%2===0&&r.length%2===0,"odd crossing history");
   if(!l.length){req(!r.length&&x===y,"invalid idle cell");return `(Cell.idle ${b(x)})`}
   let q=l[0],c=x,j=0,calls=[],vp;
   while(true){const m=moves[2*q+c];req(m,"undefined local move");const [z,right,next]=m;
     if(!right){req(next===l[1],"left exit mismatch");vp=`(@Visit.leave table ${q} ${next} ${b(c)} ${b(z)} (by decide +kernel))`;c=z;break}
     req(j+1<r.length&&r[j]===next,"right exit mismatch");
     calls.push({q,x:c,a:next,b:r[j+1],z,j});q=r[j+1];c=z;j+=2;
   }
   for(let k=calls.length-1;k>=0;k--){const a=calls[k];vp=`(@Visit.call table ${a.q} ${b(a.x)} ${a.a} ${a.b} ${b(a.z)} ${hstr(r.slice(a.j+2,j))} ${l[1]} ${b(c)} (by decide +kernel) ${vp})`}
   return `(@Cell.more table ${l[0]} ${l[1]} ${hstr(l.slice(2))} ${b(x)} ${b(c)} ${b(y)} ${hstr(r.slice(0,j))} ${hstr(r.slice(j))} ${vp} ${proveCell(l.slice(2),c,y,r.slice(j))})`;
 }
 let stats=[];
 for(let i=0;i<3;i++){
   const raw=cert.edges[i],hist=[[],[1,1]],map=new Map([["",0],["1,1",1]]);
   const hid=h=>{let k=h.join(",");if(!map.has(k)){map.set(k,hist.length);hist.push(h)}return map.get(k)};
   const es=raw.map(([l,x,y,r])=>({src:hid(l),x,y,dst:hid(r),l,r}));
   const estr=e=>`⟨${e.src},${b(e.x)},${b(e.y)},${e.dst}⟩`;
   const finalPaths=new Map([[0,[]]]),todo=[0];
   for(let k=0;k<todo.length;k++){const q=todo[k];for(const e of es)if(e.x===0&&e.dst===q&&!finalPaths.has(e.src)){finalPaths.set(e.src,[e,...finalPaths.get(q)]);todo.push(e.src)}}
   const d=dfa[i],nxt=dfa[(i+1)%3];
   const dom=[{q:1,S:[1]}],domSeen=new Set(["1;1"]);
   for(let k=0;k<dom.length;k++){const {q,S}=dom[k];if(d.accept.has(q))req(S.some(s=>finalPaths.has(s)),"domain failure");for(let x=0;x<2;x++){const u=step(d,q,x);if(!u)continue;const T=[...new Set(es.filter(e=>e.x===x&&S.includes(e.src)).map(e=>e.dst))].sort((a,b)=>a-b),key=u+";"+T.join(",");if(!domSeen.has(key)){domSeen.add(key);dom.push({q:u,S:T})}}}
   const img=[{q:1,o:step(nxt,1,0),h:1}],imgSeen=new Set([`1;${step(nxt,1,0)};1`]);
   for(let k=0;k<img.length;k++){const {q,o,h}=img[k];if(d.accept.has(q)&&h===0)req(nxt.accept.has(o),"image failure");for(const e of es)if(e.src===h){const u=step(d,q,e.x);if(!u)continue;const v=step(nxt,o,e.y),key=`${u};${v};${e.dst}`;if(!imgSeen.has(key)){imgSeen.add(key);img.push({q:u,o:v,h:e.dst})}}}
   for(const q of d.accept)req(d.accept.has(step(d,q,0)),"padding failure");
   stats.push({phase:i,hist:hist.length,edges:es.length,dom:dom.length,img:img.length,finals:todo.length});
   let code=`import ${prefix}Table\n${setup}\nnamespace Phase${i}\n`;
   code+=`def lang : DFA := ⟨#${list(d.rows.map(r=>`(${r[0]},${r[1]})`))},#${list(d.rows.map((_,q)=>b(d.accept.has(q))))}⟩\n`;
   code+=`def hist : Nat → History\n${hist.map((h,j)=>`  | ${j} => ${hstr(h)}`).join("\n")}\n  | _ => []\n`;
   code+=`def es : List Edge := ${list(es.map(estr))}\n`;
   es.forEach((e,j)=>{code+=`theorem cell${j} : Cell table (hist ${e.src}) ${b(e.x)} (hist ${e.dst}) ${b(e.y)} :=\n  ${proveCell(e.l,e.x,e.y,e.r)}\n`});
   code+=`theorem localValid : ∀ e ∈ es, Cell table (hist e.src) e.x (hist e.dst) e.y := by\n  intro e he\n  simp only [es,List.mem_cons,List.not_mem_nil,or_false] at he\n  rcases he with ${es.map(()=> "rfl").join(" | ")}\n${es.map((_,j)=>`  · exact cell${j}`).join("\n")}\n`;
   code+=`def finals : List Nat := ${list(todo)}\n`;
   code+=`theorem zeroFinal : ∀ s ∈ finals, ∃ n out, Path es s (List.replicate n false) out 0 := by\n  intro s hs\n  simp only [finals,List.mem_cons,List.not_mem_nil,or_false] at hs\n  rcases hs with ${todo.map(()=> "rfl").join(" | ")}\n`;
   for(const s of todo){const p=finalPaths.get(s);let term="(Path.nil 0)";for(let k=p.length-1;k>=0;k--)term=`(Path.cons (${estr(p[k])} : Edge) (by decide +kernel) ${term})`;code+=`  · exact ⟨${p.length},${word(p.map(e=>e.y))},${term}⟩\n`}
   code+=`def domains : List DomainRow := ${list(dom.map(r=>`⟨${r.q},${list(r.S)}⟩`))}\n`;
   code+=`def images : List ImageRow := ${list(img.map(r=>`⟨${r.q},${r.o},${r.h}⟩`))}\n`;
   code+=`theorem domainChecked : domains.all (domainOK lang es finals domains) = true := by decide +kernel\n`;
   code+=`theorem padChecked : ∀ s, lang.ok s = true → lang.ok (lang.step s false) = true :=\n  pad_of_finite lang (by decide +kernel)\n`;
   code+=`end Phase${i}\n${finish}`;
   files[prefix+"Phase"+i+".lean"]=code;
 }
 let out=`${[0,1,2].map(i=>`import ${prefix}Phase${i}`).join("\n")}\n${setup}`;
 for(let i=0;i<3;i++){let j=(i+1)%3;const P=`Phase${i}`,Q=`Phase${j}`;
   out+=`theorem step${i} (w : List Bool) (ha : ${P}.lang.ok (${P}.lang.run 1 w) = true) :\n    ∃ n v, Chain table [(1,1)] (w++List.replicate n false) v ∧ ${Q}.lang.ok (${Q}.lang.run 1 (false::v)) = true :=\n  phase_step table ${P}.lang ${Q}.lang ${P}.es ${P}.hist 1 0 1 1\n    ${P}.localValid (by rfl) (by rfl) ${P}.finals ${P}.zeroFinal ${P}.domains ${P}.images\n    (by decide +kernel) (by decide +kernel) (by decide +kernel) ${P}.padChecked\n    ${P}.domainChecked (by decide +kernel) (by decide +kernel) (by decide +kernel) w ha\n`;
 }
 out+=`def lang (i : Nat) (w : List Bool) : Prop := match i with\n  | 0 => Phase0.lang.ok (Phase0.lang.run 1 w) = true\n  | 1 => Phase1.lang.ok (Phase1.lang.run 1 w) = true\n  | 2 => Phase2.lang.ok (Phase2.lang.run 1 w) = true\n  | _ => False\n\ndef nextPhase : Nat → Nat\n  | 0 => 1\n  | 1 => 2\n  | _ => 0\n\ntheorem closed (i : Nat) (w : List Bool) (ha : lang i w) :\n    ∃ n v, Chain table [(1,1)] (w++List.replicate n false) v ∧ lang (nextPhase i) (false::v) := by\n  have hi : i=0 ∨ i=1 ∨ i=2 := by\n    by_contra hn\n    have h3 : 3 ≤ i := by omega\n    obtain ⟨j,rfl⟩ : ∃ j, i=j+3 := ⟨i-3,by omega⟩\n    exact ha\n  rcases hi with rfl|rfl|rfl\n  · exact step0 w ha\n  · exact step1 w ha\n  · exact step2 w ha\n`;
 const [entry,w]=cert.roots[0];
 out+=`theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=\n  never_of_regular_crossings table lang nextPhase 0 ${entry} ${word(w)}\n    (by decide) (by decide +kernel) (by decide +kernel) closed m hm\n\n#print axioms never\n${finish}`;
 files[prefix+".lean"]=out;
 return {files,stats};
}
module.exports={emitCrossing};
if(require.main===module){const fs=require('fs'),zlib=require('zlib'),path=require('path');const out=process.argv[2];fs.mkdirSync(out,{recursive:true});for(const p of process.argv.slice(3)){const cert=JSON.parse(zlib.gunzipSync(Buffer.from(fs.readFileSync(p,'utf8'),'base64')).toString('utf8'));const r=emitCrossing(cert);for(const [n,s] of Object.entries(r.files))fs.writeFileSync(path.join(out,n),s);console.log(cert.id,r.stats)}}
