// Exact 28-phase R2 return generator; requires the existing LDPeriodicSweep.js.
// node OneREOneLER2.js > Raw30OneREOneLER2.lean
function makeR2(old){
 const suffixes=["0100100101","010100101","010100101","01100101","01001001001","0101001001","010100100101","01100100101","0100101101","010101101","010101001001","01101001001","01001001001001","0101001001001","0101001001001001","011001001001001","01001011001001","0101011001001","010101001011","01101001011","010010010100100101","01010010100100101","0101001010100101","011001010100101","01001001010101","0101001010101","010100101101","01100101101"];
 const costs=[60,96,60,108,60,108,60,104,60,114,60,100,60,112,60,104,60,140,60,156,60,96,60,114,60,96,60,94],table="1RB---1RC0LC0RD1RE1LB0RF1LE0LF0LB0RA";
 let body=old.slice(old.indexOf("function generate"),old.indexOf("if(typeof require"));
 const sub=(old,nu)=>{if(!body.includes(old))throw Error("generator interface changed: "+old);body=body.replace(old,nu)};
 sub("const goal=[start[0],grow(start[1]),grow(start[2])];","const goal=spec.goal;");
 sub('"def start : PZ :="+pz(start));','"def start : PZ :="+pz(start),"def finish : PZ :="+pz(goal));');
 sub(' (start.eval n) = some (start.eval (1+n)) := by","  rw [← PZ.grow_sound start 1 n]",',' (start.eval n) = some (finish.eval n) := by",');
 sub('  if(spec.packed){','  lines.push("#print axioms advance","end BB6.Agent32Raw30ZeroRELF34",""); return SUPPORT+lines.join("\\n");\n  if(spec.packed){');
 sub("const w=s=>'['+Array.from(s,c=>c==='1'?'true':'false').join(',')+']';",`const w=s=>' (w "'+s+'")';`);
 const specs=Object.fromEntries(suffixes.map((s,i)=>["R2Phase"+i,{table,start:[1,[""],["001".repeat(3-i%2),"001001",s]],goal:[1,[""],["001".repeat(4-i%2),"001001",suffixes[(i+1)%28]]],A:22,B:costs[i],seed:0}]));
 const gen=new Function("specs",body+"\nreturn generate;")(specs);
 let output="",offsets=[],terms=[],names=[];
 for(let i=0;i<28;i++){
   let src=gen("R2Phase"+i),from=src.indexOf("def start : PZ"),to=src.indexOf("#print axioms advance");
   if(i===0)output=src.slice(0,from).replace("BB6.Agent32Raw30ZeroRELDR2Phase0","BB6.Agent32Raw30OneREOneLER2");
   let phase=src.slice(from,to);
   // All finite checker computations and the two variable sweeps are retained.
   output+=`namespace Phase${i}\n${phase}end Phase${i}\n\n`;
   const off=(7+i-(3-i%2))/2;
   if(!Number.isInteger(off))throw Error("offset");
   offsets.push(off);terms.push(`(22*(k+${off})+${costs[i]})`);names.push(`(Phase${i}.advance (k+${off}))`);
 }
 const sum=costs.reduce((x,y,i)=>x+y+22*offsets[i],0);
 if(sum!==7926)throw Error("epoch cost "+sum);
 // Adjacent endpoints use the same literal suffix and a different cut of
 // the same 001001 block. Prove the equality explicitly via normalization.
 output+=`open BB6Coverage.Agent50Zipper\n`;
 for(let i=0;i<28;i++){
   let j=(i+1)%28,o=offsets[i],p=i===27?16:offsets[j];
   output+=`theorem link${i} (k : Nat) : Phase${i}.finish.eval (k+${o}) = Phase${j}.start.eval (k+${p}) := by\n  simp [Phase${i}.finish,Phase${j}.start,PZ.eval,Word.eval,rep,w,List.append_assoc]\n`;
   output+=`theorem edge${i} (k : Nat) : run0 table (22*(k+${o})+${costs[i]}) (Phase${i}.start.eval (k+${o})) = some (Phase${j}.start.eval (k+${p})) := by\n  rw [← link${i} k]\n  exact Phase${i}.advance (k+${o})\n`;
 }
 output+=`theorem epoch (k : Nat) : run0 table (616*k+7926) (Phase0.start.eval (k+2)) = some (Phase0.start.eval (k+16)) := by\n  rw [show 616*k+7926=${terms.join("+")} by omega]\n  exact ${Array.from({length:28},(_,i)=>`(edge${i} k)`).reduce((a,b)=>`(join0 ${a} ${b})`)}\n`;
 const t=table.match(/.../g);
 function step(c){let [q,l,r]=c,tr=t[2*q+Number(l[0]??"0")];if(tr==="---")throw Error("hole");return tr[1]==="R"?[tr.charCodeAt(2)-65,(r[0]??"0")+tr[0]+l.slice(1),r.slice(1)]:[tr.charCodeAt(2)-65,l.slice(1),tr[0]+r]}
 let c=[0,"",""],proof=[];const zz=c=>`⟨${c[0]},w "${c[1]}",w "${c[2]}"⟩`;
 for(let i=0;i<456;){let k=Math.min(40,456-i),a=c;for(let j=0;j<k;j++)c=step(c);let name="seed"+i;output+=`theorem ${name} : run0 table ${k} ${zz(a)} = some ${zz(c)} := rfl\n`;proof.push(name);i+=k}
 if(JSON.stringify(c)!==JSON.stringify([1,"","001".repeat(7)+suffixes[0]]))throw Error("seed mismatch");
 output+=`def family (k : Nat) : Z0 := Phase0.start.eval (14*k+2)\ntheorem first : run0 table 456 ⟨0,[],[]⟩ = some (family 0) := by\n  exact ${proof.reduce((a,b)=>`(join0 ${a} ${b})`)}\ntheorem growth (k : Nat) : run0 table (616*(14*k)+7926) (family k) = some (family (k+1)) := by\n  unfold family\n  rw [show 14*(k+1)+2=14*k+16 by omega]\n  exact epoch (14*k)\ntheorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=\n  never_of_growth table family 456 (fun k => 616*(14*k)+7926) first (by intro; omega) growth m hm\n#print axioms never\nend BB6.Agent32Raw30OneREOneLER2\n`;
 return output;
}
const fs=require("fs"),path=require("path");process.stdout.write(makeR2(fs.readFileSync(path.join(__dirname,"LDPeriodicSweep.js"),"utf8")));
