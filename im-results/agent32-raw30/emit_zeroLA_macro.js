// Recreate exact Lean certificate sources with node emit_zeroLA_macro.js.
const fs=require('fs');
function emit(table,w,offset) {
 const m=2**w,p=table.match(/.../g), edges=[new Map([[0,new Set([0])]]),new Map([[0,new Set([0])]])], ids=[new Map([["",0]]),new Map([["",0]])], words=[[[]],[[]]],configs=new Map,pending=[],waiting=[new Map,new Map];
 function macro(q,a){let h=q%w,s=Math.floor(q/w),b=a,seen=new Set,steps=0;while(h>=0&&h<w){let id=(s*w+h)*m+b;if(seen.has(id))throw Error("internal loop, unsupported in Lean finite exit checker");seen.add(id);let v=p[2*s+(Math.floor(b/2**h)%2)];if(v==="---")throw Error("missing transition");b+=(+v[0]-(Math.floor(b/2**h)%2))*2**h;s=v.charCodeAt(2)-65;h+=v[1]==="R"?1:-1;steps++}return {a:b,right:h===w,q:s*w+(h===w?0:w-1),steps}}
 function push(side,s,b){let a=words[side][s].concat(b).slice(-3);while(a.length&&a[0]===0)a.shift();const key=a.join(",");if(!ids[side].has(key)){ids[side].set(key,words[side].length);words[side].push(a)}return ids[side].get(key)}
 function add(q,a,l,r){let key=[q,a,l,r].join(",");if(configs.has(key))return;let tr=macro(q,a),c={q,a,l,r,tr};configs.set(key,c);pending.push(c)}
 function pop(c,e){let b=e%m,s=Math.floor(e/m),tr=c.tr;if(tr.right)add(tr.q,b,push(0,c.l,tr.a),s);else add(tr.q,b,s,push(1,c.r,tr.a))}
 add(offset,0,0,0);
 for(let i=0;i<pending.length;i++){const c=pending[i],tr=c.tr;let side=tr.right?1:0,old=tr.right?c.l:c.r,dest=push(1-side,old,tr.a),e=m*old+tr.a;if(!edges[1-side].has(dest))edges[1-side].set(dest,new Set);let es=edges[1-side].get(dest);if(!es.has(e)){es.add(e);for(const d of waiting[1-side].get(dest)||[])pop(d,e)}let s=tr.right?c.r:c.l;if(!waiting[side].has(s))waiting[side].set(s,[]);waiting[side].get(s).push(c);for(const e of edges[side].get(s)||[])pop(c,e)}
 const rows=Array.from({length:words[0].length},()=>[]),sym=a=>`(Sym.ofCode ${a})`,bool=b=>String(b),arr=a=>`#[\n  ${a.join(",\n  ")}\n]`;
 for(const c of configs.values()){
   const h=c.q%w;if(h!==0&&h!==w-1){if(c.q===offset&&c.a===0&&c.l===0&&c.r===0)continue;throw Error("interior nonentry")}
   const tr=c.tr,dest=push(tr.right?0:1,tr.right?c.l:c.r,tr.a);
   rows[c.l].push(`⟨⟨${Math.floor(c.q/w)},${bool(h===0)},${sym(c.a)},${c.r}⟩,${dest}⟩`);
 }
 const ecode=side=>arr(words[side].map((_,s)=>`[${[...(edges[side].get(s)||[])].map(e=>`(${Math.floor(e/m)},${sym(e%m)})`).join(",")}]`));
 const start=macro(offset,0),sid=push(start.right?0:1,0,start.a);
 if(start.right)throw Error("unexpected initial right exit");
 const M=p.map((v,i)=>v==="---"?"":`  | ${i>>1},${bool(!!(i%2))} => some ⟨${bool(v[0]==="1")},${bool(v[1]==="R")},${v.charCodeAt(2)-65}⟩`).filter(Boolean).join("\n");
 const ns=`BB6.Agent32Raw30OneLBZeroLAMacro${w}`;
 const q=Math.floor(start.q/w),pos=`.p${offset}`,entry=`⟨${start.steps},${q},false,${sym(start.a)}⟩`;
 return {count:configs.size,rows:rows.reduce((s,x)=>s+x.length,0),code:`import BlockPair${w}
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace ${ns}
open BB6BlockFAR${w} BB6.Agent32BlockPair${w}
-- ${table}
def M : Table := fun q b => match q.val,b with
${M}
  | _,_ => none
def table : BB6Coverage.PartialMachine := partialTable M

def C : Cert := ⟨${ecode(0)},${ecode(1)},${arr(rows.map(x=>`[${x.join(",\n    ")}]`))}⟩

theorem zeroL : (0,Sym.zero) ∈ atEdge C.left 0 := by decide
theorem zeroR : (0,Sym.zero) ∈ atEdge C.right 0 := by decide
theorem rows_ok : C.rowsCheck M = true := by decide

def entryConfig : BlockConfig := ⟨${q},false,[],[Sym.zero,${sym(start.a)}]⟩

theorem entry : run M ${start.steps} primBlank = some entryConfig.render := by
  have h := (macroRun_sound M ${start.steps} 0 ${pos} Sym.zero [] [] ${entry} (by decide)).2
  have hb : render 0 ${pos} Sym.zero [] [] = primBlank := by
    simp [render,Sym.zero,leftRay,rightRay,blank_cons,primBlank]
  rw [hb] at h
  exact h

theorem entry_ok : C.Invariant entryConfig := by
  refine ⟨0,${sid},rfl,?_,?_⟩
  · refine ⟨0,rfl,?_⟩
    decide
  · decide

theorem never (m : BB6Coverage.Machine) (hm : BB6Coverage.compatible table m) :
    BB6Coverage.NeverHalts m :=
  transfer_never M m hm (C.forever_from_entry M zeroL zeroR rows_ok entryConfig entry_ok ${start.steps} entry)

#print axioms never
end ${ns}
`};
}
const cases=[["1RB0LE1RC0LA0RD1LB1LB0RF1RB0LB1RA---",6,1],["1RB0LE1RC0LA0RD1LB1LB1RE1RF0LC0RA---",9,0]];
for(const a of cases){const o=emit(...a);fs.writeFileSync(`Raw30OneLBZeroLAMacro${a[1]}.lean`,o.code);console.log(a[1],o.count,o.rows)}
