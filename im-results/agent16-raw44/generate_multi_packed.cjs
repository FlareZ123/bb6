// Deterministic replay and sharded Lean source generation for exact counter candidates.
function generateMulti(id){
 const M={594:"1RB0RF_1RC0LB_0RD1RE_1LD1LB_---0RF_0LB1RA",601:"1RB1LC_1RC0LB_0RD1RE_1LD1LB_---0RF_0LB1RA",647:"1RB0RF_1RC0LB_0RD1RE_1LD1LB_---1LF_0LB1RA"};
 const entries={594:42703,601:48349,647:46231},expected={594:{dec:[780,36,28,28,9284],zero:[780,36,0,28,9256],reset:[780,36,0,26,9296]},601:{dec:[900,36,28,28,10416],zero:[900,36,0,28,10388],reset:[900,36,0,30,10438]},647:{dec:[840,40,32,32,10076],zero:[840,40,0,32,10044],reset:[840,40,0,28,10084]}};
 const P="00111",Q="000111",D="00000111",E="000000111",A=D+D+P+Q+Q+P,pre="111111"+P.repeat(2),mid=A+Q,end="111";
 const assert=(ok,msg)=>{if(!ok)throw Error(msg)},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const table=M[id].replaceAll("_","").match(/.{3}/g).map(t=>t==="---"?null:[t[0],t[1]==="R",t.charCodeAt(2)-65]);
 function step(c){const [q,l,r]=c;if(l.startsWith("L"))return null;let mv=table[2*q+(l[0]==="1"?1:0)];if(!mv)return null;let [w,d,n]=mv;if(d&&r.startsWith("R"))return null;return d?[n,(r[0]||"0")+w+l.slice(1),r.slice(1)]:[n,l.slice(1),w+r]}
 const push=(w,s)=>[s+w[0],...w.slice(1)];
 const pop=w=>w[0].length?[w[0][0],[w[0].slice(1),...w.slice(1)]]:w.length===1?["0",w]:null;
 function primitive(z){let [q,l,r]=z,pl=pop(l);if(!pl)return null;let [a,L]=pl,mv=table[2*q+(a==="1"?1:0)];if(!mv)return null;let [w,d,next]=mv;if(d){let pr=pop(r);if(!pr)return null;let [b,R]=pr;return [next,push(L,b+w),R]}return [next,L,push(r,w)]}
 const cache=new Map;
 function local(q,lp,rp,B,side){let key=JSON.stringify([q,lp,rp,B,side]);if(cache.has(key))return cache.get(key);let c=[q,lp+(side==="L"?B:"")+"L",rp+(side==="R"?B:"")+"R"];let res=null;for(let k=1;k<=2000;k++){c=step(c);if(!c)break;let [s,l,r]=c;if(s!==q)continue;if(side==="R"&&r===rp+"R"&&l.startsWith(lp)&&l.length>lp.length+1){res=[k,l.slice(lp.length,-1)];break}if(side==="L"&&l===lp+"L"&&r.startsWith(rp)&&r.length>rp.length+1){res=[k,r.slice(rp.length,-1)];break}}cache.set(key,res);return res}
 function sweep(z){let [q,l,r]=z;for(let side of ["R","L"]){let w=side==="R"?r:l,other=side==="R"?l:r;if(w.length<3)continue;let [p,[v,B],...tail]=w;for(let j=0;j<=other[0].length;j++){let o=other[0].slice(0,j),ot=[other[0].slice(j),...other.slice(1)];let res=side==="R"?local(q,o,p,B,"R"):local(q,p,o,B,"L");if(!res)continue;let [k,O]=res;return side==="R"?{out:[q,[o,[v,O],...ot],push(tail,p)],op:["right",o,p,B,O,ot,tail,v,k]}:{out:[q,push(tail,p),[o,[v,O],...ot]],op:["left",p,o,B,O,tail,ot,v,k]}}}return null}
 function norm(w){if(w.length===1)return w;let [p,[v,B],...tail]=w,move="";while(p.length&&B.length&&p.at(-1)===B.at(-1)){let x=p.at(-1);p=p.slice(0,-1);B=x+B.slice(0,-1);move=x+move}return [p,[v,B],...norm(push(tail,move))]}
 function family(typ){if(typ==="dec")return [[pre,[0,P],mid,[1,Q],P,[2,P],D+P,[3,P],end],[pre+P.repeat(10),[0,P],mid+Q.repeat(2),[1,Q],"",[2,P],D+P.repeat(4),[3,P],end]];if(typ==="zero")return [[pre,[0,P],mid,[1,Q],D+P,[3,P],end],[pre+P.repeat(10),[0,P],mid+Q,[1,Q],E+P.repeat(4),[3,P],end]];return [[pre,[0,P],mid,[1,Q],E+P,[3,P],end],[pre+P.repeat(10),[0,P],mid+Q.repeat(2),[1,Q],P,[3,P],D+P.repeat(3)+end]]}
 const F=[pre,[0,P],mid,[1,Q],"",[2,P],D+P,[3,P],end],G=[pre,[0,P],mid,[1,Q],E+P,[3,P],end];
 const bindings={
  dec:{input:[[0,0],[1,0],[2,1],[3,0]],output:[[0,10],[1,2],[2,0],[3,3]]},
  zero:{input:[[0,0],[1,0],["c",0],[3,0]],output:[[0,10],[1,1],["c",0],[3,3]]},
  reset:{input:[[0,0],[1,0],["c",0],[3,0]],output:[[0,10],[1,2],[3,1],["c",2]]}
 };
 function subst(w,s){if(w.length===1)return w;let [p,[v,B],...tail]=w,[u,k]=s[v]||s[3],t=subst(tail,s);return u==="c"?push(t,p+B.repeat(k)):[p+B.repeat(k),[u,B],...t]}
 function search(typ){let [w,goal]=family(typ),z=[1,[""],w],init=z,last=null,stages=0,segments=[],pending=0,total=[0,0,0,0,0];function flush(){if(pending){segments.push({op:["steps",pending],out:z,c:[0,0,0,0,pending]});total[4]+=pending;pending=0}}
 for(let k=0;k<100000;k++){if(k&&z[0]===1&&eq(z[1],[""])&&!eq(last,z)){stages++;last=z;if(eq(norm(z[2]),norm(goal))){flush();assert(stages===60,"stage count");assert(eq(total,expected[id][typ]),"clock mismatch");return {init,goal:[1,[""],goal],segments,total,stages,iterations:k}}if(stages>60)throw Error("stage mismatch")}
 let r=(z[1].length>1&&z[1][0].length<30||z[2].length>1&&z[2][0].length<30)?sweep(z):null;
 if(r){flush();z=r.out;let c=[0,0,0,0,0];c[r.op[7]]=r.op[8];total[r.op[7]]+=r.op[8];segments.push({op:r.op,out:z,c});continue}
 z=primitive(z);assert(z,"opaque primitive");pending++;if(pending===64)flush();
 }throw Error("search bound")}
 const ns=`BB6Coverage.Agent16.Raw44Multi${id}Packed`,prefix=`Raw44Multi${id}Packed`;
 const hdr=imports=>imports.map(x=>"import "+x).join("\n")+`\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nnamespace ${ns}\nopen BB6Coverage Agent31Pump Auto Multi\n`,endNS=`\nend ${ns}\n`;
 const b=s=>`(b ${JSON.stringify(s)})`;
 function lw(w){if(w.length===1)return `(.lit ${b(w[0])})`;let [p,[v,B],...t]=w;return `(.periodic ${b(p)} ${b(B)} ${v} ${lw(t)})`}
 const lz=z=>`⟨${z[0]},${lw(z[1])},${lw(z[2])}⟩`;
 const lraw=z=>`⟨${z[0]},${b(z[1])},${b(z[2])}⟩`;
 const lop=o=>o[0]==="steps"?`.steps ${o[1]}`:`.${o[0]} ${b(o[1])} ${b(o[2])} ${b(o[3])} ${b(o[4])} ${lw(o[5])} ${lw(o[6])} ${o[7]} ${o[8]}`;
 const join=(xs,op)=>xs.length===1?xs[0]:`(${op} ${join(xs.slice(0,Math.floor(xs.length/2)),op)} ${join(xs.slice(Math.floor(xs.length/2)),op)})`;
 const cost=(c,e="e")=>`clock ${c.join(" ")} ${e}`;
 const cap=s=>s[0].toUpperCase()+s.slice(1);
 let files={},summary=[],caseFinals=[];
 let common=hdr(["Agent16MultiSubst","Agent16CounterInvariant"])+`\ndef b (s : String) : List Bool := s.toList.map (· == '1')\ndef table : PartialMachine := fun s => match s.1.val,s.2 with\n`+table.map((t,i)=>t?`  | ${Math.floor(i/2)},${!!(i%2)} => some (some ⟨${t[0]==="1"},${t[1]},${t[2]}⟩)\n`:"").join("")+`  | _,_ => none\n\ndef env (n k m r : Nat) : Nat → Nat\n  | 0 => n\n  | 1 => k\n  | 2 => m\n  | _ => r\n\ndef fWord : W := ${lw(F)}\ndef gWord : W := ${lw(G)}\ndef F (n k m r : Nat) : Z0 := ⟨1,[],fWord.eval (env n k m r)⟩\ndef G (n k r : Nat) : Z0 := ⟨1,[],gWord.eval (env n k 0 r)⟩\n`;
 const args={dec:"n k m r",zero:"n k r",reset:"n k r"};
 const envs={dec:{in:"env n k (m+1) r",out:"env (n+10) (k+2) m (r+3)"},zero:{in:"env n k 0 r",out:"env (n+10) (k+1) 0 (r+3)"},reset:{in:"env n k 0 r",out:"env (n+10) (k+2) (r+1) 2"}};
 for(let typ of ["dec","zero","reset"]){let f=bindings[typ],inp=typ==="reset"?G:F,out=typ==="zero"?G:F,[w,goal]=family(typ);assert(eq(norm(subst(inp,f.input)),norm(w)),"input subst");assert(eq(norm(subst(out,f.output)),norm(goal)),"output subst");
  for(let dir of ["input","output"]){let key=typ+(dir==="input"?"In":"Out"),map=f[dir];common+=`\ndef ${key} : Nat → Binding\n`+map.map(([v,k],j)=>`  | ${j===3?"_":j} => ${v==="c"?`.constant ${k}`:`.variable ${v} ${k}`}`).join("\n")+"\n";
  common+=`\ntheorem ${key}_env (${args[typ]} : Nat) :\n    (fun v => (${key} v).eval (${typ==="dec"?"env n k m r":"env n k 0 r"})) = ${envs[typ][dir==="input"?"in":"out"]} := by\n  funext v\n  rcases v with _ | v\n  · simp [${key},Binding.eval,env] <;> omega\n  rcases v with _ | v\n  · simp [${key},Binding.eval,env] <;> omega\n  rcases v with _ | v\n  · simp [${key},Binding.eval,env] <;> omega\n  · simp [${key},Binding.eval,env] <;> omega\n`;
  }
 }
 files[prefix+"Common.lean"]=common+endNS;
 for(let typ of ["dec","zero","reset"]){
  const r=search(typ),seg=r.segments,modBase=prefix+cap(typ)+"Base",cn=i=>`${typ}Z${i}`,opn=i=>`${typ}Op${i}`;
  let base=hdr([prefix+"Common"])+`\ndef ${cn(0)} : MZ := ${lz(r.init)}\ndef ${typ}Goal : MZ := ${lz(r.goal)}\n`;
  for(let i=16;i<seg.length;i+=16)base+=`def ${cn(i)} : MZ := ${lz(seg[i-1].out)}\n`;
  base+=`def ${cn(seg.length)} : MZ := ${lz(seg.at(-1).out)}\n`;files[modBase+".lean"]=base+endNS;
  let parts=[];
  for(let i=0;i<seg.length;i+=16){let group=seg.slice(i,i+16),mod=prefix+cap(typ)+"Part"+i,s=hdr([modBase]),hs=[],sum=[0,0,0,0,0];
   for(let j=0;j<group.length;j++){let k=i+j,{op,out,c}=group[j];if(j+1<group.length)s+=`def ${cn(k+1)} : MZ := ${lz(out)}\n`;
    s+=`\ndef ${opn(k)} : MAction := ${lop(op)}\ntheorem ${typ}H${k} : ${opn(k)}.exec table ${cn(k)} = some ${cn(k+1)} := by decide +kernel\n`;
    s+=`theorem ${typ}R${k} (e : Nat → Nat) : run0 table (${cost(c)}) (${cn(k)}.eval e) = some (${cn(k+1)}.eval e) := by\n  simpa only [${opn(k)},MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table ${opn(k)} ${typ}H${k} e\n`;sum=sum.map((x,j)=>x+c[j]);hs.push(`(${typ}R${k} e)`);
   }
   s+=`\ntheorem ${typ}Part${i} (e : Nat → Nat) : run0 table (${cost(sum)}) (${cn(i)}.eval e) = some (${cn(i+group.length)}.eval e) :=\n  ${join(hs,"clockJoin")}\n`;files[mod+".lean"]=s+endNS;parts.push({mod,name:`(${typ}Part${i} e)`})
  }
  const mod=prefix+cap(typ)+"Final";let final=hdr(parts.map(x=>x.mod))+`\ntheorem ${typ}Transfer (e : Nat → Nat) : run0 table (${cost(r.total)}) (${cn(0)}.eval e) = some (${typ}Goal.eval e) := by\n  have h : run0 table (${cost(r.total)}) (${cn(0)}.eval e) = some (${cn(seg.length)}.eval e) :=\n    ${join(parts.map(x=>x.name),"clockJoin")}\n  have hn := same ${cn(seg.length)}.r ${typ}Goal.r (by decide +kernel) e\n  change run0 table (${cost(r.total)}) (${cn(0)}.eval e) = some ⟨1,[],${cn(seg.length)}.r.eval e⟩ at h\n  rw [hn] at h\n  exact h\n`;
  const startW=typ==="reset"?"gWord":"fWord",goalW=typ==="zero"?"gWord":"fWord";
  const fs={dec:"F n k (m+1) r",zero:"F n k 0 r",reset:"G n k r"},fg={dec:"F (n+10) (k+2) m (r+3)",zero:"G (n+10) (k+1) (r+3)",reset:"F (n+10) (k+2) (r+1) 2"};
  final+=`\ntheorem ${typ} (${args[typ]} : Nat) : ∃ s, 0 < s ∧ run0 table s (${fs[typ]}) = some (${fg[typ]}) := by\n  let e := ${typ==="dec"?"env n k m r":"env n k 0 r"}\n  have h := ${typ}Transfer e\n  have hi := subst_eq ${startW} ${cn(0)}.r ${typ}In (by decide +kernel) e\n  have ho := subst_eq ${goalW} ${typ}Goal.r ${typ}Out (by decide +kernel) e\n  rw [${typ}In_env ${args[typ]}] at hi\n  rw [${typ}Out_env ${args[typ]}] at ho\n  change run0 table (${cost(r.total)}) ⟨1,[],${cn(0)}.r.eval e⟩ = some ⟨1,[],${typ}Goal.r.eval e⟩ at h\n  rw [← hi,← ho] at h\n  refine ⟨${cost(r.total)},by unfold clock; omega,?_⟩\n  exact h\n`;
  files[mod+".lean"]=final+endNS;caseFinals.push(mod);summary.push({typ,segments:seg.length,parts:parts.length,clock:r.total,stages:r.stages,iterations:r.iterations})
 }
 let c=[0,"",""],en=[],N=entries[id];for(let i=0;i<N;i+=100){let k=Math.min(100,N-i);for(let j=0;j<k;j++){c=step(c);assert(c,"entry hole")}en.push({k,c})}
 const rawF="111111"+P.repeat(28)+A+Q.repeat(3)+P.repeat(10)+D+P.repeat(3)+"111";assert(eq(c,[1,"",rawF]),"entry state");
 let ebase=hdr([prefix+"Common"])+`def ez0 : Z0 := ⟨0,[],[]⟩\n`;for(let i=16;i<en.length;i+=16)ebase+=`def ez${i} : Z0 := ${lraw(en[i-1].c)}\n`;ebase+=`def ez${en.length} : Z0 := ${lraw(en.at(-1).c)}\n`;files[prefix+"EntryBase.lean"]=ebase+endNS;
 let ep=[];for(let i=0;i<en.length;i+=16){let group=en.slice(i,i+16),mod=prefix+"EntryPart"+i,s=hdr([prefix+"EntryBase"]),hs=[],total=0;for(let j=0;j<group.length;j++){let k=i+j,{k:steps,c}=group[j];if(j+1<group.length)s+=`def ez${k+1} : Z0 := ${lraw(c)}\n`;s+=`theorem eh${k} : run0 table ${steps} ez${k} = some ez${k+1} := by decide +kernel\n`;hs.push(`eh${k}`);total+=steps}s+=`\ntheorem entryPart${i} : run0 table ${total} ez${i} = some ez${i+group.length} :=\n  ${join(hs,"join0")}\n`;files[mod+".lean"]=s+endNS;ep.push({mod,name:`entryPart${i}`})}
 let final=hdr([...caseFinals,...ep.map(x=>x.mod)])+`\ntheorem entry : run0 table ${N} ⟨0,[],[]⟩ = some (F 26 2 10 2) := by\n  have h : run0 table ${N} ez0 = some ez${en.length} := ${join(ep.map(x=>x.name),"join0")}\n  have he : ez${en.length} = F 26 2 10 2 := by decide +kernel\n  rw [he] at h\n  exact h\n\ntheorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=\n  BB6Coverage.Agent16.CounterInvariant.never table F G ${N} 26 2 10 2 entry dec zero reset m hm\n\n#print axioms never\n`;
 files[prefix+"Final.lean"]=final+endNS;
 return {files,summary:{id,cases:summary,entry:N,entryParts:ep.length,files:Object.keys(files).length,bytes:Object.values(files).reduce((a,b)=>a+b.length,0)}}
}
if(require.main===module){const fs=require("node:fs"),path=require("node:path"),dir=process.argv[2]||__dirname;fs.mkdirSync(dir,{recursive:true});for(const id of (process.argv.slice(3).length?process.argv.slice(3).map(Number):[594,601,647])){const r=generateMulti(id);for(const [name,content] of Object.entries(r.files))fs.writeFileSync(path.join(dir,name),content);console.log(JSON.stringify(r.summary));}}
module.exports={generateMulti};
