// Emit direct original-zipper Lean source from the frozen symbolic witness.
// Only the existing SweepPumping theorems, literal kernel reductions and
// list-word rotation induction are used. No native_decide or trusted oracle.
const PREFIX="Raw55LF1LB156",NS="BB6.Agent9Raw55LF1LB156";
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const sym=x=>typeof x==="object";
const bool=x=>x?"true":"false";
const lit=a=>"["+a.map(bool).join(",")+"]";
function constant(a){
 if(!a.length)return "([] : List Bool)";
 let parts=[],buf=[];
 const flush=()=>{if(buf.length){parts.push(lit(buf));buf=[]}};
 for(let i=0;i<a.length;){
  let best=null;
  for(let p=1;p<=Math.min(16,a.length-i);p++){
   let n=1;while(i+(n+1)*p<=a.length&&a.slice(i+n*p,i+(n+1)*p).every((x,j)=>x===a[i+j]))n++;
   let saving=(n-1)*p*5-12;if(n>=2&&saving>0&&(!best||saving>best.saving))best={p,n,saving};
  }
  if(best){flush();parts.push("rep "+lit(a.slice(i,i+best.p))+" "+best.n);i+=best.p*best.n}
  else buf.push(a[i++]);
 }
 flush();return parts.length===1?parts[0]:"("+parts.join(" ++ ")+")";
}
function word(a,n="n"){
 let parts=[],buf=[];
 const flush=()=>{if(buf.length){parts.push(constant(buf));buf=[]}};
 for(let x of a){if(sym(x)){flush();parts.push("rep ("+constant(x.block)+") "+n)}else buf.push(x)}
 flush();if(!parts.length)return "([] : List Bool)";
 return parts.length===1?parts[0]:"("+parts.join(" ++ ")+")";
}
const zexpr=(z,n="n")=>"⟨"+z.q+", "+word(z.L,n)+", "+word(z.R,n)+"⟩";
const cfg=(name,z)=>"def "+name+" (n : Nat) : Z0 := "+zexpr(z)+"\n";
const header=(imports,ns=NS)=>imports.map(x=>"import "+x).join("\n")+"\n\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nnamespace "+ns+"\nopen BB6Coverage BB6Coverage.Agent31Pump\n";
const foot=ns=>"end "+ns+"\n";
function sumJoin(items,n="n"){
 if(items.length===1)return items[0];
 let j=Math.floor(items.length/2),x=sumJoin(items.slice(0,j),n),y=sumJoin(items.slice(j),n);
 return {a:x.a+y.a,b:x.b+y.b,t:"(joinAffine "+n+" "+x.a+" "+x.b+" "+y.a+" "+y.b+" "+x.t+" "+y.t+")"};
}
function joinEntry(items){if(items.length===1)return items[0];let j=Math.floor(items.length/2);return "(join0 "+joinEntry(items.slice(0,j))+" "+joinEntry(items.slice(j))+")"}
const table=`def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true  => some (some ⟨false,true,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true  => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true  => some (some ⟨true,true,0⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true  => some (some ⟨false,true,4⟩)
  | 4,true  => some (some ⟨true,false,5⟩)
  | 5,false => some (some ⟨true,false,1⟩)
  | 5,true  => some (some ⟨true,true,0⟩)
  | _,_ => none

def cost (a b n : Nat) : Nat := a+b*n

theorem joinAffine (n a b c d : Nat) {x y z : Z0}
    (h : run0 table (cost a b n) x = some y)
    (g : run0 table (cost c d n) y = some z) :
    run0 table (cost (a+c) (b+d) n) x = some z := by
  unfold cost at *
  rw [Nat.add_mul]
  rw [show a+c+(b*n+d*n) = (a+b*n)+(c+d*n) by omega]
  exact join0 h g

theorem rep_rotateWord (X Y : List Bool) (n : Nat) :
    rep (X++Y) n ++ X = X ++ rep (Y++X) n := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    calc
      rep (X++Y) (n+1) ++ X = (X++Y) ++ (rep (X++Y) n ++ X) := by
        simp only [rep,List.append_assoc]
      _ = (X++Y) ++ (X++rep (Y++X) n) := by rw [ih]
      _ = X++rep (Y++X) (n+1) := by simp only [rep,List.append_assoc]

theorem rotateWord (pre suf X Y : List Bool) (n : Nat) :
    pre ++ rep (X++Y) n ++ X ++ suf =
      pre ++ X ++ rep (Y++X) n ++ suf := by
  simpa only [List.append_assoc] using
    congrArg (fun w : List Bool => pre ++ w ++ suf) (rep_rotateWord X Y n)

theorem rotL (q : Fin 6) (other pre suf X Y : List Bool) (n : Nat) :
    (⟨q,pre++rep (X++Y) n++X++suf,other⟩ : Z0) =
      ⟨q,pre++X++rep (Y++X) n++suf,other⟩ := by
  rw [rotateWord pre suf X Y n]

theorem rotR (q : Fin 6) (other pre suf X Y : List Bool) (n : Nat) :
    (⟨q,other,pre++rep (X++Y) n++X++suf⟩ : Z0) =
      ⟨q,other,pre++X++rep (Y++X) n++suf⟩ := by
  rw [rotateWord pre suf X Y n]

theorem zeroRun {a b : Z0} (h : a=b) :
    run0 table 0 a = some b := by rw [h]; rfl
`;
function emitBase(z,raw){
 let s=header(["SweepPumping"])+table+"\n";
 s+=cfg("family",z.states[0]);
 for(let i=0;i<z.caps.length;i++){
  let c=z.caps[i],lp=c.side?c.F:c.P,rp=c.side?c.P:c.F,I=constant(c.I),O=constant(c.O);
  let l=constant(lp),r=constant(rp),preL=c.side?l+"++L":l+"++"+I+"++L",preR=c.side?r+"++"+I+"++R":r+"++R",outL=c.side?l+"++"+O+"++L":l+"++L",outR=c.side?r+"++R":r+"++"+O+"++R";
  s+="\ntheorem cap"+i+" (L R : List Bool) :\n  run0 table "+c.cost+" ⟨"+c.q+", "+preL+", "+preR+"⟩ =\n    some ⟨"+c.q+", "+outL+", "+outR+"⟩ := by rfl\n";
  s+="\ntheorem pump"+i+" (n : Nat) (L R : List Bool) :\n  run0 table (cost 0 "+c.cost+" n) ⟨"+c.q+", "+(c.side?l+"++L":l+"++rep ("+I+") n++L")+", "+(c.side?r+"++rep ("+I+") n++R":r+"++R")+"⟩ =\n    some ⟨"+c.q+", "+(c.side?l+"++rep ("+O+") n++L":l+"++L")+", "+(c.side?r+"++R":r+"++rep ("+O+") n++R")+"⟩ := by\n  simpa only [cost,Nat.zero_add] using!\n    (sweep"+(c.side?"R":"L")+" table "+c.q+" ("+l+") ("+r+") ("+I+") ("+O+") "+c.cost+" cap"+i+" n L R)\n";
 }
 let q=0,L=[],R=[],i=0,steps=0,names=[];
 s+="\ndef entry0 : Z0 := ⟨0,[],[]⟩\n";
 while(steps<19533){
  let count=Math.min(384,19533-steps);
  for(let j=0;j<count;j++)q=raw.step(q,L,R);
  i++;steps+=count;s+="def entry"+i+" : Z0 := "+zexpr({q,L,R})+"\n";
  s+="theorem entryStep"+i+" : run0 table "+count+" entry"+(i-1)+" = some entry"+i+" := by rfl\n";
  names.push("entryStep"+i);
 }
 s+="\ntheorem entry : run0 table 19533 ⟨0,[],[]⟩ = some (family 0) := by\n  exact "+joinEntry(names)+"\n";
 return s+foot(NS);
}
function emitPart(z,start,end,part){
 let ns=NS+".P"+part,s=header([PREFIX+"Base"],ns)+"open "+NS+"\n";
 for(let i=start;i<=end;i++)s+=cfg("z"+i,z.states[i]);
 let items=[];
 for(let i=start;i<end;i++){
  let h=z.events[i],a=0,b=0,proof="",p=z.states[i];
  if(h.kind==="one"){a=h.cost;proof="  simp only [cost,Nat.zero_mul,Nat.add_zero]\n  rfl\n"}
  else if(h.kind==="pump"){
   let c=z.caps[h.cap];b=c.cost;
   let source=c.side?p.R:p.L,target=c.side?p.L:p.R;
   let st=source.slice(c.P.length+1),tt=target.slice(c.F.length);
   let L=c.side?tt:st,R=c.side?st:tt;
   proof="  simpa only [z"+i+",z"+(i+1)+",List.append_assoc] using!\n    (pump"+h.cap+" n ("+word(L)+") ("+word(R)+"))\n";
  }else{
   let a0=h.side?p.R:p.L,other=h.side?p.L:p.R,j=h.j,n=h.n??1,v=a0[j],X,Y,pre,suf;
   if(h.dir===1){X=v.block.slice(0,n);Y=v.block.slice(n);pre=a0.slice(0,j);suf=a0.slice(j+n+1)}
   else {X=v.block.slice(v.block.length-n);Y=v.block.slice(0,v.block.length-n);pre=a0.slice(0,j-n);suf=a0.slice(j+1)}
   let t="(rot"+(h.side?"R":"L")+" "+p.q+" ("+word(other)+") ("+word(pre)+") ("+word(suf)+") ("+constant(X)+") ("+constant(Y)+") n)";
   if(h.dir===-1)t+=".symm";
   proof="  simpa only [cost,Nat.zero_mul,Nat.add_zero,z"+i+",z"+(i+1)+",List.append_assoc] using!\n    (zeroRun "+t+")\n";
  }
  s+="\ntheorem h"+i+" (n : Nat) : run0 table (cost "+a+" "+b+" n) (z"+i+" n) = some (z"+(i+1)+" n) := by\n"+proof;
  items.push({a,b,t:"(h"+i+" n)"});
 }
 let j=sumJoin(items);
 s+="\ntheorem epochPart (n : Nat) : run0 table (cost "+j.a+" "+j.b+" n) (z"+start+" n) = some (z"+end+" n) := by\n  exact "+j.t+"\n";
 return {name:PREFIX+"Part"+part+".lean",text:s+foot(ns),a:j.a,b:j.b,t:"("+ns+".epochPart n)",start,end};
}
function generate(z,raw,chunk=128){
 if(z.status!=="done"||!z.normalized)throw Error("raw compile failed");
 let files={[PREFIX+"Base.lean"]:emitBase(z,raw)},parts=[];
 for(let i=0,j=0;i<z.events.length;i+=chunk,j++){
  let p=emitPart(z,i,Math.min(i+chunk,z.events.length),j);files[p.name]=p.text;parts.push(p);
 }
 let all=sumJoin(parts), last="P"+(parts.length-1)+".z"+z.events.length;
 let s=header(parts.map(p=>p.name.slice(0,-5)))+
   "\ntheorem endpoint (n : Nat) : "+last+" n = family (n+1) := by\n  simp only ["+last+", family, rep, List.append_assoc, List.nil_append]\n  rfl\n"+
   "\ntheorem growth (n : Nat) : run0 table (129982+119328*n) (family n) = some (family (n+1)) := by\n  have raw : run0 table (cost "+all.a+" "+all.b+" n) (P0.z0 n) = some ("+last+" n) := by\n    exact "+all.t+"\n  calc\n    run0 table (129982+119328*n) (family n) = some ("+last+" n) := raw\n    _ = some (family (n+1)) := congrArg some (endpoint n)\n"+
   "\ntheorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=\n  never_of_growth table family 19533 (fun n => 129982+119328*n) entry (by intro n; omega) growth m hm\n\n#print axioms never\n";
 files[PREFIX+"Epoch.lean"]=s+foot(NS);
 return {files,parts:parts.length,a:all.a,b:all.b};
}
if(typeof require!=="undefined"&&require.main===module){
 const fs=require("node:fs"),raw=require("./compile_lf1lb156_raw.js"),model=require("./verify_lf1lb156_epoch.js"),cert=require("./lf1lb156_epoch_certificate.json");
 const first=raw.compile(cert,model),z=raw.compile(cert,model,first.caps);
 const g=generate(z,raw);for(let [name,content] of Object.entries(g.files))fs.writeFileSync(name,content);
 console.log({parts:g.parts,a:g.a,b:g.b});
}
module.exports={generate};
