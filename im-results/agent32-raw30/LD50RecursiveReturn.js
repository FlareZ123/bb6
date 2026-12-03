function generate() {
const words={pWord:"1101100",qWord:"111000",aWord:"110111110000000",bWord:"000011011000",cWord:"1110110101011000",dWord:"00000011101110",eWord:"1110110110011101110",fWord:"00110110000000",gWord:"1110111000111011011",zWord:"0000000000001",jWord:"01110110110000001",wWord:"11011010",tail0:"101100111011010110000011011111011011"};
const {pWord:P,qWord:Q,aWord:A,bWord:B,cWord:C,dWord:D,eWord:E,fWord:F,gWord:G,zWord:Z,jWord:J,wWord:W}=words;
const fmt=s=>{const m=s.match(/^([01]*)([A-Z])?$/);if(!m)throw Error(s);return "("+[...m[1]].map(c=>c==="0"?"false":"true").concat(m[2]||"[]").join("::")+")";};
const lines=[];
const add=s=>lines.push(s);
let count=0,oracle={};
function ret(w) {
if(oracle[w])return oracle[w];
let out,cost,p;
if(w.startsWith("1")){out="0"+w.slice(1);cost="1";p="retOne "+fmt(w.slice(1));}
else if(w.startsWith("01")){out=w;cost="3";p="ret01 "+fmt(w.slice(2));}
else if(/^001[01]/.test(w)){out="011"+(w[3]==="0"?"1":"0")+w.slice(4);cost="7";p="ret001"+w[3]+" "+fmt(w.slice(4));}
else if(/^0000[01]/.test(w)){out="0011"+(w[4]==="0"?"1":"0")+w.slice(5);cost="11";p="ret0000"+w[4]+" "+fmt(w.slice(5));}
else if(w.startsWith("00011")){const a=ret(w.slice(5)),b=ret("0"+a.word),c=ret("00"+b.word);out="00"+c.word;cost=`8+(${a.cost})+(${b.cost})+(${c.cost})`;p=`retRec ${a.proof} ${b.proof} ${c.proof}`;}
else throw Error("opaque/hole "+w);
const name="r"+count++;add(`  have ${name} : Ret (${cost}) ${fmt(w)} ${fmt(out)} := ${p}`);return {word:out,cost,proof:name};
}
function assume(k,out) {oracle={["0".repeat(k)+"X"]:{word:"U",cost:"a",proof:"h0"},"0U":{word:"V",cost:"b",proof:"h1"},"00V":{word:out,cost:"c",proof:"h2"}};add("  obtain ⟨U,V,a,b,c,h0,h1,h2,ht⟩ := h");}
function h(name,k,inw,out,over,ak,ao) {count=0;oracle={};add(`theorem ${name} (X${ak!==undefined?" Y":""} : List Bool)${ak!==undefined?` (t : Nat) (h : H ${ak} t X ${fmt(ao)})`:""} : H ${k} (${ak!==undefined?"t+":""}${over}) ${fmt(inw)} ${fmt(out)} := by`);if(ak!==undefined)assume(ak,ao);const a=ret("0".repeat(k)+inw),b=ret("0"+a.word),c=ret("00"+b.word);if(c.word!==out)throw Error(name+" "+c.word+" != "+out);add(`  refine ⟨${fmt(a.word)},${fmt(b.word)},${a.cost},${b.cost},${c.cost},${a.proof},${b.proof},${c.proof},?_⟩\n  omega\n`);}
add(`import SweepPumping
import PackedZipper
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BB6.Agent32Raw30ZeroRELD50
open BB6Coverage BB6Coverage.Agent31Pump
def table : PartialMachine := fun s => match s.1.val,s.2 with
 | 0,false => some (some ⟨true,true,1⟩)
 | 0,true => some (some ⟨false,false,0⟩)
 | 1,false => some (some ⟨true,true,2⟩)
 | 1,true => some (some ⟨true,false,0⟩)
 | 2,false => some (some ⟨false,true,3⟩)
 | 2,true => some (some ⟨false,true,4⟩)
 | 3,false => some (some ⟨true,false,1⟩)
 | 3,true => some (some ⟨true,true,5⟩)
 | 4,false => some (some ⟨true,false,3⟩)
 | 4,true => some (some ⟨false,false,3⟩)
 | 5,true => some (some ⟨false,true,0⟩)
 | _,_ => none
def entry (w L : List Bool) : Z0 := ⟨0,w.headD false::L,w.tail⟩
def Ret (t : Nat) (w v : List Bool) : Prop :=
  ∀ L : List Bool, run0 table t (entry w L) = some ⟨0,L,v⟩`);
for(const [n,c,i,o] of [["retOne",1,"1","0"],["ret01",3,"01","01"],["ret0010",7,"0010","0111"],["ret0011",7,"0011","0110"],["ret00000",11,"00000","00111"],["ret00001",11,"00001","00110"]]) add(`theorem ${n} (X : List Bool) : Ret ${c} ${fmt(i+"X")} ${fmt(o+"X")} := by\n  intro L; rfl`);
add(`theorem retRec {a b c : Nat} {w u v z : List Bool}
    (h0 : Ret a w u) (h1 : Ret b (false::u) v)
    (h2 : Ret c (false::false::v) z) :
    Ret (8+a+b+c) (false::false::false::true::true::w) (false::false::z) := by
  intro L
  have hs : run0 table 5 (entry (false::false::false::true::true::w) L) =
      some (entry w (false::true::false::true::true::L)) := by cases w <;> rfl
  have h0' := h0 (false::true::false::true::true::L)
  have h1' := h1 (true::false::true::true::L)
  have he : run0 table 1 ⟨0,true::false::true::true::L,v⟩ =
      some ⟨0,false::true::true::L,false::v⟩ := by rfl
  have h2' := h2 (true::true::L)
  have hf : run0 table 2 ⟨0,true::true::L,z⟩ =
      some ⟨0,L,false::false::z⟩ := by rfl
  have e := join0 (join0 (join0 (join0 (join0 hs h0') h1') he) h2') hf
  rw [show 8+a+b+c = 5+a+b+1+c+2 by omega]
  exact e
def H (k t : Nat) (x y : List Bool) : Prop :=
  ∃ u v : List Bool, ∃ a b c : Nat,
    Ret a (List.replicate k false ++ x) u ∧ Ret b (false::u) v ∧
    Ret c (false::false::v) y ∧ a+b+c=t
theorem blankReturn {t : Nat} {w v : List Bool} (h : Ret t (false::w) v)
    (ht : 0<t) : run0 table t ⟨0,[],w⟩ = some ⟨0,[],v⟩ := by
  cases t with
  | zero => omega
  | succ t => exact h []
`);
h("hP",3,P+"X","00"+P+"Y",48,3,"00Y");h("hA",3,A+"X","00"+P+B+"X",107);h("hB",3,B+"X","00"+C+"X",53);h("hC",3,C+"X","00"+A+"Y",100,4,"00Y");h("hQ",4,Q+"X","00"+Q+"Y",48,4,"00Y");h("hD",4,D+"X","00"+E+"X",53);h("hE",4,E+"X","00"+Q+F+"Y",180,2,"0Y");h("hF",4,F+"X","00"+G+"X",121);h("hG",4,G+"X","00"+Q+D+"Y",168,1,"Y");h("hDeep1",2,Z+"X","0"+J+"X",53);h("hDeep2",1,J+"X",Z+W+"X",149);
count=0;oracle={};add(`theorem rootBlock (X Y : List Bool) (t : Nat) (h : H 3 t X (false::false::Y)) :
  run0 table (t+99) ⟨0,[],${fmt("00000000X")}⟩ = some ⟨0,[],${fmt("00000000Y")}⟩ := by`);assume(3,"00Y");let w="00000000X",parts=[];for(let i=0;i<4;i++){const a=ret("0"+w);parts.push(a);w=a.word;add(`  have s${i} := blankReturn ${a.proof} (by omega)`);}if(w!=="00000000Y")throw Error(w);add(`  rw [show t+99 = ${parts.map(x=>"("+x.cost+")").join("+")} by omega]\n  exact join0 (join0 (join0 s0 s1) s2) s3\n`);
for(const [name,word] of Object.entries(words))add(`def ${name} : List Bool := ${fmt(word)}`);
for(const [n,k,p] of [["P",3,"pWord"],["Q",4,"qWord"]])add(`theorem h${n}Rep (n t : Nat) (X Y : List Bool) (h : H ${k} t X (false::false::Y)) :
    H ${k} (t+48*n) (rep ${p} n ++ X) (false::false::(rep ${p} n ++ Y)) := by
  induction n with
  | zero => simpa only [rep,List.nil_append,Nat.mul_zero,Nat.add_zero] using h
  | succ n ih =>
    have e := h${n} (rep ${p} n ++ X) (rep ${p} n ++ Y) (t+48*n) ih
    rw [show t+48*(n+1)=t+48*n+48 by omega]
    simpa only [rep,${p},List.append_assoc,List.cons_append,List.nil_append] using e`);
add(`def frame (n : Nat) (X : List Bool) : Z0 := ⟨0,[],${fmt("00000000")} ++ (rep pWord n ++ X)⟩
theorem rep_push (p : List Bool) (n : Nat) (X : List Bool) :
    rep p n ++ (p ++ X) = rep p (n+1) ++ X := by
  rw [← List.append_assoc, rep_snoc]
  rfl
theorem frame_push (n : Nat) (X : List Bool) : frame n (pWord++X)=frame (n+1) X := by
  simp only [frame,rep_push]
theorem liftP (n t : Nat) (X Y : List Bool) (h : H 3 t X (false::false::Y)) :
    run0 table (t+48*n+99) (frame n X) = some (frame n Y) :=
  rootBlock (rep pWord n++X) (rep pWord n++Y) (t+48*n) (hPRep n t X Y h)
theorem phaseCycle (n t : Nat) (X Y : List Bool) (h : H 4 t X (false::false::Y)) :
    run0 table (t+653+144*n) (frame n (aWord++X)) = some (frame (n+1) (aWord++Y)) := by
  have a := liftP n 107 (aWord++X) (pWord++(bWord++X)) (hA X)
  rw [frame_push] at a
  have b := liftP (n+1) 53 (bWord++X) (cWord++X) (hB X)
  have c := liftP (n+1) (t+100) (cWord++X) (aWord++Y) (hC X Y t h)
  rw [show t+653+144*n = (107+48*n+99)+(53+48*(n+1)+99)+(t+100+48*(n+1)+99) by omega]
  exact join0 (join0 a b) c
def nest (n m : Nat) (X : List Bool) := frame n (aWord ++ (rep qWord m ++ X))
theorem nest_push (n m : Nat) (X : List Bool) : nest n m (qWord++X) = nest n (m+1) X := by
  simp only [nest,rep_push]
theorem liftQ (n m t : Nat) (X Y : List Bool) (h : H 4 t X (false::false::Y)) :
    run0 table (t+48*m+653+144*n) (nest n m X) = some (nest (n+1) m Y) :=
  phaseCycle n (t+48*m) (rep qWord m++X) (rep qWord m++Y) (hQRep m t X Y h)
def familyAt (n m : Nat) (T : List Bool) := nest n m (dWord++(zWord++T))
theorem epoch (n m : Nat) (T : List Bool) :
    run0 table (4296+576*n+192*m) (familyAt n m T) =
      some (familyAt (n+4) (m+2) (wWord++T)) := by
  have d := liftQ n m 53 (dWord++(zWord++T)) (eWord++(zWord++T)) (hD (zWord++T))
  have e := liftQ (n+1) m (53+180) (eWord++(zWord++T)) (qWord++(fWord++(jWord++T))) (hE (zWord++T) (jWord++T) 53 (hDeep1 T))
  rw [nest_push] at e
  have f := liftQ (n+2) (m+1) 121 (fWord++(jWord++T)) (gWord++(jWord++T)) (hF (jWord++T))
  have g := liftQ (n+3) (m+1) (149+168) (gWord++(jWord++T)) (qWord++(dWord++(zWord++(wWord++T)))) (hG (jWord++T) (zWord++(wWord++T)) 149 (hDeep2 T))
  rw [nest_push] at g
  rw [show 4296+576*n+192*m =
    (53+48*m+653+144*n)+((53+180)+48*m+653+144*(n+1))+
    (121+48*(m+1)+653+144*(n+2))+((149+168)+48*(m+1)+653+144*(n+3)) by omega]
  exact join0 (join0 (join0 d e) f) g
def family (k : Nat) := familyAt (13+4*k) (6+2*k) (rep wWord k++tail0)
theorem growth (k : Nat) : run0 table (12936+2688*k) (family k) = some (family (k+1)) := by
  have h := epoch (13+4*k) (6+2*k) (rep wWord k++tail0)
  rw [show 4296+576*(13+4*k)+192*(6+2*k)=12936+2688*k by omega,
      show 13+4*k+4=13+4*(k+1) by omega,
      show 6+2*k+2=6+2*(k+1) by omega] at h
  simpa only [family,rep,List.append_assoc] using h
open BB6Coverage.Agent13PackedZipper BB6Coverage.Agent50Zipper
theorem joinPAt (p : PartialMachine) (N n k : Nat) (a b c : P)
    (h : N=n+k) (f : runP p n a=some b) (g : runP p k b=some c) :
    runP p N a=some c := by rw [h]; exact @joinP p n k a b c f g
def encode0 (z : Z0) : P := ⟨z.q,pack z.l,pack z.r⟩
theorem encode0_run (p : PartialMachine) (n : Nat) (z : Z0) :
    (run0 p n z).map encode0 = runP p n (encode0 z) := by
  let x : Z := ⟨z.q,0,z.l,z.r⟩
  have hp := run_project p n x
  have h := encode_run p n x
  change (run0 p n (project x)).map encode0 = runP p n (encode x)
  rw [← hp]
  cases hx : zrun p n x with
  | none => simpa [hx,encode0,project,encode] using h
  | some a => simpa [hx,encode0,project,encode] using h
`);
const tbl="1RB0LA1RC1LA0RD0RE1LB1RF1LD0LD---0RA".match(/.../g);
function step(s){let [q,l,r]=s;const a=tbl[2*q+(l[0]==="1"?1:0)];if(a==="---")throw Error("hole");const [b,d,c]=a;let q2=c.charCodeAt(0)-65;return d==="R"?[q2,(r[0]||"0")+b+l.slice(1),r.slice(1)]:[q2,l.slice(1),b+r];}
const pack=s=>s.split("").reverse().reduce((a,b)=>a*2n+BigInt(b),0n);
const fp=s=>`(⟨${s[0]},${pack(s[1])},${pack(s[2])}⟩ : P)`;
let s=[0,"",""],proofs=[];for(let i=0;i<24056;){let begin=s,k=Math.min(250,24056-i),name="seed"+proofs.length;for(let j=0;j<k;j++)s=step(s);add(`theorem ${name} : runP table ${k} ${fp(begin)} = some ${fp(s)} := by decide`);proofs.push({n:k,e:name});i+=k;}
const target="00000000"+P.repeat(13)+A+Q.repeat(6)+D+Z+words.tail0;if(s[0]!==0||pack(s[1])!==0n||pack(s[2])!==pack(target))throw Error("seed mismatch "+JSON.stringify(s));
function join(a){if(a.length===1)return a[0];let k=Math.floor(a.length/2),x=join(a.slice(0,k)),y=join(a.slice(k));return {n:x.n+y.n,e:`(@joinPAt table ${x.n+y.n} ${x.n} ${y.n} _ _ _ (by decide) ${x.e} ${y.e})`};}
add(`theorem first : runP table 24056 startP = some (encode0 (family 0)) := by
  change runP table 24056 ${fp([0,"",""])} = some ${fp(s)}
  exact ${join(proofs).e}
theorem growthP (k : Nat) : runP table (12936+2688*k) (encode0 (family k)) =
    some (encode0 (family (k+1))) := by
  have h := encode0_run table (12936+2688*k) (family k)
  rw [growth k] at h
  exact h.symm
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  have arbitrary : ∀ k, ∃ t, k≤t ∧ runP table t startP = some (encode0 (family k)) := by
    intro k
    induction k with
    | zero => exact ⟨24056,by omega,first⟩
    | succ k ih =>
      obtain ⟨t,ht,hr⟩ := ih
      exact ⟨t+(12936+2688*k),by omega,joinP hr (growthP k)⟩
  intro n
  obtain ⟨t,ht,hr⟩ := arbitrary n
  have hz : (zrun table t BB6Coverage.Agent31Pump.start).map encode = some (encode0 (family n)) :=
    (encode_run table t BB6Coverage.Agent31Pump.start).trans hr
  cases h : zrun table t BB6Coverage.Agent31Pump.start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound table m hm t BB6Coverage.Agent31Pump.start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => change run m n (emptyAt 0) = none at he; simp [he] at H
    | some c => rfl
#print axioms epoch
#print axioms never
end BB6.Agent32Raw30ZeroRELD50
`);
return lines.join("\n");
}
require('fs').writeFileSync(process.argv[2], generate());
