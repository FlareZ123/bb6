import BinaryGrowthCore
import F02CorrelatedProof
namespace BB6.Agent10A01Gap
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump BB6.CorrelatedMacro BB6.TernaryCounter BB6.BinaryGrowth
set_option maxHeartbeats 0
set_option maxRecDepth 10000
inductive Variant where | p96 | p97
def parent : Variant → PartialMachine
  | .p96 => forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,1⟩, some ⟨true,true,2⟩, some ⟨false,true,1⟩, some ⟨false,true,3⟩, some ⟨false,true,5⟩, some ⟨true,false,4⟩, some ⟨false,false,3⟩, some ⟨false,false,0⟩, some ⟨false,false,3⟩, some ⟨true,true,1⟩, none])
  | .p97 => forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,1⟩, some ⟨true,true,2⟩, some ⟨false,true,1⟩, some ⟨false,true,3⟩, some ⟨false,true,0⟩, some ⟨true,false,4⟩, some ⟨false,false,5⟩, some ⟨false,false,0⟩, some ⟨false,false,3⟩, some ⟨true,false,4⟩, none])
def cfg (q : Fin 6) (L R : List Bool) : Z0 := ⟨q,R.headD false::L,R.tail⟩
def A := cfg 0
def scanQ : Variant → Fin 6
  | .p96 => 5
  | .p97 => 0
inductive Tok where | x | y
def inp : Tok → List Bool
  | .x => [false,false,true]
  | .y => [false,true,false,true]
def stk : Tok → List Bool
  | .x => [false,true,true]
  | .y => [false,true,false,true]
def out : Tok → List Bool
  | .x => [false,true,false]
  | .y => [true,false,true,false]
def itime : Tok → Nat
  | .x => 3
  | .y => 4
def ntime : Tok → Nat
  | .x => 9
  | .y => 14
def pref : List Tok → List Bool
  | [] => []
  | t::ts => inp t ++ pref ts
def emit : List Tok → List Bool
  | [] => []
  | t::ts => out t ++ emit ts
def pushed : List Tok → List Bool
  | [] => []
  | t::ts => pushed ts ++ stk t
theorem scan (v : Variant) (q : Bool) (t : Tok) (L R : List Bool) :
    run0 (parent v) (itime t) (cfg (if q then 0 else scanQ v) L (inp t++R)) =
      some (cfg (scanQ v) (stk t++L) R) := by
  cases v <;> cases q <;> cases t <;> rfl
theorem turn3 (v : Variant) (q : Bool) (L R : List Bool) :
    run0 (parent v) 6 (cfg (if q then 0 else scanQ v) L ([false,false,false,true]++R)) =
      some (cfg 3 L ([true,false,true,false]++R)) := by cases v <;> cases q <;> rfl
theorem turn12 (v : Variant) (q : Bool) (L R : List Bool) :
    run0 (parent v) 8 (cfg (if q then 0 else scanQ v) L ([false,true,false,false,true]++R)) =
      some (cfg 4 L ([true,true,false,true,false]++R)) := by cases v <;> cases q <;> rfl
theorem turnEnd (v : Variant) (q : Bool) (L R : List Bool) :
    run0 (parent v) 5 (cfg (if q then 0 else scanQ v) L ([false,false,false,false]++R)) =
      some (A (true::L) ([true,false,true]++R)) := by cases v <;> cases q <;> rfl
theorem turnOne (v : Variant) (q : Bool) (L R : List Bool) :
    run0 (parent v) 6 (cfg (if q then 0 else scanQ v) L ([false,true,false,false,false,false]++R)) =
      some (A (false::true::L) ([true,false,true,false]++R)) := by cases v <;> cases q <;> rfl
theorem popOne (v : Variant) (L R : List Bool) :
    run0 (parent v) 5 (A (false::true::L) ([true,false,true]++R)) =
      some (A (true::L) ([true,false,true,true]++R)) := by cases v <;> rfl
def popQ : Tok → Fin 6
  | .x => 3
  | .y => 4
theorem popCarry (v : Variant) (q : Bool) (t : Tok) (L R : List Bool) :
    run0 (parent v) (itime t) (cfg (if q then 3 else 4) (stk t++L) (true::R)) =
      some (cfg (popQ t) L (true::(out t++R))) := by cases v <;> cases q <;> cases t <;> rfl
theorem popNormal (v : Variant) (t : Tok) (L R : List Bool) :
    run0 (parent v) (ntime t) (A (true::(stk t++L)) ([true,false,true]++R)) =
      some (A (true::L) ([true,false,true]++out t++R)) := by cases v <;> cases t <;> rfl
theorem baseCarry (v : Variant) (q : Bool) (R : List Bool) :
    run0 (parent v) 3 (cfg (if q then 3 else 4) [false,false,false] (true::R)) =
      some (A [] ([false,false,true,false]++R)) := by cases v <;> cases q <;> rfl
theorem baseNormal (v : Variant) (R : List Bool) :
    run0 (parent v) 9 (A [true,false,false] ([true,false,true]++R)) =
      some (A [] ([false,false,true,false,true,false]++R)) := by cases v <;> rfl

def stime : List Tok → Nat
  | [] => 0
  | t::ts => itime t + stime ts
def ptime : List Tok → Nat
  | [] => 0
  | t::ts => ntime t + ptime ts
theorem scanAll (v : Variant) (p : List Tok) (q : Bool) (L R : List Bool) :
    run0 (parent v) (stime p) (cfg (if q then 0 else scanQ v) L (pref p++R)) =
      some (cfg (if q && p.isEmpty then 0 else scanQ v) (pushed p++L) R) := by
  induction p generalizing q L with
  | nil => simp [stime,pref,pushed,run0]
  | cons t ts ih =>
    have h := scan v q t L (pref ts++R)
    have h' := ih false (stk t++L)
    have hh := join0 h h'
    simpa [stime,pref,pushed,List.append_assoc] using hh

def carryBool : Tok → Bool
  | .x => true
  | .y => false
theorem carryQ (t : Tok) : popQ t = (if carryBool t then 3 else 4) := by cases t <;> rfl
theorem popCarryAll (v : Variant) (p : List Tok) (q : Bool) (L R : List Bool) :
    ∃ b : Bool, run0 (parent v) (stime p) (cfg (if q then 3 else 4) (pushed p++L) (true::R)) =
      some (cfg (if b then 3 else 4) L (true::(emit p++R))) := by
  induction p generalizing q L R with
  | nil => exact ⟨q,rfl⟩
  | cons t ts ih =>
    obtain ⟨b,h⟩ := ih q (stk t++L) R
    have h' := popCarry v b t L (emit ts++R)
    have hh := join0 h h'
    refine ⟨carryBool t,?_⟩
    simpa [stime,pushed,emit,List.append_assoc,carryQ,Nat.add_comm (itime t) (stime ts)] using hh

theorem popNormalAll (v : Variant) (p : List Tok) (L R : List Bool) :
    run0 (parent v) (ptime p) (A (true::(pushed p++L)) ([true,false,true]++R)) =
      some (A (true::L) ([true,false,true]++emit p++R)) := by
  induction p generalizing L R with
  | nil => rfl
  | cons t ts ih =>
    have h := ih (stk t++L) R
    have h' := popNormal v t L (emit ts++R)
    have hh := join0 h h'
    simp only [ptime,Nat.add_comm (ntime t) (ptime ts)]
    simpa [pushed,emit,List.append_assoc] using hh

theorem shiftEmit (p : List Tok) : false::emit p = pref p++[false] := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    cases t <;> simp only [emit,pref,out,inp,List.cons_append,List.nil_append] <;> rw [ih]

theorem cfgRight (q : Fin 6) (L : List Bool) {R R' : List Bool} (h : StackEq R R') :
    ZEq (cfg q L R) (cfg q L R') := by
  exact ⟨rfl,by rw [cfg,cfg,stack_head h]; exact stack_refl _,stack_tail h⟩

theorem cfgLeft (q : Fin 6) (R : List Bool) {L L' : List Bool} (h : StackEq L L') :
    ZEq (cfg q L R) (cfg q L' R) := ⟨rfl,stack_cons _ h,stack_refl _⟩


def one : List Bool := [false,true]
def two : List Bool := [false,false,true]
def three : List Bool := [false,false,false,true]

theorem carryShift (p : List Tok) (R : List Bool) :
    [false,false,true,false]++emit p++R = two++pref p++false::R := by
  have h := congrArg (fun w : List Bool => two++w++R) (shiftEmit p)
  simpa [two,List.append_assoc,List.cons_append] using h

theorem normalShift (p : List Tok) (R : List Bool) :
    [false,false,true,false,true,false]++emit p++R = two++one++pref p++false::R := by
  have h := congrArg (fun w : List Bool => two++one++w++R) (shiftEmit p)
  simpa [two,one,List.append_assoc,List.cons_append] using h

theorem section3 (v : Variant) (p : List Tok) (R : List Bool) :
    Live (parent v) (A [] (pref p++three++R)) (A [] (two++pref p++two++false::R)) := by
  have h1 := scanAll v p true [false,false,false] (three++R)
  have h2 := turn3 v p.isEmpty (pushed p++[false,false,false]) R
  simp only [Bool.true_and] at h1
  obtain ⟨b,h3⟩ := popCarryAll v p true [false,false,false] ([false,true,false]++R)
  have h4 := baseCarry v b (emit p++([false,true,false]++R))
  have h12 := join0 h1 h2
  have h123 := join0 h12 h3
  have h := join0 h123 h4
  have hh : Live (parent v) (A [false,false,false] (pref p++three++R))
      (A [] (two++pref p++two++false::R)) := by
    apply live_exact _ (by omega : 0 < stime p+6+stime p+3)
    have he := carryShift p ([false,true,false]++R)
    simp only [List.append_assoc] at he
    rw [show two++pref p++two++false::R = two++(pref p++false::([false,true,false]++R)) by simp [two,List.append_assoc,List.cons_append], ← he]
    simpa [A,List.append_assoc] using h
  exact live_source _ hh (cfgLeft 0 _ (stack_symm (stack_blank 3)))

theorem section12 (v : Variant) (p : List Tok) (R : List Bool) :
    Live (parent v) (A [] (pref p++one++two++R)) (A [] (two++pref p++one++one++false::R)) := by
  have h1 := scanAll v p true [false,false,false] (one++two++R)
  have h2 := turn12 v p.isEmpty (pushed p++[false,false,false]) R
  simp only [Bool.true_and] at h1
  obtain ⟨b,h3⟩ := popCarryAll v p false [false,false,false] ([true,false,true,false]++R)
  have h4 := baseCarry v b (emit p++([true,false,true,false]++R))
  have h12 := join0 h1 h2
  have h123 := join0 h12 h3
  have h := join0 h123 h4
  have hh : Live (parent v) (A [false,false,false] (pref p++one++two++R))
      (A [] (two++pref p++one++one++false::R)) := by
    apply live_exact _ (by omega : 0 < stime p+8+stime p+3)
    have he := carryShift p ([true,false,true,false]++R)
    simp only [List.append_assoc] at he
    rw [show two++pref p++one++one++false::R = two++(pref p++false::([true,false,true,false]++R)) by simp [one,List.append_assoc,List.cons_append], ← he]
    simpa [A,List.append_assoc] using h
  exact live_source _ hh (cfgLeft 0 _ (stack_symm (stack_blank 3)))

theorem sectionEnd (v : Variant) (p : List Tok) :
    Live (parent v) (A [] (pref p)) (A [] (two++one++pref p)) := by
  have h1 := scanAll v p true [false,false] [false,false,false,false]
  have h2 := turnEnd v p.isEmpty (pushed p++[false,false]) []
  simp only [Bool.true_and] at h1
  have h3 := popNormalAll v p [false,false] []
  have h4 := baseNormal v (emit p++[])
  have h := join0 (join0 (join0 h1 h2) h3) h4
  have hh : Live (parent v) (A [false,false] (pref p++[false,false,false,false]))
      (A [] (two++one++pref p++[false])) := by
    apply live_exact _ (by omega : 0 < stime p+5+ptime p+9)
    have he := normalShift p []
    simp only [List.append_nil] at he
    rw [← he]
    simpa [A,List.append_assoc,List.append_nil] using h
  have hs : ZEq (A [false,false] (pref p++[false,false,false,false])) (A [] (pref p)) :=
    z_trans (cfgLeft 0 _ (stack_symm (stack_blank 2))) (cfgRight 0 _ (stack_symm (stack_pad _ 4)))
  have ht : ZEq (A [] (two++one++pref p++[false])) (A [] (two++one++pref p)) :=
    cfgRight 0 _ (stack_symm (stack_pad _ 1))
  exact live_target _ (live_source _ hh hs) ht

theorem sectionOne (v : Variant) (p : List Tok) :
    Live (parent v) (A [] (pref p++one)) (A [] (two++one++pref p++one)) := by
  have h1 := scanAll v p true [false,false] (one++[false,false,false,false])
  have h2 := turnOne v p.isEmpty (pushed p++[false,false]) []
  simp only [Bool.true_and] at h1
  have h3 := popOne v (pushed p++[false,false]) [false]
  have h4 := popNormalAll v p [false,false] [true,false]
  have h5 := baseNormal v (emit p++[true,false])
  have h := join0 (join0 (join0 (join0 h1 h2) h3) h4) h5
  have hh : Live (parent v) (A [false,false] (pref p++one++[false,false,false,false]))
      (A [] (two++one++pref p++one++[false])) := by
    apply live_exact _ (by omega : 0 < stime p+6+5+ptime p+9)
    have he := normalShift p [true,false]
    rw [show two++one++pref p++one++[false] = two++one++pref p++false::[true,false] by simp [one,List.append_assoc], ← he]
    simpa [A,one,List.append_assoc] using h
  have hs : ZEq (A [false,false] (pref p++one++[false,false,false,false])) (A [] (pref p++one)) :=
    z_trans (cfgLeft 0 _ (stack_symm (stack_blank 2))) (cfgRight 0 _ (stack_symm (stack_pad _ 4)))
  have ht : ZEq (A [] (two++one++pref p++one++[false])) (A [] (two++one++pref p++one)) :=
    cfgRight 0 _ (stack_symm (stack_pad _ 1))
  exact live_target _ (live_source _ hh hs) ht


def enc : List Bool → List Bool
  | [] => []
  | false::bs => one++enc bs
  | true::bs => two++enc bs
def tokBits : List Tok → List Bool
  | [] => []
  | .x::p => true::tokBits p
  | .y::p => false::false::tokBits p

theorem encAppend (a b : List Bool) : enc (a++b) = enc a++enc b := by
  induction a with
  | nil => rfl
  | cons d a ih => cases d <;> simp [enc,ih,List.append_assoc]

theorem prefEnc (p : List Tok) : pref p = enc (tokBits p) := by
  induction p with
  | nil => rfl
  | cons t p ih => cases t <;> simp [pref,tokBits,inp,enc,one,two,ih,List.cons_append]

theorem prefAppend (p r : List Tok) : pref (p++r) = pref p++pref r := by
  induction p with
  | nil => rfl
  | cons t p ih => simp [pref,ih,List.append_assoc]

inductive Good : List Bool → Prop where
  | clean (bs : List Bool) : Good (enc bs)
  | carry (p : List Tok) (bs : List Bool) : Good (pref p++three++enc bs)

theorem cleanPref (p : List Tok) (bs : List Bool) : Good (pref p++enc bs) := by
  rw [prefEnc,← encAppend]
  exact Good.clean _

theorem incGood (p : List Tok) (bs : List Bool) :
    ∃ w, Good w ∧ StackEq (pref p++false::enc bs) w := by
  cases bs with
  | nil => exact ⟨pref p,by simpa [enc] using cleanPref p [],stack_symm (stack_pad _ 1)⟩
  | cons b bs =>
    cases b with
    | false =>
      exact ⟨pref p++enc (true::bs),cleanPref p _,stack_refl _⟩
    | true =>
      exact ⟨pref p++three++enc bs,Good.carry p bs,by simpa [enc,two,three,List.append_assoc] using stack_refl (pref p++three++enc bs)⟩

theorem progress3 (v : Variant) (p : List Tok) (bs : List Bool) :
    ∃ w, Good w ∧ Live (parent v) (A [] (pref p++three++enc bs)) (A [] w) := by
  have h := section3 v p (enc bs)
  obtain ⟨w,hw,he⟩ := incGood (.x::(p++[.x])) bs
  refine ⟨w,hw,live_target _ h (cfgRight 0 [] ?_)⟩
  simpa [pref,prefAppend,inp,two,List.append_assoc] using he

theorem progress12 (v : Variant) (p : List Tok) (bs : List Bool) :
    ∃ w, Good w ∧ Live (parent v) (A [] (pref p++one++two++enc bs)) (A [] w) := by
  have h := section12 v p (enc bs)
  obtain ⟨w,hw,he⟩ := incGood (.x::(p++[.y])) bs
  refine ⟨w,hw,live_target _ h (cfgRight 0 [] ?_)⟩
  simpa [pref,prefAppend,inp,two,one,List.append_assoc] using he

theorem cleanProgress (v : Variant) (p : List Tok) (bs : List Bool) :
    ∃ w, Good w ∧ Live (parent v) (A [] (pref p++enc bs)) (A [] w) := by
  cases bs with
  | nil =>
    refine ⟨two++one++pref p,?_,?_⟩
    · rw [prefEnc,show two++one++enc (tokBits p) = enc (true::false::tokBits p) by rfl]
      exact Good.clean _
    · simpa [enc] using sectionEnd v p
  | cons b bs =>
    cases b with
    | true =>
      have h := cleanProgress v (p++[.x]) bs
      simpa [prefAppend,pref,inp,enc,two,List.append_assoc] using h
    | false =>
      cases bs with
      | nil =>
        refine ⟨two++one++pref p++one,?_,?_⟩
        · rw [prefEnc,show two++one++enc (tokBits p)++one = enc (true::false::(tokBits p++[false])) by simp [enc,encAppend,List.append_assoc]]
          exact Good.clean _
        · simpa [enc] using sectionOne v p
      | cons c bs =>
        cases c with
        | true => simpa [enc,List.append_assoc] using progress12 v p bs
        | false =>
          have h := cleanProgress v (p++[.y]) bs
          simpa [prefAppend,pref,inp,enc,one,List.append_assoc] using h
termination_by bs.length

theorem goodProgress (v : Variant) (w : List Bool) (hw : Good w) :
    ∃ w', Good w' ∧ Live (parent v) (A [] w) (A [] w') := by
  cases hw with
  | clean bs => simpa [pref] using cleanProgress v [] bs
  | carry p bs => exact progress3 v p bs

def Inv (z : Z0) : Prop := ∃ w, Good w ∧ ZEq z (A [] w)

theorem progress (v : Variant) (z : Z0) (h : Inv z) :
    ∃ k z', 0<k ∧ run0 (parent v) k z = some z' ∧ Inv z' := by
  obtain ⟨w,hw,he⟩ := h
  obtain ⟨w',hw',g⟩ := goodProgress v w hw
  obtain ⟨k,z',hk,hr,hz⟩ := live_source _ g (z_symm he)
  exact ⟨k,z',hk,hr,w',hw',hz⟩

theorem never (v : Variant) (m : Machine) (hm : compatible (parent v) m) : NeverHalts m :=
  BB6.Agent10F02Correlated.never_of_section (parent v) Inv 0 ⟨0,[],[]⟩ rfl
    ⟨[],Good.clean [],⟨rfl,stack_blank 1,stack_refl _⟩⟩ (progress v) m hm

theorem cover (v : Variant) (B : Nat) : Cover (WeightedBound B) (parent v) := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (never v m hm)

#print axioms section3
#print axioms section12
#print axioms cleanProgress
#print axioms never
#print axioms cover
end BB6.Agent10A01Gap
