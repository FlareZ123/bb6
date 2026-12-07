import BinaryGrowthCore
import F02CorrelatedProof

namespace BB6.Agent10F09Counter
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump BB6.CorrelatedMacro BB6.TernaryCounter BB6.BinaryGrowth
set_option maxHeartbeats 0
set_option maxRecDepth 10000

inductive Variant where
  | p16 | p17 | p18
  deriving DecidableEq, Repr

def parent : Variant → PartialMachine
  | .p16 => forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, none, some ⟨false,true,3⟩, some ⟨false,false,3⟩, some ⟨true,false,4⟩, some ⟨false,true,1⟩, some ⟨false,false,0⟩, some ⟨true,false,1⟩, some ⟨false,false,4⟩, some ⟨false,true,3⟩])
  | .p17 => forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, none, some ⟨false,true,3⟩, some ⟨false,false,3⟩, some ⟨true,false,4⟩, some ⟨false,true,1⟩, some ⟨false,false,0⟩, some ⟨true,true,0⟩, some ⟨false,false,4⟩, some ⟨false,true,3⟩])
  | .p18 => forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, none, some ⟨false,true,3⟩, some ⟨false,false,3⟩, some ⟨true,false,4⟩, some ⟨false,true,1⟩, some ⟨false,false,0⟩, some ⟨true,true,2⟩, some ⟨false,false,4⟩, some ⟨false,true,3⟩])

def cfg (q : Fin 6) (L R : List Bool) : Z0 := ⟨q,R.headD false::L,R.tail⟩
def A := cfg 0
def C := cfg 2

def S : List Bool := [false,true,false,true]
def T : List Bool := [false,false,false,true]
def U : List Bool := [false,false,true]
def Z : List Bool := [false,false,false]
def O : List Bool := [false,true,false]

def enc : List Bool → List Bool
  | [] => []
  | b::bs => (if b then O else Z) ++ enc bs

def outer (n : Nat) (bs : List Bool) : Z0 :=
  A [] ([false,false,true] ++ rep S n ++ enc bs)

theorem start (v : Variant) (L R : List Bool) :
    run0 (parent v) 2 (A L (false::false::R)) =
      some (C (true::true::L) R) := by cases v <;> rfl

theorem scanDigit (v : Variant) (L R : List Bool) :
    run0 (parent v) 3 (C (true::L) (O++R)) =
      some (C (true::(U++L)) R) := by cases v <;> rfl

theorem scanEnd (v : Variant) (L R : List Bool) :
    run0 (parent v) 3 (C (true::L) (Z++R)) =
      some (A L ([true,false,true,false]++R)) := by cases v <;> rfl

theorem carryPop (v : Variant) (L R : List Bool) :
    run0 (parent v) 3 (A (U++L) (true::R)) =
      some (A L (true::(Z++R))) := by cases v <;> rfl

theorem moveBlock (v : Variant) (L R : List Bool) :
    run0 (parent v) 12 (A (T++L) (true::R)) =
      some (A L (true::(S++R))) := by cases v <;> rfl


theorem scanFirst (v : Variant) (L R : List Bool) :
    run0 (parent v) 3 (C (true::L) (true::R)) =
      some (C (true::false::L) R) := by cases v <;> rfl

theorem scanS1 (v : Variant) (L R : List Bool) :
    run0 (parent v) 6 (C (true::L) (S++R)) =
      some (C (true::(T++L)) R) := by cases v <;> rfl

theorem base16Run (R : List Bool) :
    run0 (parent .p16) 10 (A [false,true] (true::R)) =
      some (A [false] (true::false::true::R)) := by rfl

theorem base16 (R : List Bool) :
    Live (parent .p16) (A [false,true] (true::R)) (A [] (true::false::true::R)) := by
  exact ⟨10,_,by omega,base16Run R,⟨rfl,stack_symm (stack_pad [true] 1),stack_refl _⟩⟩

theorem base18 (R : List Bool) :
    run0 (parent .p18) 6 (A [false,true] (true::R)) =
      some (A [] (true::false::true::R)) := by rfl

theorem base17 (R : List Bool) :
    run0 (parent .p17) 3 (A [false,true] (true::R)) =
      some (A [true] (false::false::R)) := by rfl

theorem base11 (v : Variant) (R : List Bool) :
    run0 (parent v) 4 (A [true,true] (true::R)) =
      some (A [] (true::false::true::R)) := by cases v <;> rfl

theorem finishRun (v : Variant) (R : List Bool) :
    run0 (parent v) 12 (A [] (true::R)) =
      some ⟨0,[],[false,true,false,true]++R⟩ := by cases v <;> rfl

theorem finish (v : Variant) (R : List Bool) :
    Live (parent v) (A [] (true::R)) (A [] ([false,false,true,false,true]++R)) := by
  exact ⟨12,_,by omega,finishRun v R,⟨rfl,stack_blank 1,stack_refl _⟩⟩

theorem entry (v : Variant) :
    run0 (parent v) 9 ⟨0,[],[]⟩ =
      some ⟨0,[],[false,true,false,true]⟩ := by cases v <;> rfl

/-- Pump any fixed right-input block at the C scan, preserving its leading marker. -/
theorem scanRep (v : Variant) (I J : List Bool) (t n : Nat)
    (h : ∀ L R, run0 (parent v) t (C (true::L) (I++R)) =
      some (C (true::(J++L)) R)) (L R : List Bool) :
    run0 (parent v) (t*n) (C (true::L) (rep I n++R)) =
      some (C (true::(rep J n++L)) R) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h1 := h L (rep I n++R)
    have h2 := ih (J++L)
    have hh := join0 h1 h2
    rw [Nat.mul_succ,Nat.add_comm (t*n) t]
    simpa only [rep,List.append_assoc,← List.append_assoc (rep J n) J L,rep_snoc J n] using hh

/-- Pump an A1 left-input block, with arbitrary right tail. -/
theorem popRep (v : Variant) (I J : List Bool) (t n : Nat)
    (h : ∀ L R, run0 (parent v) t (A (I++L) (true::R)) =
      some (A L (true::(J++R)))) (L R : List Bool) :
    run0 (parent v) (t*n) (A (rep I n++L) (true::R)) =
      some (A L (true::(rep J n++R))) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h1 := h (rep I n++L) R
    have h2 := ih (J++R)
    have hh := join0 h1 h2
    rw [Nat.mul_succ,Nat.add_comm (t*n) t]
    simpa only [rep,List.append_assoc,← List.append_assoc (rep J n) J R,rep_snoc J n] using hh

theorem encAppend (a b : List Bool) :
    enc (a++b) = enc a++enc b := by
  induction a with
  | nil => rfl
  | cons d a ih => cases d <;> simp [enc,ih,List.append_assoc]

theorem encSplit (bs : List Bool) :
    ∃ k tail, enc (bs++[false]) = rep O k++Z++enc tail := by
  induction bs with
  | nil => exact ⟨0,[],rfl⟩
  | cons b bs ih =>
    cases b
    · exact ⟨0,bs++[false],rfl⟩
    · obtain ⟨k,tail,h⟩ := ih
      exact ⟨k+1,tail,by simp only [List.cons_append,enc,ite_true,rep,List.append_assoc,h]⟩

theorem encZeros (k : Nat) (bs : List Bool) :
    enc (List.replicate k false ++ true::bs) = rep Z k++O++enc bs := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ,List.cons_append,enc,Bool.false_eq_true,ite_false,rep,ih,List.append_assoc]

theorem cfgEq (q : Fin 6) (L : List Bool) {R R' : List Bool} (h : StackEq R R') :
    ZEq (cfg q L R) (cfg q L R') := by
  refine ⟨rfl,?_,stack_tail h⟩
  change StackEq (R.headD false::L) (R'.headD false::L)
  rw [stack_head h]
  exact stack_refl _

/-- One complete counter increment on the right, with an arbitrary number
    of outer 0101 blocks, and an arbitrary untouched left base. -/
theorem work (v : Variant) (n : Nat) (L : List Bool) (bs : List Bool) :
    ∃ cs, Live (parent v) (C (true::L) (rep S n++enc bs))
      (A L (true::(rep S n++enc cs))) := by
  obtain ⟨k,tail,he⟩ := encSplit bs
  let cs := List.replicate k false ++ true::tail
  have hpad : StackEq (rep S n++enc bs) (rep S n++enc (bs++[false])) := by
    rw [encAppend]
    exact stack_append _ (stack_pad _ 3)
  have h1 := scanRep v S T 6 n (scanS1 v) L (rep O k++Z++enc tail)
  have h2 := scanRep v O U 3 k (scanDigit v) (rep T n++L) (Z++enc tail)
  have h3 := scanEnd v (rep U k++(rep T n++L)) (enc tail)
  have h4 := popRep v U Z 3 k (carryPop v) (rep T n++L) (O++enc tail)
  have h5 := popRep v T S 12 n (moveBlock v) L (rep Z k++O++enc tail)
  have h1' : run0 (parent v) (6*n) (C (true::L) (rep S n++enc (bs++[false]))) =
      some (C (true::(rep T n++L)) (rep O k++Z++enc tail)) := by rw [he]; exact h1
  have h2' : run0 (parent v) (3*k) (C (true::(rep T n++L)) (rep O k++Z++enc tail)) =
      some (C (true::(rep U k++(rep T n++L))) (Z++enc tail)) := by
    simpa only [List.append_assoc] using h2
  have h4' : run0 (parent v) (3*k) (A (rep U k++(rep T n++L)) ([true,false,true,false]++enc tail)) =
      some (A (rep T n++L) (true::(rep Z k++(O++enc tail)))) := h4
  have h5' : run0 (parent v) (12*n) (A (rep T n++L) (true::(rep Z k++(O++enc tail)))) =
      some (A L (true::(rep S n++enc cs))) := by
    rw [show enc cs = rep Z k++O++enc tail from encZeros k tail]
    simpa only [List.append_assoc] using h5
  have hr := join0 (join0 (join0 (join0 h1' h2') h3) h4') h5'
  exact ⟨cs,live_source (parent v) (live_exact _ (by omega) hr) (z_symm (cfgEq 2 (true::L) hpad))⟩

theorem finishOuter (v : Variant) (n : Nat) (bs : List Bool) :
    Live (parent v) (A [] (true::false::true::(rep S n++enc bs))) (outer (n+1) bs) := by
  exact finish v (false::true::(rep S n++enc bs))

theorem outerStep (v : Variant) (n : Nat) (bs : List Bool) :
    ∃ cs, Live (parent v) (outer n bs) (outer (n+1) cs) := by
  have h1 := start v [] (true::(rep S n++enc bs))
  have h2 := scanFirst v [true] (rep S n++enc bs)
  obtain ⟨cs,g⟩ := work v n [false,true] bs
  have hg : Live (parent v) (outer n bs) (A [false,true] (true::(rep S n++enc cs))) :=
    live_prefix _ (join0 h1 h2) g
  cases v with
  | p16 =>
    exact ⟨cs,live_trans _ hg (live_trans _ (base16 _) (finishOuter _ n cs))⟩
  | p18 =>
    exact ⟨cs,live_trans _ hg (live_prefix _ (base18 _) (finishOuter _ n cs))⟩
  | p17 =>
    obtain ⟨ds,g'⟩ := work .p17 n [true,true] cs
    have h3 := base17 (rep S n++enc cs)
    have h4 := start .p17 [true] (rep S n++enc cs)
    have h5 : Live (parent .p17) (A [false,true] (true::(rep S n++enc cs)))
        (A [true,true] (true::(rep S n++enc ds))) :=
      live_prefix _ (join0 h3 h4) g'
    exact ⟨ds,live_trans _ hg (live_trans _ h5 (live_prefix _ (base11 .p17 _) (finishOuter _ n ds)))⟩

def Inv (z : Z0) : Prop :=
  ∃ n bs, ZEq z (outer n bs)

theorem entryInv : Inv ⟨0,[],[false,true,false,true]⟩ := by
  exact ⟨0,[true],⟨rfl,stack_blank 1,stack_pad [false,true,false,true] 1⟩⟩

theorem progress (v : Variant) (z : Z0) (h : Inv z) :
    ∃ k z', 0<k ∧ run0 (parent v) k z = some z' ∧ Inv z' := by
  obtain ⟨n,bs,he⟩ := h
  obtain ⟨cs,g⟩ := outerStep v n bs
  obtain ⟨k,z',hk,hr,hz⟩ := live_source _ g (z_symm he)
  exact ⟨k,z',hk,hr,n+1,cs,hz⟩

theorem never (v : Variant) (m : Machine) (hm : compatible (parent v) m) : NeverHalts m :=
  BB6.Agent10F02Correlated.never_of_section (parent v) Inv 9 _ (entry v) entryInv (progress v) m hm

theorem cover (v : Variant) (B : Nat) : Cover (WeightedBound B) (parent v) := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (never v m hm)

#print axioms work
#print axioms outerStep
#print axioms cover
end BB6.Agent10F09Counter
