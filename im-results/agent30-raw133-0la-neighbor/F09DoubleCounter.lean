import F09CounterCore

namespace BB6.Agent10F09DoubleCounter
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump BB6.CorrelatedMacro BB6.TernaryCounter BB6.BinaryGrowth
open BB6.Agent10F09Counter (cfg A C S U Z O enc outer encAppend encSplit encZeros cfgEq)
set_option maxHeartbeats 0
set_option maxRecDepth 10000

inductive Variant where
  | p193 | p194 | p255
  deriving DecidableEq, Repr

def parent : Variant → PartialMachine
  | .p193 => forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, none, some ⟨false,true,3⟩, some ⟨true,true,2⟩, some ⟨true,false,4⟩, some ⟨false,true,1⟩, some ⟨false,false,0⟩, some ⟨true,false,2⟩, some ⟨false,false,4⟩, some ⟨false,true,3⟩])
  | .p194 => forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, none, some ⟨false,true,3⟩, some ⟨true,true,2⟩, some ⟨true,false,4⟩, some ⟨false,true,1⟩, some ⟨false,false,0⟩, some ⟨true,true,2⟩, some ⟨false,false,4⟩, some ⟨false,true,3⟩])
  | .p255 => forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, none, some ⟨false,true,3⟩, some ⟨true,true,5⟩, some ⟨true,false,4⟩, some ⟨false,true,1⟩, some ⟨false,false,0⟩, some ⟨true,true,2⟩, some ⟨false,false,4⟩, some ⟨false,true,3⟩])

def V : List Bool := [true,false,false,true]
def W : List Bool := [true,true,false,true]

def leftCode : List Bool → List Bool
  | [] => []
  | b::bs => (if b then W else V) ++ leftCode bs

def sect (ds : List Bool) (n : Nat) (bs : List Bool) : Z0 :=
  A (leftCode ds++[true,true]) (true::(rep S n++enc bs))

def firstCost : Variant → Nat
  | .p193 | .p194 => 1
  | .p255 => 3
def popCost : Variant → Nat
  | .p193 => 12
  | _ => 10

theorem start (v : Variant) (L R : List Bool) :
    run0 (parent v) 2 (A L (false::false::R)) =
      some (C (true::true::L) R) := by cases v <;> rfl

theorem scanFirst (v : Variant) (L R : List Bool) :
    run0 (parent v) (firstCost v) (C (true::L) (true::false::R)) =
      some (C (true::true::L) (false::R)) := by cases v <;> rfl

theorem scanS1 (v : Variant) (L R : List Bool) :
    run0 (parent v) (3+firstCost v) (C (true::L) (S++false::R)) =
      some (C (true::(V++L)) (false::R)) := by cases v <;> rfl

theorem scanDigit (v : Variant) (L R : List Bool) :
    run0 (parent v) 3 (C (true::L) (O++R)) =
      some (C (true::(U++L)) R) := by cases v <;> rfl

theorem scanEnd (v : Variant) (L R : List Bool) :
    run0 (parent v) 3 (C (true::L) (Z++R)) =
      some (A L ([true,false,true,false]++R)) := by cases v <;> rfl

theorem carryPop (v : Variant) (L R : List Bool) :
    run0 (parent v) 3 (A (U++L) (true::R)) =
      some (A L (true::(Z++R))) := by cases v <;> rfl

theorem takeV (v : Variant) (L R : List Bool) :
    run0 (parent v) 4 (A (V++L) (true::R)) =
      some (A (false::true::L) (false::false::true::R)) := by cases v <;> rfl

theorem takeW (v : Variant) (L R : List Bool) :
    run0 (parent v) (popCost v) (A (W++true::L) (true::R)) =
      some (A (true::L) (true::(S++R))) := by cases v <;> rfl

theorem base11 (v : Variant) (R : List Bool) :
    run0 (parent v) 4 (A [true,true] (true::R)) =
      some (A [] (true::false::true::R)) := by cases v <;> rfl

theorem finishRun (v : Variant) (R : List Bool) :
    run0 (parent v) 12 (A [] (true::R)) =
      some ⟨0,[],[false,true,false,true]++R⟩ := by cases v <;> rfl

theorem finish (v : Variant) (R : List Bool) :
    Live (parent v) (A [] (true::R)) (A [] ([false,false,true,false,true]++R)) :=
  ⟨12,_,by omega,finishRun v R,⟨rfl,stack_blank 1,stack_refl _⟩⟩

theorem finishOuter (v : Variant) (n : Nat) (bs : List Bool) :
    Live (parent v) (A [] (true::false::true::(rep S n++enc bs))) (outer (n+1) bs) :=
  finish v (false::true::(rep S n++enc bs))

theorem entry (v : Variant) :
    run0 (parent v) 9 ⟨0,[],[]⟩ =
      some ⟨0,[],[false,true,false,true]⟩ := by cases v <;> rfl

theorem firstFalse (n : Nat) (R : List Bool) :
    ∃ T, rep S n++false::R = false::T := by
  cases n <;> exact ⟨_,rfl⟩

theorem scanS (v : Variant) (n : Nat) (L R : List Bool) :
    run0 (parent v) ((3+firstCost v)*n) (C (true::L) (rep S n++false::R)) =
      some (C (true::(rep V n++L)) (false::R)) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    obtain ⟨T,ht⟩ := firstFalse n R
    have h1 := scanS1 v L T
    rw [← ht] at h1
    have h2 := ih (V++L)
    have hh := join0 h1 h2
    rw [Nat.mul_succ,Nat.add_comm ((3+firstCost v)*n) (3+firstCost v)]
    simpa only [rep,List.append_assoc,← List.append_assoc (rep V n) V L,rep_snoc V n] using hh

theorem scanCarry (v : Variant) (n : Nat) (L R : List Bool) :
    run0 (parent v) (3*n) (C (true::L) (rep O n++R)) =
      some (C (true::(rep U n++L)) R) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h1 := scanDigit v L (rep O n++R)
    have h2 := ih (U++L)
    have hh := join0 h1 h2
    rw [Nat.mul_succ,Nat.add_comm (3*n) 3]
    simpa only [rep,List.append_assoc,← List.append_assoc (rep U n) U L,rep_snoc U n] using hh

theorem popCarry (v : Variant) (n : Nat) (L R : List Bool) :
    run0 (parent v) (3*n) (A (rep U n++L) (true::R)) =
      some (A L (true::(rep Z n++R))) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h1 := carryPop v (rep U n++L) R
    have h2 := ih (Z++R)
    have hh := join0 h1 h2
    rw [Nat.mul_succ,Nat.add_comm (3*n) 3]
    simpa only [rep,List.append_assoc,← List.append_assoc (rep Z n) Z R,rep_snoc Z n] using hh

theorem carryHead (k : Nat) (R : List Bool) :
    ∃ T, rep O k++Z++R = false::T := by
  cases k <;> exact ⟨_,rfl⟩

/-- Scan the outer token word, increment the right counter, and leave the
    scanned tokens as zero digits of a left counter. The left tail is arbitrary. -/
theorem scanWork (v : Variant) (n : Nat) (L : List Bool) (bs : List Bool) :
    ∃ cs, Live (parent v) (A L ([false,false,true]++rep S n++enc bs))
      (A (rep V n++true::true::L) (true::enc cs)) := by
  obtain ⟨k,tail,he⟩ := encSplit bs
  let cs := List.replicate k false ++ true::tail
  obtain ⟨T,ht⟩ := carryHead k (enc tail)
  obtain ⟨T',ht'⟩ := firstFalse n T
  have hp : StackEq ([false,false,true]++rep S n++enc bs)
      ([false,false,true]++rep S n++enc (bs++[false])) := by
    rw [encAppend]
    exact stack_append _ (stack_pad _ 3)
  have h1 := start v L (true::(rep S n++false::T))
  have h2 := scanFirst v (true::L) T'
  rw [← ht'] at h2
  have h3 := scanS v n (true::true::L) T
  rw [← ht] at h3
  have h4 := scanCarry v k (rep V n++true::true::L) (Z++enc tail)
  have h5 := scanEnd v (rep U k++(rep V n++true::true::L)) (enc tail)
  have h6 := popCarry v k (rep V n++true::true::L) (O++enc tail)
  have h1' : run0 (parent v) 2 (A L ([false,false,true]++rep S n++enc (bs++[false]))) =
      some (C (true::true::L) (true::(rep S n++false::T))) := by
    rw [he,ht]
    exact h1
  have h3' : run0 (parent v) ((3+firstCost v)*n) (C (true::true::true::L) (rep S n++false::T)) =
      some (C (true::(rep V n++true::true::L)) (rep O k++Z++enc tail)) := by
    rw [ht]
    exact scanS v n (true::true::L) T
  have h4' : run0 (parent v) (3*k) (C (true::(rep V n++true::true::L)) (rep O k++Z++enc tail)) =
      some (C (true::(rep U k++(rep V n++true::true::L))) (Z++enc tail)) := by
    simpa only [List.append_assoc] using h4
  have h6' : run0 (parent v) (3*k) (A (rep U k++(rep V n++true::true::L)) ([true,false,true,false]++enc tail)) =
      some (A (rep V n++true::true::L) (true::enc cs)) := by
    rw [show enc cs = rep Z k++O++enc tail from encZeros k tail]
    simpa only [List.append_assoc,O,List.cons_append,List.nil_append] using h6
  have hr := join0 (join0 (join0 (join0 (join0 h1' h2) h3') h4') h5) h6'
  exact ⟨cs,live_source (parent v) (live_exact _ (by omega) hr) (z_symm (cfgEq 0 L hp))⟩

theorem leftAppend (a b : List Bool) :
    leftCode (a++b) = leftCode a++leftCode b := by
  induction a with
  | nil => rfl
  | cons d a ih => cases d <;> simp [leftCode,ih,List.append_assoc]

theorem leftZeros (n : Nat) :
    leftCode (List.replicate n false) = rep V n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ,leftCode,Bool.false_eq_true,ite_false,rep,ih]

theorem leftHead (ds : List Bool) :
    ∃ L, leftCode ds++[true,true] = true::L := by
  cases ds with
  | nil => exact ⟨_,rfl⟩
  | cons b ds => cases b <;> exact ⟨_,rfl⟩

/-- The second counter need not be shown to terminate: at every sect
    either a one digit moves to the right, a zero digit changes to one
    after a right increment (resetting the transferred prefix), or the
    left counter is empty and the outer word grows. This closed family
    suffices for nonhalting even if the inner counter ran forever. -/
def Inv (z : Z0) : Prop :=
  (∃ n bs, ZEq z (outer n bs)) ∨ (∃ ds n bs, ZEq z (sect ds n bs))

theorem outerNext (v : Variant) (n : Nat) (bs : List Bool) :
    ∃ cs, Live (parent v) (outer n bs) (sect (List.replicate n false) 0 cs) := by
  obtain ⟨cs,g⟩ := scanWork v n [] bs
  exact ⟨cs,by simpa only [outer,sect,leftZeros,rep,List.nil_append,List.append_assoc] using g⟩

theorem sectionOne (v : Variant) (ds : List Bool) (n : Nat) (bs : List Bool) :
    Live (parent v) (sect (true::ds) n bs) (sect ds (n+1) bs) := by
  obtain ⟨L,hL⟩ := leftHead ds
  have h := takeW v L (rep S n++enc bs)
  rw [← hL] at h
  exact live_exact _ (n:=popCost v) (by cases v <;> decide) (by simpa only [sect,leftCode,ite_true,rep,List.append_assoc] using h)

theorem sectionZero (v : Variant) (ds : List Bool) (n : Nat) (bs : List Bool) :
    ∃ cs, Live (parent v) (sect (false::ds) n bs)
      (sect (List.replicate n false++true::ds) 0 cs) := by
  have h := takeV v (leftCode ds++[true,true]) (rep S n++enc bs)
  obtain ⟨cs,g⟩ := scanWork v n (false::true::(leftCode ds++[true,true])) bs
  have h' : run0 (parent v) 4 (sect (false::ds) n bs) =
      some (A (false::true::(leftCode ds++[true,true])) ([false,false,true]++rep S n++enc bs)) := by
    exact h
  have gg := live_prefix _ h' g
  refine ⟨cs,?_⟩
  simpa only [sect,leftAppend,leftZeros,leftCode,ite_true,Bool.false_eq_true,ite_false,rep,List.nil_append,List.append_assoc,W,List.cons_append,List.nil_append] using gg

theorem sectionEmpty (v : Variant) (n : Nat) (bs : List Bool) :
    Live (parent v) (sect [] n bs) (outer (n+1) bs) :=
  live_prefix _ (base11 v _) (finishOuter v n bs)

theorem entryInv : Inv ⟨0,[],[false,true,false,true]⟩ :=
  Or.inl ⟨0,[true],⟨rfl,stack_blank 1,stack_pad [false,true,false,true] 1⟩⟩

theorem progress (v : Variant) (z : Z0) (h : Inv z) :
    ∃ k z', 0<k ∧ run0 (parent v) k z = some z' ∧ Inv z' := by
  rcases h with ⟨n,bs,he⟩ | ⟨ds,n,bs,he⟩
  · obtain ⟨cs,g⟩ := outerNext v n bs
    obtain ⟨k,z',hk,hr,hz⟩ := live_source _ g (z_symm he)
    exact ⟨k,z',hk,hr,Or.inr ⟨List.replicate n false,0,cs,hz⟩⟩
  · cases ds with
    | nil =>
      obtain ⟨k,z',hk,hr,hz⟩ := live_source _ (sectionEmpty v n bs) (z_symm he)
      exact ⟨k,z',hk,hr,Or.inl ⟨n+1,bs,hz⟩⟩
    | cons b ds =>
      cases b
      · obtain ⟨cs,g⟩ := sectionZero v ds n bs
        obtain ⟨k,z',hk,hr,hz⟩ := live_source _ g (z_symm he)
        exact ⟨k,z',hk,hr,Or.inr ⟨List.replicate n false++true::ds,0,cs,hz⟩⟩
      · obtain ⟨k,z',hk,hr,hz⟩ := live_source _ (sectionOne v ds n bs) (z_symm he)
        exact ⟨k,z',hk,hr,Or.inr ⟨ds,n+1,bs,hz⟩⟩

theorem never (v : Variant) (m : Machine) (hm : compatible (parent v) m) : NeverHalts m :=
  BB6.Agent10F02Correlated.never_of_section (parent v) Inv 9 _ (entry v) entryInv (progress v) m hm

theorem cover (v : Variant) (B : Nat) : Cover (WeightedBound B) (parent v) := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (never v m hm)

#print axioms scanWork
#print axioms sectionZero
#print axioms progress
#print axioms cover
end BB6.Agent10F09DoubleCounter
