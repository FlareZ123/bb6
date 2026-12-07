import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent49.Box27D16V17Counter
open BB6Coverage BB6Coverage.Agent31Pump

inductive Variant
  | a | b
  deriving DecidableEq, Repr

def table (v : Variant) : PartialMachine := fun (q,b) =>
  match v,q.val,b with
  | _, 0, false => some (some ⟨true,true,1⟩)
  | _, 0, true => some (some ⟨true,false,5⟩)
  | _, 1, false => some (some ⟨true,false,2⟩)
  | _, 1, true => some (some ⟨false,true,1⟩)
  | _, 2, false => some (some ⟨false,false,3⟩)
  | _, 2, true => some (some ⟨false,false,3⟩)
  | _, 3, false => some (some ⟨true,true,3⟩)
  | _, 3, true => some (some ⟨false,false,4⟩)
  | .a, 4, false => some (some ⟨true,true,1⟩)
  | .b, 4, false => some (some ⟨false,true,4⟩)
  | _, 4, true => some (some ⟨true,false,0⟩)
  | _, 5, false => some (some ⟨true,false,4⟩)
  | _,_,_ => none

def one (n : Nat) : List Bool := List.replicate n true
def zero (n : Nat) : List Bool := List.replicate n false
def front (L : List Bool) : Z0 := ⟨3,[true,true,true] ++ L,[]⟩
def carry (k : Nat) (L : List Bool) : Z0 :=
  ⟨5,L,one (3*k+2) ++ [false]⟩

inductive Good : List Bool → Prop
  | empty : Good []
  | short : Good [false,true]
  | cap (b : Bool) : Good [false,b,true]
  | digit (a b : Bool) (L : List Bool) : Good L → Good (false::a::b::L)

def cost : Variant → Nat
  | .a => 2
  | .b => 4

theorem entry (v : Variant) : run0 (table v) 5 ⟨0,[],[]⟩ = some (front []) := by cases v <;> rfl
theorem startCarry (v : Variant) (L : List Bool) :
    run0 (table v) 3 (front L) = some (carry 0 L) := by cases v <;> rfl
theorem sat (v : Variant) (L R : List Bool) :
    run0 (table v) 3 ⟨5,false::true::true::L,R⟩ =
      some ⟨5,L,true::true::true::R⟩ := by cases v <;> rfl
theorem stop0 (v : Variant) (L R : List Bool) :
    run0 (table v) (cost v) ⟨5,false::false::L,R⟩ =
      some ⟨1,true::true::L,R⟩ := by cases v <;> rfl
theorem stop1 (v : Variant) (L R : List Bool) :
    run0 (table v) 3 ⟨5,false::true::false::L,R⟩ =
      some ⟨1,true::true::L,true::R⟩ := by cases v <;> rfl
theorem stopEmpty (v : Variant) (R : List Bool) :
    run0 (table v) (cost v) ⟨5,[],R⟩ =
      some ⟨1,[true,true],R⟩ := by cases v <;> rfl
theorem stopShort (v : Variant) (R : List Bool) :
    run0 (table v) 3 ⟨5,[false,true],R⟩ =
      some ⟨1,[true,true],true::R⟩ := by cases v <;> rfl

theorem bstep (v : Variant) (L R : List Bool) :
    run0 (table v) 1 ⟨1,true::L,true::R⟩ =
      some ⟨1,true::false::L,R⟩ := by cases v <;> rfl
theorem bfinish (v : Variant) (L : List Bool) :
    run0 (table v) 1 ⟨1,true::L,[false]⟩ =
      some ⟨1,false::false::L,[]⟩ := by cases v <;> rfl

theorem bSweep (v : Variant) (n : Nat) (L : List Bool) :
    run0 (table v) (n+1) ⟨1,true::L,one n ++ [false]⟩ =
      some ⟨1,false::(zero (n+1) ++ L),[]⟩ := by
  induction n generalizing L with
  | zero => exact bfinish v L
  | succ n ih =>
    have h := join0 (bstep v L (one n ++ [false])) (ih (false::L))
    have hz : zero (n+1) ++ false::L = zero (n+2) ++ L := by
      unfold zero
      rw [List.replicate_succ' (n := n+1)]
      simp [List.append_assoc]
    rw [hz] at h
    simpa [one, List.replicate_succ, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h

theorem rebuild (v : Variant) (L : List Bool) :
    run0 (table v) 4 ⟨1,false::false::false::L,[]⟩ =
      some (front L) := by cases v <;> rfl

theorem sweepReturn (v : Variant) (n : Nat) (L : List Bool) :
    run0 (table v) (n+2+4) ⟨1,true::L,one (n+1) ++ [false]⟩ =
      some (front (zero n ++ L)) := by
  have h := bSweep v (n+1) L
  have h2 := rebuild v (zero n ++ L)
  have he : false::(zero (n+1+1) ++ L) = false::false::false::(zero n ++ L) := by
    simp [zero, List.replicate_succ]
  rw [he] at h
  exact join0 h h2

theorem carrySat (v : Variant) (k : Nat) (L : List Bool) :
    run0 (table v) 3 (carry k (false::true::true::L)) =
      some (carry (k+1) L) := by
  have h := sat v L (one (3*k+2) ++ [false])
  have he : 3*(k+1)+2 = (3*k+2)+1+1+1 := by omega
  simpa [carry,one,he,List.replicate_succ] using h

def pad (k : Nat) (L : List Bool) : List Bool := zero (3*k) ++ L
theorem padGood (k : Nat) (L : List Bool) (h : Good L) : Good (pad k L) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    have he : 3*(k+1) = 3*k+1+1+1 := by omega
    simpa [pad,zero,he,List.replicate_succ] using Good.digit false false (pad k L) ih

theorem zero_snoc (n : Nat) (L : List Bool) :
    zero (n+1) ++ L = zero n ++ false::L := by
  unfold zero
  rw [List.replicate_succ']
  simp [List.append_assoc]

theorem ret0 (v : Variant) (k : Nat) (L : List Bool) :
    ∃ t, 0 < t ∧ run0 (table v) t (carry k (false::false::L)) =
      some (front (pad k (false::true::L))) := by
  have H := join0 (stop0 v L (one (3*k+2) ++ [false])) (sweepReturn v (3*k+1) (true::L))
  refine ⟨cost v+(3*k+1+2+4),by omega,?_⟩
  rw [zero_snoc] at H
  exact H

theorem ret1 (v : Variant) (k : Nat) (L : List Bool) :
    ∃ t, 0 < t ∧ run0 (table v) t (carry k (false::true::false::L)) =
      some (front (pad k (false::false::true::L))) := by
  have H := join0 (stop1 v L (one (3*k+2) ++ [false])) (sweepReturn v (3*k+2) (true::L))
  refine ⟨3+(3*k+2+2+4),by omega,?_⟩
  rw [zero_snoc,zero_snoc] at H
  exact H

theorem retEmpty (v : Variant) (k : Nat) :
    ∃ t, 0 < t ∧ run0 (table v) t (carry k []) =
      some (front (pad k [false,true])) := by
  have H := join0 (stopEmpty v (one (3*k+2) ++ [false])) (sweepReturn v (3*k+1) [true])
  refine ⟨cost v+(3*k+1+2+4),by omega,?_⟩
  rw [zero_snoc] at H
  exact H

theorem retShort (v : Variant) (k : Nat) :
    ∃ t, 0 < t ∧ run0 (table v) t (carry k [false,true]) =
      some (front (pad k [false,false,true])) := by
  have H := join0 (stopShort v (one (3*k+2) ++ [false])) (sweepReturn v (3*k+2) [true])
  refine ⟨3+(3*k+2+2+4),by omega,?_⟩
  rw [zero_snoc,zero_snoc] at H
  exact H

theorem carryReturn (v : Variant) (k : Nat) (L : List Bool) (h : Good L) :
    ∃ t L', 0 < t ∧ Good L' ∧ run0 (table v) t (carry k L) = some (front L') := by
  induction h generalizing k with
  | empty =>
    obtain ⟨t,ht,hr⟩ := retEmpty v k
    exact ⟨t,_,ht,padGood k _ Good.short,hr⟩
  | short =>
    obtain ⟨t,ht,hr⟩ := retShort v k
    exact ⟨t,_,ht,padGood k _ (Good.cap false),hr⟩
  | cap b =>
    cases b
    · obtain ⟨t,ht,hr⟩ := ret0 v k [true]
      exact ⟨t,_,ht,padGood k _ (Good.cap true),hr⟩
    · obtain ⟨t,ht,hr⟩ := retEmpty v (k+1)
      exact ⟨3+t,_,by omega,padGood (k+1) _ Good.short,join0 (carrySat v k []) hr⟩
  | digit a b L h ih =>
    cases a
    · obtain ⟨t,ht,hr⟩ := ret0 v k (b::L)
      exact ⟨t,_,ht,padGood k _ (Good.digit true b L h),hr⟩
    · cases b
      · obtain ⟨t,ht,hr⟩ := ret1 v k L
        exact ⟨t,_,ht,padGood k _ (Good.digit false true L h),hr⟩
      · obtain ⟨t,L',ht,hg,hr⟩ := ih (k+1)
        exact ⟨3+t,L',by omega,hg,join0 (carrySat v k L) hr⟩

theorem arbitrary (v : Variant) (n : Nat) :
    ∃ t L, n ≤ t ∧ Good L ∧ run0 (table v) t ⟨0,[],[]⟩ = some (front L) := by
  induction n with
  | zero => exact ⟨5,[],by omega,Good.empty,entry v⟩
  | succ n ih =>
    obtain ⟨t,L,ht,hg,hr⟩ := ih
    obtain ⟨a,L',ha,hg',hs⟩ := carryReturn v 0 L hg
    exact ⟨t+(3+a),L',by omega,hg',join0 hr (join0 (startCarry v L) hs)⟩

open BB6Coverage.Agent50Zipper
theorem never (v : Variant) (m : Machine) (hm : compatible (table v) m) : NeverHalts m := by
  intro n
  obtain ⟨t,L,ht,hg,hr⟩ := arbitrary v n
  have hz : (zrun (table v) t start).map project = some (front L) :=
    (run_project (table v) t start).trans hr
  cases h : zrun (table v) t start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound (table v) m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl
#print axioms carryReturn
#print axioms arbitrary
#print axioms never
end BB6.Agent49.Box27D16V17Counter
