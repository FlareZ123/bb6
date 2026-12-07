import SweepPumping
namespace BB6.Agent32Raw30OneREOneLFR36
open BB6Coverage BB6Coverage.Agent31Pump
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def table : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 4,false => some (some ⟨true,false,5⟩)
  | 4,true => some (some ⟨true,true,0⟩)
  | 5,false => some (some ⟨false,true,4⟩)
  | 5,true => some (some ⟨true,false,1⟩)
  | _,_ => none

def repeat4 (w : List Bool) : Nat → List Bool → List Bool
  | 0,r => r
  | k+1,r => w ++ repeat4 w k r
def ones4 := repeat4 [true,true,true,true]
def bits4 := repeat4 [false,true,false,true]
def A (b : Bool) (k : Nat) (r : List Bool) : Z0 := ⟨0,b::ones4 k [true,false],r⟩
def B (k : Nat) (l r : List Bool) : Z0 := ⟨1,ones4 k l,true::r⟩
theorem repeat4_push (w : List Bool) (k : Nat) (r : List Bool) :
    repeat4 w k (w++r) = w++repeat4 w k r := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [repeat4,ih]

theorem bsweep (k : Nat) (l r : List Bool) :
    run0 table (4*k) (B k l r) = some (B 0 l (bits4 k r)) := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    have h : run0 table 4 (B (k+1) l r) =
        some (B k l ([false,true,false,true]++r)) := by rfl
    have H := join0 h (ih ([false,true,false,true]++r))
    rw [show 4+4*k=4*(k+1) by omega] at H
    simpa only [bits4,repeat4_push,repeat4] using H

theorem finishB (r : List Bool) :
    run0 table 5 (B 0 [true,false] r) = some (A true 0 r) := by rfl
theorem a1zero (r : List Bool) :
    run0 table 6 (A true 0 r) = some (A false 0 r) := by rfl
theorem a1more (k : Nat) (r : List Bool) :
    run0 table (10+4*k) (A true (k+1) r) =
      some (A true 0 (bits4 k ([false,true,false,false]++r))) := by
  have h : run0 table 5 (A true (k+1) r) =
      some (B k [true,false] ([false,true,false,false]++r)) := by rfl
  have H := join0 (join0 h (bsweep k [true,false] _)) (finishB _)
  rw [show 5+4*k+5=10+4*k by omega] at H
  exact H

theorem a01 (k : Nat) (r : List Bool) :
    run0 table (8+4*k) (A false k (true::r)) =
      some (A true 0 (bits4 k (false::r))) := by
  have h : run0 table 3 (A false k (true::r)) =
      some (B k [true,false] (false::r)) := by rfl
  have H := join0 (join0 h (bsweep k [true,false] _)) (finishB _)
  rw [show 3+4*k+5=8+4*k by omega] at H
  exact H

theorem a0010 (k : Nat) (r : List Bool) :
    run0 table (12+4*k) (A false k ([false,true,false]++r)) =
      some (A true 0 (bits4 k ([false,true,true]++r))) := by
  have h : run0 table 7 (A false k ([false,true,false]++r)) =
      some (B k [true,false] ([false,true,true]++r)) := by rfl
  have H := join0 (join0 h (bsweep k [true,false] _)) (finishB _)
  rw [show 7+4*k+5=12+4*k by omega] at H
  exact H

theorem a001short (k : Nat) :
    run0 table (12+4*k) (A false k [false,true]) =
      some (A true 0 (bits4 k [false,true,true])) := by
  have h : run0 table 7 (A false k [false,true]) =
      some (B k [true,false] [false,true,true]) := by rfl
  have H := join0 (join0 h (bsweep k [true,false] _)) (finishB _)
  rw [show 7+4*k+5=12+4*k by omega] at H
  exact H

theorem a0011 (k : Nat) (b : Bool) (r : List Bool) :
    run0 table 4 (A false k ([false,true,true,b]++r)) =
      some (A b (k+1) r) := by rfl
theorem a0011short (k : Nat) :
    run0 table 4 (A false k [false,true,true]) =
      some (A false (k+1) []) := by rfl

theorem resetTail (k : Nat) (r : List Bool)
    (h : run0 table 8 (A false k r) =
        some (B (k+1) [false] (true::r.drop 4))) :
    run0 table (21+4*k) (A false k r) =
      some (A true 0 ([true,true,false,true]++bits4 k (true::r.drop 4))) := by
  have h2 := bsweep (k+1) [false] (true::r.drop 4)
  have h3 : run0 table 9 (B 0 [false] (bits4 (k+1) (true::r.drop 4))) =
      some (A true 0 ([true,true,false,true]++bits4 k (true::r.drop 4))) := by rfl
  have H := join0 (join0 h h2) h3
  rw [show 8+4*(k+1)+9=21+4*k by omega] at H
  exact H

theorem ones4_shift (k : Nat) :
    ones4 k [true,false] = true::ones4 k [false] := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [ones4,repeat4] at ih ⊢; rw [ih]; rfl

theorem reset (k n : Nat) :
    run0 table (21+4*k) (A false k (List.replicate n false)) =
      some (A true 0 ([true,true,false,true]++bits4 k (true::(List.replicate n false).drop 4))) := by
  apply resetTail
  simp only [A,ones4_shift,B]
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ n =>
        cases n with
        | zero => rfl
        | succ n => rfl

inductive GoodR : List Bool → Prop
  | zero (n : Nat) : GoodR (List.replicate n false)
  | one (n : Nat) : GoodR (true::List.replicate n false)
  | short2 (a : Bool) : GoodR [a,true]
  | short3 (a b : Bool) : GoodR [a,true,b]
  | block (a b c : Bool) (r : List Bool) : GoodR r → GoodR (a::true::b::c::r)

theorem prependBits (k : Nat) (r : List Bool) (h : GoodR r) : GoodR (bits4 k r) := by
  induction k with
  | zero => exact h
  | succ k ih => exact GoodR.block false false true _ ih

theorem dropZeros (n : Nat) : (List.replicate n false).drop 4 = List.replicate (n-4) false := by
  rw [List.drop_replicate]

def Good (z : Z0) : Prop := ∃ b k r, GoodR r ∧ z=A b k r
theorem extend (z : Z0) (h : Good z) : ∃ t c, 0<c ∧ run0 table c z = some t ∧ Good t := by
  obtain ⟨b,k,r,hr,rfl⟩ := h
  cases b
  · cases hr with
    | zero n =>
      refine ⟨_,21+4*k,by omega,reset k n, true,0,_,?_,rfl⟩
      exact GoodR.block true false true _ (prependBits k _ (dropZeros n ▸ GoodR.one (n-4)))
    | one n =>
      refine ⟨_,8+4*k,by omega,a01 k _,true,0,_,?_,rfl⟩
      apply prependBits
      exact GoodR.zero (n+1)
    | short2 a =>
      cases a
      · exact ⟨_,12+4*k,by omega,a001short k,true,0,_,prependBits k _ (GoodR.short3 false true),rfl⟩
      · exact ⟨_,8+4*k,by omega,a01 k _,true,0,_,prependBits k _ (GoodR.short2 false),rfl⟩
    | short3 a b =>
      cases a
      · cases b
        · exact ⟨_,12+4*k,by omega,a0010 k [],true,0,_,prependBits k _ (GoodR.short3 false true),rfl⟩
        · exact ⟨_,4,by decide,a0011short k,false,k+1,[],GoodR.zero 0,rfl⟩
      · exact ⟨_,8+4*k,by omega,a01 k _,true,0,_,prependBits k _ (GoodR.short3 false b),rfl⟩
    | block a b c r hr =>
      cases a
      · cases b
        · exact ⟨_,12+4*k,by omega,a0010 k (c::r),true,0,_,prependBits k _ (GoodR.block false true c r hr),rfl⟩
        · exact ⟨_,4,by decide,a0011 k c r,c,k+1,r,hr,rfl⟩
      · exact ⟨_,8+4*k,by omega,a01 k _,true,0,_,prependBits k _ (GoodR.block false b c r hr),rfl⟩
  · cases k with
    | zero => exact ⟨_,6,by decide,a1zero r,false,0,r,hr,rfl⟩
    | succ k =>
      exact ⟨_,10+4*k,by omega,a1more k r,true,0,_,prependBits k _ (GoodR.block false false false r hr),rfl⟩

theorem entry : run0 table 15 ⟨0,[],[]⟩ = some (A true 0 [false,true,true]) := by rfl
theorem entryGood : Good (A true 0 [false,true,true]) := ⟨true,0,_,GoodR.short3 false true,rfl⟩

abbrev Safe := {z : Z0 // Good z}
noncomputable def nextZ (z : Safe) : Z0 := Classical.choose (extend z.val z.property)
noncomputable def costZ (z : Safe) : Nat := Classical.choose (Classical.choose_spec (extend z.val z.property))
theorem stepSpec (z : Safe) : 0 < costZ z ∧ run0 table (costZ z) z.val = some (nextZ z) ∧ Good (nextZ z) :=
  Classical.choose_spec (Classical.choose_spec (extend z.val z.property))
noncomputable def nextGood (z : Safe) : Safe := ⟨nextZ z,(stepSpec z).2.2⟩
noncomputable def orbit : Nat → Safe
  | 0 => ⟨A true 0 [false,true,true], entryGood⟩
  | k+1 => nextGood (orbit k)
theorem orbitStep (k : Nat) : run0 table (costZ (orbit k)) (orbit k).val = some (orbit (k+1)).val :=
  (stepSpec (orbit k)).2.1
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table (fun k => (orbit k).val) 15 (fun k => costZ (orbit k))
    entry (fun k => (stepSpec (orbit k)).1) orbitStep m hm
#print axioms orbitStep
#print axioms extend
#print axioms entry
#print axioms never
end BB6.Agent32Raw30OneREOneLFR36
