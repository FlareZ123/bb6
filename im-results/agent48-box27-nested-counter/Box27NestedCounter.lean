import Box27ReturnInvariant

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent48Box27Nested
open BB6Coverage BB6Coverage.Agent31Pump

def p : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,5⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨true,true,0⟩)
  | 2,false => some (some ⟨false,false,3⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨true,true,2⟩)
  | 3,true => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨false,true,1⟩)
  | 4,true => some (some ⟨false,false,2⟩)
  | 5,false => some (some ⟨false,true,3⟩)
  | _,_ => none

def Z : List Bool := [false,false,true]
def P : List Bool := Z ++ Z ++ Z
def Q : List Bool := [false,true,true] ++ Z ++ Z
def U : List Bool := [true,true,true,true,false]
def V : List Bool := [true,true,true,true,true,true,true,true,false]
def T0 : List Bool := [false,true]
def T1 : List Bool := Z ++ T0
def T2 : List Bool := [false,true,true] ++ T0
def M : List Bool := [false,true,false,true]
def B (L R : List Bool) : Z0 := ⟨1,[true,false]++L,R⟩
def D (L R : List Bool) : Z0 := ⟨3,L,R⟩
def frames (n : Nat) := rep V n ++ U
def root (R : List Bool) := B [] R
def carry (n : Nat) (R : List Bool) := B (frames n) (M++R)

theorem first : run0 p 7 ⟨0,[],[]⟩ = some (root T0) := by rfl
theorem digitZero (L R : List Bool) :
    run0 p 6 (B L (P++R)) = some (B L (Q++R)) := by rfl
theorem digitOne (L R : List Bool) :
    run0 p 15 (B L (Q++R)) = some (B (U++L) (M++R)) := by rfl
theorem carryOneAtom (L R : List Bool) :
    run0 p 19 (B L (M++Q++R)) = some (B (V++L) (M++R)) := by rfl
theorem carryZeroAtom (L R : List Bool) :
    run0 p 14 (B L (M++P++R)) = some (D L (Z++Z++Q++R)) := by rfl
theorem carryT1Atom (L : List Bool) :
    run0 p 14 (B L (M++T1)) = some (D L (Z++Z++T2)) := by rfl
theorem dV (L R : List Bool) :
    run0 p 9 (D (V++L) R) = some (D L (P++R)) := by rfl
theorem dU (R : List Bool) :
    run0 p 5 (D U R) = some (root (Z++R)) := by rfl
theorem rootT0 : run0 p 13 (root T0) = some (root T1) := by rfl
theorem rootT1 : run0 p 6 (root T1) = some (root T2) := by rfl
theorem rootT2 : run0 p 34 (root T2) = some (root (P++T0)) := by rfl
theorem carryT2Atom (L : List Bool) :
    run0 p 17 (B L (M++T2)) = some (B (V++L) T0) := by rfl
theorem unwindStart (L : List Bool) :
    run0 p 9 (B L T0) = some (D (false::L) (Z++T0)) := by rfl
theorem d0V (L R : List Bool) :
    run0 p 11 (D (false::(V++L)) (false::R)) =
      some (D (false::L) (P++false::R)) := by rfl
theorem d0U (L R : List Bool) :
    run0 p 8 (D (false::(U++L)) (false::R)) =
      some (D L (Z++Z++false::R)) := by rfl
theorem dBlank (R : List Bool) :
    run0 p 4 (D [] (false::R)) = some (root (false::R)) := by rfl
theorem carryT0Atom (L : List Bool) :
    run0 p 154 (B L (M++T0)) = some (B (V++U++L) T0) := by rfl

theorem zComm : Z++P = P++Z := by rfl

theorem zRep (n : Nat) : Z++rep P n = rep P n++Z := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    change Z++(P++rep P n) = (P++rep P n)++Z
    rw [← List.append_assoc Z P, zComm, List.append_assoc, ih, List.append_assoc]

theorem pSnoc (n : Nat) : rep P n++P = rep P (n+1) := by
  rw [rep_snoc]
  rfl

theorem mergeA (n : Nat) (R : List Bool) :
    Z++rep P n++Z++Z++R = rep P (n+1)++R := by
  calc
    _ = (Z++rep P n)++(Z++Z++R) := by simp only [List.append_assoc]
    _ = (rep P n++Z)++(Z++Z++R) := by rw [zRep]
    _ = (rep P n++P)++R := by simp only [P,List.append_assoc]
    _ = _ := by rw [pSnoc]

theorem mergeB (n : Nat) (R : List Bool) :
    Z++Z++rep P n++Z++R = rep P (n+1)++R := by
  calc
    _ = Z++(Z++rep P n)++Z++R := by simp only [List.append_assoc]
    _ = Z++(rep P n++Z)++Z++R := by rw [zRep]
    _ = Z++rep P n++Z++Z++R := by simp only [List.append_assoc]
    _ = _ := mergeA n R

theorem finish (n : Nat) (R : List Bool) :
    run0 p (9*n+5) (D (frames n) R) =
      some (root (Z++rep P n++R)) := by
  have h := sweepL p 3 [] [] V P 9 (by
    intro L S
    simpa only [D,List.nil_append] using dV L S) n U R
  have h' : run0 p (9*n) (D (frames n) R) =
      some (D U (rep P n++R)) := by
    simpa only [D,frames,List.nil_append] using h
  exact join0 h' (dU (rep P n++R))

-- Rotate the fixed leading zero to make the second sweep an instance of sweepL.
def PT : List Bool := [false,true,false,false,true,false,false,true]
def Rot : List Bool := PT++[false]
theorem d0VRot (L R : List Bool) :
    run0 p 11 (D ([false]++V++L) ([false]++R)) =
      some (D ([false]++L) ([false]++Rot++R)) := by rfl

theorem sweepZero (n : Nat) (L R : List Bool) :
    run0 p (11*n) (D ([false]++rep V n++L) ([false]++R)) =
      some (D ([false]++L) ([false]++rep Rot n++R)) := by
  exact sweepL p 3 [false] [false] V Rot 11 d0VRot n L R

theorem rotated (n : Nat) (R : List Bool) :
    [false]++rep Rot n++R = rep P n++[false]++R := by
  have h : [false]++rep Rot n = rep P n++[false] := rotate false PT n
  simpa only [List.append_assoc] using congrArg (fun x => x++R) h

theorem unwind (n : Nat) :
    run0 p (11*n+21) (B (frames n) T0) =
      some (root (rep P (n+1)++T0)) := by
  have h0 := unwindStart (frames n)
  have h1 := sweepZero n U ([false,true,false,true])
  have h1' : run0 p (11*n) (D (false::frames n) (Z++T0)) =
      some (D (false::U) ([false]++rep Rot n++[false,true,false,true])) := by
    exact h1
  have h2 := d0U [] (rep Rot n++[false,true,false,true])
  have h2' : run0 p 8
      (D (false::U) ([false]++rep Rot n++[false,true,false,true])) =
      some (D [] (Z++Z++[false]++rep Rot n++[false,true,false,true])) := by
    simpa only [List.append_nil,List.cons_append,List.nil_append,List.append_assoc] using h2
  have h3 : run0 p 4 (D [] (Z++Z++[false]++rep Rot n++[false,true,false,true])) =
      some (root (Z++Z++[false]++rep Rot n++[false,true,false,true])) := by rfl
  have H := join0 (join0 (join0 h0 h1') h2') h3
  have align : Z++Z++[false]++rep Rot n++[false,true,false,true] =
      rep P (n+1)++T0 := by
    calc
      _ = Z++Z++([false]++rep Rot n++[false,true,false,true]) := by simp only [List.append_assoc]
      _ = Z++Z++(rep P n++[false]++[false,true,false,true]) := by rw [rotated]
      _ = Z++(Z++(rep P n++(Z++T0))) := by simp only [List.append_assoc]; rfl
      _ = _ := by simpa only [List.append_assoc] using mergeB n T0
  rw [align] at H
  simpa only [show 9+11*n+8+4=11*n+21 by omega] using H

theorem carryZero (n : Nat) (R : List Bool) :
    run0 p (9*n+19) (carry n (P++R)) =
      some (root (rep P (n+1)++Q++R)) := by
  have H := join0 (carryZeroAtom (frames n) R) (finish n (Z++Z++Q++R))
  have h := mergeA n (Q++R)
  simp only [List.append_assoc] at h H
  rw [h] at H
  simpa only [carry,List.append_assoc,show 14+(9*n+5)=9*n+19 by omega] using H

theorem carryT1 (n : Nat) :
    run0 p (9*n+19) (carry n T1) =
      some (root (rep P (n+1)++T2)) := by
  have H := join0 (carryT1Atom (frames n)) (finish n (Z++Z++T2))
  have h := mergeA n T2
  simp only [List.append_assoc] at h H
  rw [h] at H
  simpa only [carry,List.append_assoc,show 14+(9*n+5)=9*n+19 by omega] using H

theorem carryOne (n : Nat) (R : List Bool) :
    run0 p 19 (carry n (Q++R)) = some (carry (n+1) R) := by
  simpa only [carry,frames,rep,List.append_assoc] using carryOneAtom (frames n) R

theorem carryT2 (n : Nat) :
    run0 p (11*n+49) (carry n T2) =
      some (root (rep P (n+2)++T0)) := by
  have h1 : run0 p 17 (carry n T2) = some (B (frames (n+1)) T0) := by
    simpa only [carry,frames,rep,List.append_assoc] using carryT2Atom (frames n)
  have H := join0 h1 (unwind (n+1))
  simpa only [show 17+(11*(n+1)+21)=11*n+49 by omega] using H

theorem carryT0 (n : Nat) :
    run0 p (9*n+187) (carry n T0) =
      some (root (rep P (n+2)++T1)) := by
  have h0 := carryT0Atom (frames n)
  have h1 := unwindStart (V++U++frames n)
  have h2 := d0V (U++frames n) [false,true,false,true]
  have h2' : run0 p 11 (D (false::(V++U++frames n)) (Z++T0)) =
      some (D (false::(U++frames n)) (P++Z++T0)) := by
    exact h2
  have h3 := d0U (frames n) (PT++Z++T0)
  have h3' : run0 p 8 (D (false::(U++frames n)) (P++Z++T0)) =
      some (D (frames n) (P++P++T0)) := by
    exact h3
  have H := join0 (join0 (join0 (join0 h0 h1) h2') h3') (finish n (P++P++T0))
  have align : Z++rep P n++P++P++T0 = rep P (n+2)++T1 := by
    calc
      _ = Z++((rep P n++P)++P)++T0 := by simp only [List.append_assoc]
      _ = Z++rep P (n+2)++T0 := by rw [pSnoc,pSnoc]
      _ = (Z++rep P (n+2))++T0 := by simp only [List.append_assoc]
      _ = (rep P (n+2)++Z)++T0 := by rw [zRep]
      _ = _ := by simp only [T1,List.append_assoc]
  simp only [List.append_assoc] at align H
  rw [align] at H
  simpa only [carry,show 154+9+11+8+(9*n+5)=9*n+187 by omega] using H

inductive Digits : List Bool → Prop where
  | end0 : Digits T0
  | end1 : Digits T1
  | end2 : Digits T2
  | zero {R : List Bool} : Digits R → Digits (P++R)
  | one {R : List Bool} : Digits R → Digits (Q++R)

theorem zeros (n : Nat) (R : List Bool) (h : Digits R) :
    Digits (rep P n++R) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    simpa only [rep,List.append_assoc] using Digits.zero ih

inductive Invariant : Z0 → Prop where
  | r {R : List Bool} : Digits R → Invariant (root R)
  | c (n : Nat) {R : List Bool} : Digits R → Invariant (carry n R)

theorem advance (z : Z0) (hz : Invariant z) :
    ∃ t z', 0<t ∧ Invariant z' ∧ run0 p t z = some z' := by
  cases hz with
  | r h =>
    cases h with
    | end0 => exact ⟨13,_,by omega,.r .end1,rootT0⟩
    | end1 => exact ⟨6,_,by omega,.r .end2,rootT1⟩
    | end2 => exact ⟨34,_,by omega,.r (.zero .end0),rootT2⟩
    | @zero R h => exact ⟨6,_,by omega,.r (.one h),digitZero [] R⟩
    | @one R h => exact ⟨15,_,by omega,.c 0 h,digitOne [] R⟩
  | c n h =>
    cases h with
    | end0 => exact ⟨9*n+187,_,by omega,.r (zeros (n+2) _ .end1),carryT0 n⟩
    | end1 => exact ⟨9*n+19,_,by omega,.r (zeros (n+1) _ .end2),carryT1 n⟩
    | end2 => exact ⟨11*n+49,_,by omega,.r (zeros (n+2) _ .end0),carryT2 n⟩
    | @zero R h => exact ⟨9*n+19,_,by omega,.r (zeros (n+1) _ (.one h)),by simpa only [List.append_assoc] using carryZero n R⟩
    | @one R h => exact ⟨19,_,by omega,.c (n+1) h,carryOne n R⟩

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_return p Invariant 7 ⟨root T0,.r .end0,first⟩ advance m hm

#print axioms advance
#print axioms never
end BB6.Agent48Box27Nested
