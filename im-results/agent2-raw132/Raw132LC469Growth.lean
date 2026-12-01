import FARCheck
import SweepPumping
import Agent46CanonicalCut

namespace BB6.Agent2Raw132LC469
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
set_option maxRecDepth 10000
set_option maxHeartbeats 0

def table : PartialMachine := FAR.fromCodes [7,4,11,20,13,2,17,16,10,19,24,4]
def O (n : Nat) : List Bool := List.replicate n true
def Z (n : Nat) : List Bool := List.replicate n false

theorem rep_add (b : Bool) (n m : Nat) : List.replicate (n+m) b = List.replicate n b ++ List.replicate m b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show n+1+m=(n+m)+1 by omega]
    rw [List.replicate_succ, List.replicate_succ, ih]
    rfl
theorem O_add (n m : Nat) : O (n+m) = O n ++ O m := rep_add true n m
theorem Z_add (n m : Nat) : Z (n+m) = Z n ++ Z m := rep_add false n m

/-- At step 18, and thereafter every 20*n+41 steps, the right tape
    consists of 11, 2*n+1 zeros, 10, n ones, and a final zero. -/
def family (n : Nat) : Z0 := ⟨0,[],[true,true] ++ Z (2*n+1) ++ [true,false] ++ O n ++ [false]⟩

theorem entry : run0 table 18 ⟨0,[],[]⟩ = some (family 0) := by rfl

theorem first (R : List Bool) :
  run0 table 9 ⟨0,[],[true,true,false] ++ R⟩ = some ⟨0,[false,false,true],[true,true] ++ R⟩ := by rfl

theorem oneR (L R : List Bool) :
  run0 table 9 ⟨0,[false,false] ++ L,[true,true,false] ++ R⟩ =
    some ⟨0,[false,false,true] ++ L,[true,true] ++ R⟩ := by rfl

theorem rep_true_snoc (n : Nat) (L : List Bool) : List.replicate n true ++ true::L = true :: (List.replicate n true ++ L) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ,List.cons_append,ih]

theorem sweepR' (n : Nat) (L R : List Bool) :
  run0 table (9*n) ⟨0,[false,false] ++ L,[true,true] ++ Z n ++ R⟩ =
    some ⟨0,[false,false] ++ O n ++ L,[true,true] ++ R⟩ := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h := join0 (oneR L (Z n ++ R)) (ih (true::L))
    rw [show 9*(n+1)=9+9*n by omega]
    simpa [Z, O, List.replicate_succ, rep_add, List.append_assoc,
      rep_true_snoc n L] using h

theorem middle (L R : List Bool) :
  run0 table 16 ⟨0,[false,false] ++ L,[true,true,true,false] ++ R⟩ =
    some ⟨0,[false,true] ++ L,[true,true,false,true] ++ R⟩ := by rfl

theorem turn (L R : List Bool) :
  run0 table 1 ⟨0,[false,true] ++ L,[true,true] ++ R⟩ =
    some ⟨1,[true,true,true] ++ L,true::R⟩ := by rfl

theorem oneL (L R : List Bool) :
  run0 table 2 ⟨1,[true,true] ++ L,R⟩ = some ⟨1,L,[false,false] ++ R⟩ := by rfl

theorem sweepL' (n : Nat) (L R : List Bool) :
  run0 table (2*n) ⟨1,O (2*n) ++ L,R⟩ = some ⟨1,L,Z (2*n) ++ R⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h := join0 (oneL (O (2*n) ++ L) R) (ih ([false,false] ++ R))
    rw [show 2*(n+1)=2+2*n by omega, O_add,Z_add]
    rw [show Z 2 ++ Z (2*n) = Z (2*n) ++ Z 2 by rw [← Z_add, ← Z_add, Nat.add_comm]]
    simpa [List.append_assoc,O,Z] using h

theorem finish (R : List Bool) :
  run0 table 11 ⟨1,[],[false,false,false,false] ++ R⟩ =
    some ⟨0,[],[true,true,false,false,false] ++ R⟩ := by rfl

theorem growth (n : Nat) : run0 table (20*n+41) (family n) = some (family (n+1)) := by
  let R := O n ++ [false]
  have h1 := first (Z (2*n) ++ [true,false] ++ R)
  have h2 := sweepR' (2*n) [true] ([true,false] ++ R)
  have h12 := join0 h1 (by simpa [List.append_assoc] using h2)
  have h3 := middle (O (2*n) ++ [true]) R
  have h123 := join0 h12 (by simpa [List.append_assoc] using h3)
  have h4 := turn (O (2*n) ++ [true]) (false::true::R)
  have h1234 := join0 h123 (by simpa [List.append_assoc] using h4)
  have h5 := sweepL' (n+2) [] ([true,false,true] ++ R)
  have he : O (2*(n+2)) ++ [] = [true,true,true] ++ O (2*n) ++ [true] := by
    rw [List.append_nil, show 2*(n+2)=3+2*n+1 by omega, O_add,O_add]
    rfl
  rw [he] at h5
  have h12345 := join0 h1234 (by simpa [List.append_assoc] using h5)
  have h6 := finish (Z (2*n) ++ [true,false,true] ++ R)
  have h123456 := join0 h12345 (by
    rw [show 2*(n+2)=4+2*n by omega, Z_add]
    simpa [Z,List.append_assoc] using h6)
  rw [show 9+9*(2*n)+16+1+2*(n+2)+11=20*n+41 by omega] at h123456
  unfold family
  rw [show 2*n+1=1+2*n by omega, Z_add, show 2*(n+1)+1=3+2*n by omega,Z_add,
    show n+1=1+n by omega,O_add]
  simpa [R,Z,O,List.append_assoc] using h123456

theorem cover (B : Nat) : Cover (WeightedBound B) (FAR.fromCodes [7,4,11,20,13,2,17,16,10,19,24,4]) := by
  apply Cover.leaf
  intro m hm
  exact weighted_of_never B m (never_of_growth table family 18 (fun n => 20*n+41) entry (by intro n; omega) growth m hm)

#print axioms growth
#print axioms cover
end BB6.Agent2Raw132LC469
