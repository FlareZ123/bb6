import FARCheck
import SweepPumping
import Agent46CanonicalCut
namespace BB6.Agent2Raw132LC1435
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def table := FAR.fromCodes [7,16,11,5,13,20,17,23,10,24,2,1]
def X : List Bool := [true,false]
def Y : List Bool := [false,true]
def P : List Bool → Nat → List Bool
| _, 0 => []
| w, n+1 => w ++ P w n
theorem P_add (w : List Bool) (a b : Nat) : P w (a+b) = P w a ++ P w b := by
  induction a with
  | zero => simp [P]
  | succ a ih => rw [show a+1+b=a+b+1 by omega]; simp [P,ih,List.append_assoc]
theorem P_snoc (w : List Bool) (n : Nat) : P w n ++ w = P w (n+1) := by rw [P_add]; simp [P]
theorem P_comm (w : List Bool) (a b : Nat) : P w a ++ P w b = P w b ++ P w a := by rw [← P_add,← P_add,Nat.add_comm]
abbrev A (l r : List Bool) : Z0 := ⟨0,l,r⟩
theorem startPhase (L R : List Bool) : run0 table 5 (A (false::L) ([true,false,true]++R)) = some (A ([false,false]++Y++L) R) := by rfl
theorem right_one (L R : List Bool) : run0 table 4 (A ([false,false]++L) (Y++R)) = some (A ([false,false]++X++L) R) := by rfl
theorem right_sweep (n : Nat) (L R : List Bool) : run0 table (4*n) (A ([false,false]++L) (P Y n++R)) = some (A ([false,false]++P X n++L) R) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h := join0 (right_one L (P Y n++R)) (ih (X++L))
    rw [show 4*(n+1)=4+4*n by omega]
    have e : P X n ++ X ++ L = X ++ P X n ++ L := by rw [P_snoc]; rfl
    simp only [List.append_assoc] at h
    rw [← List.append_assoc (P X n) X L,e] at h
    simpa only [P,List.append_assoc] using h

theorem turn (L : List Bool) : run0 table 14 (A ([false,false]++L) [true]) = some (A (P X 3++L) [true,true]) := by rfl
theorem left_one (L R : List Bool) : run0 table 4 (A (P X 2++L) R) = some (A L (P X 2++R)) := by rfl
theorem left_sweep (n : Nat) (L R : List Bool) : run0 table (4*n) (A (P X (2*n)++L) R) = some (A L (P X (2*n)++R)) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h := join0 (left_one (P X (2*n)++L) R) (ih (P X 2++R))
    rw [show 4*(n+1)=4+4*n by omega,show 2*(n+1)=2+2*n by omega,P_add]
    rw [← List.append_assoc (P X (2*n)) (P X 2) R,P_comm X (2*n) 2] at h
    simpa only [List.append_assoc] using h

theorem rotate (n : Nat) : true::P Y n = P X n ++ [true] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change true::false::true::P Y n = X++P X n++[true]
    rw [List.append_assoc]
    change X++(true::P Y n)=X++(P X n++[true])
    rw [ih]

theorem growth_return (k : Nat) (L : List Bool) :
  run0 table (12*k+43) (A (false::L) (P X (2*k+4)++[true,true])) =
  some (A (Y++L) (P X (2*k+6)++[true,true])) := by
  have h := join0 (startPhase L (P Y (2*k+3)++[true])) (right_sweep (2*k+3) (Y++L) [true])
  have h := join0 h (turn (P X (2*k+3)++(Y++L)))
  have e : P X 3++(P X (2*k+3)++(Y++L)) = P X (2*(k+3))++(Y++L) := by
    rw [← List.append_assoc,← P_add,show 3+(2*k+3)=2*(k+3) by omega]
  rw [e] at h
  have h := join0 h (left_sweep (k+3) (Y++L) [true,true])
  rw [show 5+4*(2*k+3)+14+4*(k+3)=12*k+43 by omega, show 2*(k+3)=2*k+6 by omega] at h
  have e : [true,false,true]++(P Y (2*k+3)++[true]) = P X (2*k+4)++[true,true] := by
    change X++((true::P Y (2*k+3))++[true]) = P X (2*k+4)++[true,true]
    rw [rotate]
    rw [show 2*k+4=(2*k+3)+1 by omega]
    simp only [P,List.append_assoc]
    rfl
  rw [e] at h
  exact h

def family (n : Nat) := A (false::(List.replicate n true ++ [true,false,true,false,false,true])) (P X (2*n+4)++[true,true])
def cost (n : Nat) := 12*n+43
theorem first : run0 table 89 (A [] []) = some (family 0) := by rfl
theorem growth (n : Nat) : run0 table (cost n) (family n) = some (family (n+1)) := by
  have h := growth_return n (List.replicate n true ++ [true,false,true,false,false,true])
  unfold cost family
  rw [show 2*(n+1)+4=2*n+6 by omega]
  exact h
theorem cover (B : Nat) : Cover (WeightedBound B) table := by
  apply Cover.leaf
  intro m hm
  exact weighted_of_never B m (never_of_growth table family 89 cost first (by intro n; unfold cost; omega) growth m hm)
#print axioms first
#print axioms growth
#print axioms cover
end BB6.Agent2Raw132LC1435
