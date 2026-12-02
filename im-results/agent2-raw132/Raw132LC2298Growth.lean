import FARCheck
import SweepPumping
import Agent46CanonicalCut
namespace BB6.Agent2Raw132LC2298
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def table := FAR.fromCodes [7,4,11,22,13,3,17,18,10,1,24,0]
def U : List Bool := [true,true,true]
def X : List Bool := [false,true,false]
def P : List Bool → Nat → List Bool
| _, 0 => []
| w, n+1 => w ++ P w n
theorem P_add (w : List Bool) (a b : Nat) : P w (a+b) = P w a ++ P w b := by
  induction a with
  | zero => simp [P]
  | succ a ih => rw [show a+1+b=a+b+1 by omega]; simp [P,ih,List.append_assoc]
theorem P_snoc (w : List Bool) (n : Nat) : P w n ++ w = P w (n+1) := by rw [P_add]; simp [P]
abbrev A (l r : List Bool) : Z0 := ⟨0,l,r⟩
theorem startPhase (L : List Bool) : run0 table 12 (A (false::(U++L)) []) = some (A (U++U++L) [true,true]) := by rfl
theorem left_one (L R : List Bool) : run0 table 3 (A (U++L) R) = some (A L (X++R)) := by rfl
theorem right_one (L R : List Bool) : run0 table 3 (A (false::L) (X++R)) = some (A (false::(U++L)) R) := by rfl
theorem left_sweep (n : Nat) (L R : List Bool) : run0 table (3*n) (A (P U n++L) R) = some (A L (P X n++R)) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h := join0 (left_one (P U n++L) R) (ih (X++R))
    rw [← List.append_assoc (P X n) X R,P_snoc] at h
    simpa only [P,List.append_assoc,show 3*(n+1)=3+3*n by omega] using h

theorem right_sweep (n : Nat) (L R : List Bool) : run0 table (3*n) (A (false::L) (P X n++R)) = some (A (false::(P U n++L)) R) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h := join0 (right_one L (P X n++R)) (ih (U++L))
    rw [← List.append_assoc (P U n) U L,P_snoc] at h
    simpa only [P,List.append_assoc,show 3*(n+1)=3+3*n by omega] using h

theorem turn1 (L : List Bool) : run0 table 3 (A (false::(U++L)) [true,true]) = some (A (U++L) [false,true,true]) := by rfl
theorem turn2 (L : List Bool) : run0 table 3 (A (false::(U++L)) [false,true,true]) = some (A (true::(U++U++L)) []) := by rfl
theorem turn3 (L R : List Bool) : run0 table 5 (A (true::false::L) (X++R)) = some (A (false::false::false::false::true::L) R) := by rfl

theorem commuteTrue (n : Nat) (L : List Bool) : true::(P U n++L)=P U n++true::L := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change true::true::true::true::(P U n++L)=true::true::true::(P U n++true::L)
    rw [ih]

theorem growth_return (n : Nat) (L : List Bool) :
  run0 table (18*n+62) (A (false::(P U (n+1)++[false,false,false]++L)) []) =
  some (A (false::(P U (n+2)++[false,false,false]++true::L)) []) := by
  have h := startPhase (P U n++false::false::false::L)
  have h1 := left_sweep (n+2) (false::false::false::L) [true,true]
  have h := join0 h (by simpa only [P,List.append_assoc] using h1)
  have h := join0 h (right_sweep (n+2) (false::false::L) [true,true])
  have h := join0 h (turn1 (P U (n+1)++false::false::L))
  have h2 := left_sweep (n+2) (false::false::L) [false,true,true]
  have h := join0 h (by simpa only [P,List.append_assoc] using h2)
  have h := join0 h (right_sweep (n+2) (false::L) [false,true,true])
  have h := join0 h (turn2 (P U (n+1)++false::L))
  have e : true::(U++U++(P U (n+1)++false::L)) = P U (n+3)++true::false::L := by
    change [true]++(P U (n+3)++false::L)=P U (n+3)++true::false::L
    exact commuteTrue (n+3) (false::L)
  rw [e] at h
  have h := join0 h (left_sweep (n+3) (true::false::L) [])
  have e : P X (n+3)++[] = X++P X (n+2) := by simp only [P,List.append_nil]
  rw [e] at h
  have h := join0 h (turn3 L (P X (n+2)))
  have h := join0 h (by simpa only [List.append_nil] using right_sweep (n+2) (false::false::false::true::L) [])
  rw [show 12+3*(n+2)+3*(n+2)+3+3*(n+2)+3*(n+2)+3+3*(n+3)+5+3*(n+2)=18*n+62 by omega] at h
  simp only [P,List.append_assoc] at h ⊢
  exact h

def family (n : Nat) := A (false::(P U (n+1)++[false,false,false]++List.replicate (n+1) true)) []
def cost (n : Nat) := 18*n+62
theorem first : run0 table 44 (A [] []) = some (family 0) := by rfl
theorem growth (n : Nat) : run0 table (cost n) (family n) = some (family (n+1)) := growth_return n (List.replicate (n+1) true)
theorem cover (B : Nat) : Cover (WeightedBound B) table := by
  apply Cover.leaf
  intro m hm
  exact weighted_of_never B m (never_of_growth table family 44 cost first (by intro n; unfold cost; omega) growth m hm)
#print axioms first
#print axioms growth
#print axioms cover
end BB6.Agent2Raw132LC2298
