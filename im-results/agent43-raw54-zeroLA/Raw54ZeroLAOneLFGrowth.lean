import SweepPumping
import WeightedTNF
import FARCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent43Raw54OneLFGrowth
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay

/-- 1RB1LE_1RC1RA_0RD0LD_1LD0LE_1LF0LA_---0RB. F0 is the only hole. -/
def p : PartialMachine := FAR.fromCodes [7,18,11,3,13,12,14,16,22,0,24,5]
abbrev A (L R : List Bool) : Z0 := ⟨0,L,R⟩
abbrev F : List Bool := [false]
abbrev T : List Bool := [true]
abbrev TT : List Bool := [true,true]
abbrev FT : List Bool := [false,true]
abbrev TF : List Bool := [true,false]
abbrev marker : List Bool := [true,false,true]

inductive Digit where
  | zero | one | two
  deriving DecidableEq, Repr

def digit : Digit → List Bool
  | .zero => [false,false,false]
  | .one => [false,true,true]
  | .two => [false,false,true]

def encode : List Digit → List Bool
  | [] => []
  | d::ds => digit d ++ encode ds

def inc : List Digit → List Digit
  | [] => [.one]
  | .zero::ds => .one::ds
  | .one::ds => .two::ds
  | .two::ds => .zero::inc ds

def cost : List Digit → Nat
  | [] => 7
  | .zero::_ => 7
  | .one::_ => 5
  | .two::ds => 18+cost ds

theorem inc_nonempty (ds : List Digit) : inc ds ≠ [] := by
  cases ds with
  | nil => simp [inc]
  | cons d ds => cases d <;> simp [inc]

/-- Consume one alternating pair, moving two ones onto the left stack. -/
theorem scan_pair (L R : List Bool) :
    run0 p 2 (A (F++L) (TF++R)) = some (A (F++TT++L) R) := by rfl

theorem scan_end (L : List Bool) (ds : List Digit) :
    run0 p 2 (A (F++L) (T++(if ds=[] then [] else F++encode ds))) =
      some (A (F++TT++L) (encode ds)) := by
  cases ds <;> rfl

/-- Exact primitive increments, valid for arbitrary untouched tape tails. -/
theorem inc_empty (L : List Bool) :
    run0 p 7 (A (F++T++L) []) = some (A (T++L) (F++digit .one)) := by rfl

theorem inc_zero (L R : List Bool) :
    run0 p 7 (A (F++T++L) (digit .zero++R)) =
      some (A (T++L) (F++digit .one++R)) := by rfl

theorem inc_one (L R : List Bool) :
    run0 p 5 (A (F++T++L) (digit .one++R)) =
      some (A (T++L) (F++digit .two++R)) := by rfl

theorem carry_in (L R : List Bool) :
    run0 p 7 (A (F++T++L) (digit .two++R)) =
      some (A (F++T++F++T++T++L) R) := by rfl

theorem carry_out (L R : List Bool) :
    run0 p 11 (A (T++F++T++T++L) (F++R)) =
      some (A (T++L) (F++digit .zero++R)) := by rfl

/-- Unbounded ternary carry: finite for every digit list, with exact cost. -/
theorem increment (ds : List Digit) (L : List Bool) :
    run0 p (cost ds) (A (F++T++L) (encode ds)) =
      some (A (T++L) (F++encode (inc ds))) := by
  induction ds generalizing L with
  | nil => exact inc_empty L
  | cons d ds ih =>
    cases d with
    | zero => exact inc_zero L (encode ds)
    | one => exact inc_one L (encode ds)
    | two =>
      have h₀ := carry_in L (encode ds)
      have h₁ := ih (F++T++T++L)
      have h₂ := carry_out L (encode (inc ds))
      have h₀' : run0 p 7 (A (F++T++L) (digit .two++encode ds)) =
          some (A (F++T++(F++T++T++L)) (encode ds)) := by
        simpa only [List.append_assoc] using h₀
      have h₁' : run0 p (cost ds) (A (F++T++(F++T++T++L)) (encode ds)) =
          some (A (T++F++T++T++L) (F++encode (inc ds))) := by
        simpa only [List.append_assoc] using h₁
      simpa only [cost,encode,inc,List.append_assoc,show 7+cost ds+11=18+cost ds by omega] using
        join0 (join0 h₀' h₁') h₂

/-- Sweep left over a pair of ones, restoring one alternating pair. -/
theorem restore_pair (L R : List Bool) :
    run0 p 2 (A (TT++L) R) = some (A L (FT++R)) := by rfl

/-- The left marker regenerates itself and adds one alternating pair.
    This is a fixed 25-step local calculation, uniform in the right tail. -/
theorem extend (R : List Bool) :
    run0 p 25 (A marker (FT++R)) = some (A (F++marker) (T++FT++R)) := by rfl

def suffix (ds : List Digit) : List Bool := if ds=[] then [] else F++encode ds

def sect (k : Nat) (ds : List Digit) : Z0 :=
  A (F++marker) (T++rep FT k++suffix ds)

def returnCost (k : Nat) (ds : List Digit) : Nat := 4*(k+1)+cost ds+25

theorem return_section (k : Nat) (ds : List Digit) :
    run0 p (returnCost k ds) (sect k ds) = some (sect (k+1) (inc ds)) := by
  have hrot : T++rep FT k = rep TF k++T := by
    exact rotate true F k
  have h₀ : run0 p (2*k) (sect k ds) =
      some (A (F++rep TT k++marker) (T++suffix ds)) := by
    unfold sect
    rw [hrot, List.append_assoc]
    simpa only [List.nil_append] using sweepR p 0 F [] TF TT 2 scan_pair k marker (T++suffix ds)
  have h₁ := scan_end (rep TT k++marker) ds
  have h₁' : run0 p 2 (A (F++rep TT k++marker) (T++suffix ds)) =
      some (A (F++rep TT (k+1)++marker) (encode ds)) := by
    simpa only [suffix,rep,List.append_assoc] using h₁
  have h₂ := increment ds (T++rep TT k++marker)
  have h₂' : run0 p (cost ds) (A (F++rep TT (k+1)++marker) (encode ds)) =
      some (A (rep TT (k+1)++marker) (F++encode (inc ds))) := by
    simpa only [rep,List.append_assoc,List.cons_append,List.nil_append] using h₂
  have h₃ : run0 p (2*(k+1)) (A (rep TT (k+1)++marker) (F++encode (inc ds))) =
      some (A marker (rep FT (k+1)++F++encode (inc ds))) := by
    simpa only [List.nil_append,List.append_assoc] using
      sweepL p 0 [] [] TT FT 2 restore_pair (k+1) marker (F++encode (inc ds))
  have h₄ := extend (rep FT k++F++encode (inc ds))
  have h₄' : run0 p 25 (A marker (rep FT (k+1)++F++encode (inc ds))) =
      some (sect (k+1) (inc ds)) := by
    simpa only [sect,suffix,if_neg (inc_nonempty ds),rep,List.append_assoc] using h₄
  have H := join0 (join0 (join0 (join0 h₀ h₁') h₂') h₃) h₄'
  simpa only [returnCost,show 2*k+2+cost ds+2*(k+1)+25=4*(k+1)+cost ds+25 by omega] using H

def counter : Nat → List Digit
  | 0 => []
  | n+1 => inc (counter n)

def family (n : Nat) : Z0 := sect n (counter n)

theorem seed : run0 p 14 (A [] []) = some (family 0) := by rfl

theorem growth (n : Nat) : run0 p (returnCost n (counter n)) (family n) = some (family (n+1)) := by
  exact return_section n (counter n)

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p family 14 (fun n => returnCost n (counter n)) seed
    (fun n => by unfold returnCost; omega) growth m hm

theorem cover (B : Nat) : Cover (WeightedBound B) p :=
  Cover.leaf p (fun m hm => weighted_never B m (never m hm))

#print axioms increment
#print axioms return_section
#print axioms never
#print axioms cover
end BB6.Agent43Raw54OneLFGrowth
