import SweepPumping
import WeightedTNF
import FARCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent43Raw54ZeroLA
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay

/-- 1RB---_1RC---_0RD---_1LD0LE_0RC0LA_------. -/
def p : PartialMachine := FAR.fromCodes [7,24,11,24,13,24,14,16,9,0,24,24]
abbrev A (L R : List Bool) : Z0 := ⟨0,L,R⟩
abbrev C (L R : List Bool) : Z0 := ⟨2,L,R⟩
abbrev D (L R : List Bool) : Z0 := ⟨3,L,R⟩
abbrev F : List Bool := [false]
abbrev T : List Bool := [true]
abbrev FF : List Bool := [false,false]
abbrev TT : List Bool := [true,true]

theorem oneRight (L R : List Bool) :
    run0 p 3 (C (F++L) (T++R)) = some (C (F++F++L) R) := by rfl

theorem oneLeft (L R : List Bool) :
    run0 p 1 (D (F++L) R) = some (D L (T++R)) := by rfl

def sect (k : Nat) : Z0 := A [] (FF++rep T k)

theorem return_section (k : Nat) :
    run0 p (4*k+7) (sect k) = some (sect (k+2)) := by
  have h₀ : run0 p 2 (sect k) = some (C (F++TT) (rep T k)) := by rfl
  have h₁ : run0 p (3*k) (C (F++TT) (rep T k)) =
      some (C (F++rep F k++TT) []) := by
    simpa only [List.nil_append,List.append_nil] using
      sweepR p 2 F [] T F 3 oneRight k TT []
  have h₂ : run0 p 1 (C (F++rep F k++TT) []) =
      some (D (rep F (k+2)++TT) []) := by rfl
  have h₃ : run0 p (k+2) (D (rep F (k+2)++TT) []) =
      some (D TT (rep T (k+2))) := by
    simpa only [List.nil_append,List.append_nil,Nat.one_mul] using
      sweepL p 3 [] [] F T 1 oneLeft (k+2) TT []
  have h₄ : run0 p 2 (D TT (rep T (k+2))) = some (sect (k+2)) := by rfl
  simpa only [show 2+3*k+1+(k+2)+2=4*k+7 by omega] using
    join0 (join0 (join0 (join0 h₀ h₁) h₂) h₃) h₄

def family (n : Nat) : Z0 := sect (2*n+2)

theorem seed : run0 p 7 (A [] []) = some (family 0) := by rfl

theorem growth (n : Nat) : run0 p (8*n+15) (family n) = some (family (n+1)) := by
  simpa only [family,show 4*(2*n+2)+7=8*n+15 by omega,
    show 2*n+2+2=2*(n+1)+2 by omega] using return_section (2*n+2)

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p family 7 (fun n => 8*n+15) seed (fun n => by omega) growth m hm

theorem cover (B : Nat) : Cover (WeightedBound B) p :=
  Cover.leaf p (fun m hm => weighted_never B m (never m hm))

#print axioms return_section
#print axioms never
#print axioms cover
end BB6.Agent43Raw54ZeroLA
