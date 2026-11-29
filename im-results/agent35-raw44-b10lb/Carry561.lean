import SweepPumping
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000

namespace BB6Coverage.Agent35.Raw44Carry561
open BB6Coverage Agent31Pump

/-- Raw44 B1=0LB hard leaf 561. A1 is the only unassigned transition. -/
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,false => some (some ⟨false,true,3⟩)
  | 4,true => some (some ⟨false,true,5⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | 5,true => some (some ⟨false,true,3⟩)
  | _,_ => none
abbrev Bits := List Bool
abbrev o := true
abbrev z := false
def U : Bits := [o,o,o]
def P : Bits := [o,z,o]
def C1 (L R : Bits) : Z0 := ⟨2,o::L,R⟩
def C0 (L R : Bits) : Z0 := ⟨2,z::L,R⟩
def B1 (L R : Bits) : Z0 := ⟨1,o::L,R⟩
inductive W where
  | nil
  | single (k : Nat) (w : W)
  | double (k : Nat) (w : W)
def enc : W → Bits
  | .nil => []
  | .single k w => z::z::o::(rep U (k+1) ++ enc w)
  | .double k w => z::z::z::(rep U (k+1) ++ enc w)
def inc : W → W
  | .nil => .single 0 .nil
  | .single k w => .double k (inc w)
  | .double k w => .single (k+1) w

theorem fwd1 (L R : Bits) : run0 table 5 (C1 L (U++R)) = some (C1 (P++L) R) := rfl
theorem fwd (n : Nat) (L R : Bits) : run0 table (5*n) (C1 L (rep U n++R)) = some (C1 (rep P n++L) R) :=
  sweepR table 2 [o] [] U P 5 fwd1 n L R
theorem back1 (L R : Bits) : run0 table 7 (C0 ([o,o]++P++L) (z::R)) = some (C0 ([o,o]++L) (z::(U++R))) := rfl
theorem back (n : Nat) (L R : Bits) : run0 table (7*n) (C0 ([o,o]++rep P n++L) (z::R)) = some (C0 ([o,o]++L) (z::(rep U n++R))) :=
  sweepL table 2 [z,o,o] [z] P U 7 back1 n L R
theorem singleTurn (L R : Bits) : run0 table 10 (C1 (P++L) (z::z::R)) = some (C1 ([o,o,o]++L) ([o,o]++R)) := rfl
theorem doubleTurn (L R : Bits) : run0 table 22 (C1 (P++P++L) (z::z::z::R)) = some (C0 ([o,o]++L) ([z,z,z,o,o,o,o]++R)) := rfl
theorem nilTurn (L : Bits) : run0 table 22 (C1 (P++P++L) []) = some (C0 ([o,o]++L) [z,z,z,o,o,o,o]) := rfl
theorem unwind (L R : Bits) : run0 table 10 (C0 ([o,o,o,o,o]++P++L) (z::R)) = some (C0 ([o,o]++L) ([z,z,z,z]++U++R)) := rfl

def scanCost : W → Nat → Nat
  | .nil,j => 5*(j+2)+22+7*j
  | .double _ _,j => 5*(j+2)+22+7*j
  | .single k w,j => 5*(j+2)+10+scanCost w k+10+7*j

theorem scan (w : W) (j : Nat) (L : Bits) :
    run0 table (scanCost w j) (C1 L (rep U (j+2)++enc w)) =
      some (C0 ([o,o]++L) (z::(rep U j++enc (inc w)))) := by
  induction w generalizing j L with
  | nil =>
    have h₁ := fwd (j+2) L []
    have h₂ := nilTurn (rep P j++L)
    have h₃ := back j L (enc (.single 0 .nil))
    have h₁' : run0 table (5*(j+2)) (C1 L (rep U (j+2)++enc .nil)) = some (C1 (P++P++rep P j++L) []) := by
      simpa only [enc,rep,U,List.append_assoc,List.cons_append,List.nil_append] using h₁
    have h₂' : run0 table 22 (C1 (P++P++rep P j++L) []) = some (C0 ([o,o]++rep P j++L) (z::enc (.single 0 .nil))) := by
      simpa only [enc,rep,U,List.append_assoc,List.cons_append,List.nil_append] using h₂
    exact join0 (join0 h₁' h₂') h₃
  | double k w ih =>
    have h₁ := fwd (j+2) L (enc (.double k w))
    have h₂ := doubleTurn (rep P j++L) (rep U (k+1)++enc w)
    have h₃ := back j L (enc (inc (.double k w)))
    have h₁' : run0 table (5*(j+2)) (C1 L (rep U (j+2)++enc (.double k w))) = some (C1 (P++P++rep P j++L) (enc (.double k w))) := by
      simpa only [rep,List.append_assoc] using h₁
    have h₂' : run0 table 22 (C1 (P++P++rep P j++L) (enc (.double k w))) = some (C0 ([o,o]++rep P j++L) (z::enc (inc (.double k w)))) := by
      simpa only [inc,enc,rep,U,List.append_assoc,List.cons_append,List.nil_append] using h₂
    exact join0 (join0 h₁' h₂') h₃
  | single k w ih =>
    have h₁ := fwd (j+2) L (enc (.single k w))
    have h₂ := singleTurn (P++rep P j++L) (o::(rep U (k+1)++enc w))
    have h₃ := ih k ([o,o,o]++P++rep P j++L)
    have h₄ := unwind (rep P j++L) (rep U k++enc (inc w))
    have h₅ := back j L (enc (inc (.single k w)))
    have h₁' : run0 table (5*(j+2)) (C1 L (rep U (j+2)++enc (.single k w))) = some (C1 (P++P++rep P j++L) (enc (.single k w))) := by
      simpa only [rep,List.append_assoc] using h₁
    have h₂' : run0 table 10 (C1 (P++P++rep P j++L) (enc (.single k w))) = some (C1 ([o,o,o]++P++rep P j++L) (rep U (k+2)++enc w)) := by
      simpa only [enc,rep,U,List.append_assoc,List.cons_append,List.nil_append] using h₂
    have h₃' : run0 table (scanCost w k) (C1 ([o,o,o]++P++rep P j++L) (rep U (k+2)++enc w)) = some (C0 ([o,o,o,o,o]++P++rep P j++L) (z::(rep U k++enc (inc w)))) := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using h₃
    have h₄' : run0 table 10 (C0 ([o,o,o,o,o]++P++rep P j++L) (z::(rep U k++enc (inc w)))) = some (C0 ([o,o]++rep P j++L) (z::enc (inc (.single k w)))) := by
      simpa only [inc,enc,rep,U,List.append_assoc,List.cons_append,List.nil_append] using h₄
    exact join0 (join0 (join0 (join0 h₁' h₂') h₃') h₄') h₅

def stage (n : Nat) (w : W) : Z0 := C0 [o] ([z,z,z,z,o]++rep U (n+2)++enc w)
theorem prep (R : Bits) : run0 table 32 (C0 [o] ([z,z,z,z,o,o,o,o]++R)) = some (C1 [o,o,o,o,o] ([o,o,o,o,o,o]++R)) := rfl
theorem finish (R : Bits) : run0 table 11 (C0 [o,o,o,o,o,o,o] (z::R)) = some (C0 [o] ([z,z,z,z,z]++U++R)) := rfl
theorem adjust (R : Bits) : run0 table 45 (C0 [o] ([z,z,z,z,z]++U++R)) = some (C0 [o] ([z,z,z,z,o,o,o,o,o,o,o]++R)) := rfl
def stageCost (n : Nat) (w : W) : Nat := 32+scanCost w (n+1)+11+45
theorem grow (n : Nat) (w : W) : run0 table (stageCost n w) (stage n w) = some (stage (n+1) (inc w)) := by
  have h₁ := prep (rep U (n+1)++enc w)
  have h₂ := scan w (n+1) [o,o,o,o,o]
  have h₃ := finish (rep U (n+1)++enc (inc w))
  have h₄ := adjust (rep U (n+1)++enc (inc w))
  have h₁' : run0 table 32 (stage n w) = some (C1 [o,o,o,o,o] (rep U (n+1+2)++enc w)) := by
    simpa only [stage,rep,U,List.append_assoc,List.cons_append,List.nil_append] using h₁
  have h₂' : run0 table (scanCost w (n+1)) (C1 [o,o,o,o,o] (rep U (n+1+2)++enc w)) = some (C0 [o,o,o,o,o,o,o] (z::(rep U (n+1)++enc (inc w)))) := h₂
  have h₄' : run0 table 45 (C0 [o] ([z,z,z,z,z]++U++(rep U (n+1)++enc (inc w)))) = some (stage (n+1) (inc w)) := by
    simpa only [stage,rep,U,List.append_assoc,List.cons_append,List.nil_append] using h₄
  exact join0 (join0 (join0 h₁' h₂') h₃) h₄'

def word : Nat → W
  | 0 => .double 0 (.double 4 .nil)
  | n+1 => inc (word n)
def family (n : Nat) : Z0 := stage (n+1) (word n)
def cost (n : Nat) : Nat := stageCost (n+1) (word n)
theorem first : run0 table 591 ⟨0,[],[]⟩ = some (family 0) := by decide +kernel
theorem growth (n : Nat) : run0 table (cost n) (family n) = some (family (n+1)) := by
  exact grow (n+1) (word n)
theorem positive (n : Nat) : 0 < cost n := by unfold cost stageCost; omega
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 591 cost first positive growth m hm
#print axioms never
#print axioms growth
end BB6Coverage.Agent35.Raw44Carry561
