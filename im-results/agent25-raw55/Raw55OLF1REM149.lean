import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent9Raw55OLF1RE.M149
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,1⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨false,false,0⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨true,true,4⟩)
  | 5,true => some (some ⟨false,false,4⟩)
  | _,_ => none

abbrev A : Fin 6 := 0
abbrev z := false
abbrev o := true
abbrev S : List Bool := [z,z,o]
abbrev T : List Bool := [z,o]
abbrev U : List Bool := [z,o,z,o,z,o]
abbrev V : List Bool := [z,z,z,z,z,z,z,z,o]
abbrev W : List Bool := [z,o,z,z,z,z,z,o]
abbrev X : List Bool := [z,z,z,z,o,z,o]
abbrev R2 : List Bool := [o,o,z]
abbrev R8 : List Bool := [o,o,o,o,o,o,o,o,z]
abbrev E2 : List Bool := [o,o]
abbrev E8 : List Bool := [o,o,o,o,o,o,o,o]

/-- Exact regular grammar: U and X are terminal or followed by a marker S;
    T is terminal. V and W may precede any word. -/
inductive Word where
  | nil
  | s (w : Word)
  | t
  | uEnd
  | u (w : Word)
  | v (w : Word)
  | w (w : Word)
  | xEnd
  | x (w : Word)

def code : Word → List Bool
  | .nil => []
  | .s w => S++code w
  | .t => T
  | .uEnd => U
  | .u w => U++S++code w
  | .v w => V++code w
  | .w w => W++code w
  | .xEnd => X
  | .x w => X++S++code w

def next : Word → Word
  | .nil => .s .t
  | .s w => .s (next w)
  | .t => .xEnd
  | .uEnd => .v .t
  | .u w => .v (next w)
  | .v w => .s (.w w)
  | .w w => .x w
  | .xEnd => .s .uEnd
  | .x w => .s (.u w)

def Live (a b : Z0) := ∃ k, 0 < k ∧ run0 table k a = some b
theorem joinLive {a b c : Z0} (h : Live a b) (g : Live b c) : Live a c := by
  obtain ⟨n,hn,h⟩ := h
  obtain ⟨k,hk,g⟩ := g
  exact ⟨n+k,by omega,join0 h g⟩

def inner (L R : List Bool) : Z0 := ⟨A,z::z::L,R⟩
def outer (R : List Bool) : Z0 := ⟨A,[],R⟩

theorem enterS (L R : List Bool) : Live (inner L (S++z::R)) (inner (R2++L) (z::R)) := ⟨5,by decide,rfl⟩
theorem enterU (L R : List Bool) : Live (inner L (U++S++z::R)) (inner (R8++L) (z::R)) := ⟨11,by decide,rfl⟩
theorem leaveS (L R : List Bool) : Live ⟨A,R2++L,R⟩ ⟨A,L,S++R⟩ := ⟨3,by decide,rfl⟩
theorem leaveU (L R : List Bool) : Live ⟨A,R8++L,R⟩ ⟨A,L,V++R⟩ := ⟨9,by decide,rfl⟩
theorem innerV (L R : List Bool) : Live (inner L (V++R)) ⟨A,L,S++W++R⟩ := ⟨12,by decide,rfl⟩
theorem innerW (L R : List Bool) : Live (inner L (W++R)) ⟨A,L,X++S++R⟩ := ⟨16,by decide,rfl⟩
theorem innerX (L R : List Bool) : Live (inner L (X++R)) ⟨A,L,S++U++R⟩ := ⟨12,by decide,rfl⟩

theorem codeHead (w : Word) (hw : w ≠ .nil) : ∃ R, code w = z::R := by
  cases w <;> first | exact ⟨_,rfl⟩ | contradiction

theorem innerAdvance (w : Word) (L : List Bool) : Live (inner L (code w)) ⟨A,L,code (next w)⟩ := by
  induction w generalizing L with
  | nil => exact ⟨12,by decide,rfl⟩
  | t => exact ⟨16,by decide,rfl⟩
  | uEnd => exact ⟨24,by decide,rfl⟩
  | xEnd => exact innerX L []
  | v w ih => exact innerV L (code w)
  | w w ih => exact innerW L (code w)
  | x w ih => exact innerX L (S++code w)
  | s w ih =>
    by_cases hw : w = .nil
    · subst w; exact ⟨20,by decide,rfl⟩
    · obtain ⟨R,hR⟩ := codeHead w hw
      have h1 := enterS L R
      have h2 := ih (R2++L)
      rw [hR] at h2
      have H := joinLive (joinLive h1 h2) (leaveS L (code (next w)))
      rw [← hR] at H
      exact H
  | u w ih =>
    by_cases hw : w = .nil
    · subst w; exact ⟨32,by decide,rfl⟩
    · obtain ⟨R,hR⟩ := codeHead w hw
      have h1 := enterU L R
      have h2 := ih (R8++L)
      rw [hR] at h2
      have H := joinLive (joinLive h1 h2) (leaveU L (code (next w)))
      rw [← hR] at H
      exact H

theorem outerEnterS (R : List Bool) : Live (outer (S++z::R)) (inner E2 (z::R)) := ⟨5,by decide,rfl⟩
theorem outerEnterU (R : List Bool) : Live (outer (U++S++z::R)) (inner E8 (z::R)) := ⟨11,by decide,rfl⟩
theorem outerLeaveS (R : List Bool) : Live ⟨A,E2,R⟩ (outer (S++R)) := ⟨3,by decide,rfl⟩
theorem outerLeaveU (R : List Bool) : Live ⟨A,E8,R⟩ (outer (V++R)) := ⟨9,by decide,rfl⟩
theorem outerV (R : List Bool) : Live (outer (V++R)) (outer (S++W++R)) := ⟨12,by decide,rfl⟩
theorem outerW (R : List Bool) : Live (outer (W++R)) (outer (X++S++R)) := ⟨16,by decide,rfl⟩
theorem outerX (R : List Bool) : Live (outer (X++R)) (outer (S++U++R)) := ⟨12,by decide,rfl⟩

theorem advance (w : Word) : Live (outer (code w)) (outer (code (next w))) := by
  cases w with
  | nil => exact ⟨12,by decide,rfl⟩
  | t => exact ⟨16,by decide,rfl⟩
  | uEnd => exact ⟨24,by decide,rfl⟩
  | xEnd => exact outerX []
  | v w => exact outerV (code w)
  | w w => exact outerW (code w)
  | x w => exact outerX (S++code w)
  | s w =>
    by_cases hw : w = .nil
    · subst w; exact ⟨20,by decide,rfl⟩
    · obtain ⟨R,hR⟩ := codeHead w hw
      have h1 := outerEnterS R
      have h2 := innerAdvance w E2
      rw [hR] at h2
      have H := joinLive (joinLive h1 h2) (outerLeaveS (code (next w)))
      rw [← hR] at H
      exact H
  | u w =>
    by_cases hw : w = .nil
    · subst w; exact ⟨32,by decide,rfl⟩
    · obtain ⟨R,hR⟩ := codeHead w hw
      have h1 := outerEnterU R
      have h2 := innerAdvance w E8
      rw [hR] at h2
      have H := joinLive (joinLive h1 h2) (outerLeaveU (code (next w)))
      rw [← hR] at H
      exact H

def word : Nat → Word
  | 0 => .nil
  | n+1 => next (word n)
def frame (n : Nat) : Z0 := outer (code (word n))
noncomputable def cost (n : Nat) := Classical.choose (advance (word n))
theorem positive (n : Nat) : 0 < cost n := (Classical.choose_spec (advance (word n))).1
theorem growth (n : Nat) : run0 table (cost n) (frame n) = some (frame (n+1)) := (Classical.choose_spec (advance (word n))).2
theorem first : run0 table 0 ⟨0,[],[]⟩ = some (frame 0) := rfl
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table frame 0 cost first positive growth m hm
#print axioms innerAdvance
#print axioms advance
#print axioms growth
#print axioms never
end BB6.Agent9Raw55OLF1RE.M149
