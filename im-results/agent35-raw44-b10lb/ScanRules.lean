import ScanInvariant
namespace BB6Coverage.Agent35.ScanRules
open BB6Coverage Agent31Pump ScanInvariant
abbrev z := false
abbrev o := true

def Scan (p : PartialMachine) (w out : Bits) : Prop :=
  ∀ L : Bits, ∃ k, run0 p k ⟨1,z::L,w⟩ = some ⟨1,L,out⟩

theorem recRule (p : PartialMachine) (x y pre post : Bits) (a b : Nat)
    (h₁ : ∀ L R : Bits, run0 p a ⟨1,z::L,x++R⟩ = some ⟨1,z::(pre++L),y++R⟩)
    (h₂ : ∀ L R : Bits, run0 p b ⟨1,pre++L,R⟩ = some ⟨1,L,post++R⟩)
    (w out : Bits) (h : Scan p (y++w) out) : Scan p (x++w) (post++out) := by
  intro L
  obtain ⟨k,hk⟩ := h (pre++L)
  exact ⟨a+k+b,join0 (join0 (h₁ L w) hk) (h₂ L out)⟩

theorem emit_n (d : DFA) (n q : Nat) (w : Bits) (out : Out)
    (h : emit d ⟨n,q⟩ w = some out) (hs : out.skip = 0) :
    ∃ tail, w = List.replicate n false ++ tail ∧ out.q = d.run q tail := by
  induction n generalizing w with
  | zero =>
    rw [emit_zero] at h
    have he := Option.some.inj h
    subst out
    exact ⟨w,rfl,rfl⟩
  | succ n ih =>
    cases w with
    | nil => simp [emit] at h; subst out; simp at hs
    | cons a w =>
      cases a
      · have hh : emit d ⟨n,q⟩ w = some out := h
        obtain ⟨tail,rfl,hq⟩ := ih w hh
        exact ⟨tail,rfl,hq⟩
      · simp [emit] at h

end BB6Coverage.Agent35.ScanRules
