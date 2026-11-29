import Raw44Scan679
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace BB6Coverage.Agent35.Raw44ScannerFamily
open BB6Coverage Agent31Pump BB6Coverage.Agent35.ScanInvariant BB6Coverage.Agent35.ScanRules
open BB6Coverage.Agent16.Raw44Scan679 hiding table sem tick_sound finish_sound closed wrap first never

/-- Three siblings share the same scanner language and output transduction;
    only five local trace costs depend on the A1 instruction. -/
inductive Kind where
  | m678 | m680 | m683
  deriving DecidableEq

def table (kind : Kind) : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,true => some (some (match kind with
      | .m678 => ⟨false,false,4⟩
      | .m680 => ⟨true,false,2⟩
      | .m683 => ⟨true,true,2⟩))
  | _,_ => BB6Coverage.Agent16.Raw44Scan679.table s

def wrapCost : Kind → Nat
  | .m678 => 67
  | .m680 => 63
  | .m683 => 59

def entryCost : Kind → Nat
  | .m678 => 78
  | .m680 => 76
  | .m683 => 74

variable (kind : Kind)
theorem rule1110000 (w out : Bits) (h : Scan (table kind) ([]++w) out) : Scan (table kind) ([o,o,o,z,z,z,z]++w) ([z,z,z,z,o,o,o]++out) := by
  cases kind <;> exact recRule _ [o,o,o,z,z,z,z] [] [o,o,z,o,o,o,o] [z,z,z,z,o,o,o] 7 11 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule00 (w : Bits) : Scan (table kind) ([z,z]++w) ([o,o,o]++w) := by
  intro L; cases kind <;> exact ⟨5,rfl⟩
theorem rule11111100 (w : Bits) : Scan (table kind) ([o,o,o,o,o,o,z,z]++w) ([z,z,z,z,z,z,o,o,o]++w) := by
  intro L; cases kind <;> exact ⟨17,rfl⟩
theorem rule11111101 (w out : Bits) (h : Scan (table kind) ([o]++w) out) : Scan (table kind) ([o,o,o,o,o,o,z,o]++w) ([z,z,z,z,z,z,z]++out) := by
  cases kind <;> exact recRule _ [o,o,o,o,o,o,z,o] [o] [o,o,o,o,o,o,o] [z,z,z,z,z,z,z] 9 7 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule1111111110000 (w out : Bits) (h : Scan (table kind) ([]++w) out) : Scan (table kind) ([o,o,o,o,o,o,o,o,o,z,z,z,z]++w) ([z,z,z,z,z,z,z,z,z,z,o,o,o]++out) := by
  cases kind <;> exact recRule _ [o,o,o,o,o,o,o,o,o,z,z,z,z] [] [o,o,z,o,o,o,o,o,o,o,o,o,o] [z,z,z,z,z,z,z,z,z,z,o,o,o] 13 17 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule1111111110001 (w out : Bits) (h : Scan (table kind) ([z,z,z]++w) out) : Scan (table kind) ([o,o,o,o,o,o,o,o,o,z,z,z,o]++w) ([z,z,z,z,z,z,z,z,z,z]++out) := by
  cases kind <;> exact recRule _ [o,o,o,o,o,o,o,o,o,z,z,z,o] [z,z,z] [o,o,o,o,o,o,o,o,o,o] [z,z,z,z,z,z,z,z,z,z] 16 10 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule1111111110011100 (w out : Bits) (h : Scan (table kind) ([z,z,z,o,o,o]++w) out) : Scan (table kind) ([o,o,o,o,o,o,o,o,o,z,z,o,o,o,z,z]++w) ([z,z,z,z,z,z,z,z,z,z]++out) := by
  cases kind with
  | m678 => exact recRule _ [o,o,o,o,o,o,o,o,o,z,z,o,o,o,z,z] [z,z,z,o,o,o] [o,o,o,o,o,o,o,o,o,o] [z,z,z,z,z,z,z,z,z,z] 26 10 (by intro L R; rfl) (by intro L R; rfl) w out h
  | m680 => exact recRule _ [o,o,o,o,o,o,o,o,o,z,z,o,o,o,z,z] [z,z,z,o,o,o] [o,o,o,o,o,o,o,o,o,o] [z,z,z,z,z,z,z,z,z,z] 24 10 (by intro L R; rfl) (by intro L R; rfl) w out h
  | m683 => exact recRule _ [o,o,o,o,o,o,o,o,o,z,z,o,o,o,z,z] [z,z,z,o,o,o] [o,o,o,o,o,o,o,o,o,o] [z,z,z,z,z,z,z,z,z,z] 22 10 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule1111111110011101 (w out : Bits) (h : Scan (table kind) ([o]++w) out) : Scan (table kind) ([o,o,o,o,o,o,o,o,o,z,z,o,o,o,z,o]++w) ([z,z,z,z,z,z,z,z,z,z,o,o,o,z,z]++out) := by
  cases kind with
  | m678 => exact recRule _ [o,o,o,o,o,o,o,o,o,z,z,o,o,o,z,o] [o] [o,o,o,o,z,o,o,o,o,o,o,o,o,o,o] [z,z,z,z,z,z,z,z,z,z,o,o,o,z,z] 21 19 (by intro L R; rfl) (by intro L R; rfl) w out h
  | m680 => exact recRule _ [o,o,o,o,o,o,o,o,o,z,z,o,o,o,z,o] [o] [o,o,o,o,z,o,o,o,o,o,o,o,o,o,o] [z,z,z,z,z,z,z,z,z,z,o,o,o,z,z] 19 19 (by intro L R; rfl) (by intro L R; rfl) w out h
  | m683 => exact recRule _ [o,o,o,o,o,o,o,o,o,z,z,o,o,o,z,o] [o] [o,o,o,o,z,o,o,o,o,o,o,o,o,o,o] [z,z,z,z,z,z,z,z,z,z,o,o,o,z,z] 17 19 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule01 (w out : Bits) (h : Scan (table kind) ([o]++w) out) : Scan (table kind) ([z,o]++w) ([z]++out) := by
  cases kind <;> exact recRule _ [z,o] [o] [o] [z] 3 1 (by intro L R; rfl) (by intro L R; rfl) w out h
def sem (s : Nat) (w v : Bits) : Prop := if s = 1 then v = w else Scan (table kind) (buf s++w) v
theorem tick_sound : ∀ s b t u w v, tick s b = some (t,u) → (sem kind) t w v → (sem kind) s (b::w) (u++v) := by
  intro s b t u w v h hs
  have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 ∨ s = 15 ∨ s = 16 ∨ s = 17 ∨ s = 18 ∨ s = 19 ∨ s = 20 ∨ s = 21 ∨ s = 22 ∨ s = 23 ∨ s = 24 ∨ s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 28 ∨ s = 29 ∨ s = 30 ∨ s = 31 ∨ 32 ≤ s := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hlarge
  all_goals try (simp only [tick,show ¬s < 32 by omega,if_false] at h)
  all_goals cases b <;> simp [tick,tickCore] at h
  all_goals try (obtain ⟨rfl,rfl⟩ := h)
  · exact hs
  · exact hs
  · change v=w at hs; subst v; rfl
  · change v=w at hs; subst v; rfl
  · change v=w at hs; subst v
    change Scan (table kind) ([z,z]++w) ([o,o,o]++w)
    exact (rule00 kind) ([]++w)
  · change Scan (table kind) ([o]++w) v at hs
    change Scan (table kind) ([z,o]++w) ([z]++v)
    exact (rule01 kind) ([]++w) ([]++v) (by exact hs)
  · exact hs
  · exact hs
  · exact hs
  · exact hs
  · exact hs
  · exact hs
  · exact hs
  · exact hs
  · exact hs
  · change Scan (table kind) ([]++w) v at hs
    change Scan (table kind) ([o,o,o,z,z,z,z]++w) ([z,z,z,z,o,o,o]++v)
    exact (rule1110000 kind) ([]++w) ([]++v) (by exact hs)
  · exact hs
  · exact hs
  · exact hs
  · exact hs
  · change v=w at hs; subst v
    change Scan (table kind) ([o,o,o,o,o,o,z,z]++w) ([z,z,z,z,z,z,o,o,o]++w)
    exact (rule11111100 kind) ([]++w)
  · change Scan (table kind) ([o]++w) v at hs
    change Scan (table kind) ([o,o,o,o,o,o,z,o]++w) ([z,z,z,z,z,z,z]++v)
    exact (rule11111101 kind) ([]++w) ([]++v) (by exact hs)
  · exact hs
  · exact hs
  · exact hs
  · exact hs
  · exact hs
  · exact hs
  · exact hs
  · exact hs
  · exact hs
  · exact hs
  · exact hs
  · exact hs
  · change Scan (table kind) ([]++w) v at hs
    change Scan (table kind) ([o,o,o,o,o,o,o,o,o,z,z,z,z]++w) ([z,z,z,z,z,z,z,z,z,z,o,o,o]++v)
    exact (rule1111111110000 kind) ([]++w) ([]++v) (by exact hs)
  · change v=w at hs; subst v
    change Scan (table kind) ([o,o,o,o,o,o,o,o,o,z,z,z,o]++w) ([z,z,z,z,z,z,z,z,z,z,o,o,o,z]++w)
    exact (rule1111111110001 kind) ([]++w) ([o,o,o,z]++w) (by exact (rule00 kind) ([z]++w))
  · exact hs
  · exact hs
  · exact hs
  · change v=w at hs; subst v
    change Scan (table kind) ([o,o,o,o,o,o,o,o,o,z,z,o,o,o,z,z]++w) ([z,z,z,z,z,z,z,z,z,z,o,o,o,z,o,o,o]++w)
    exact (rule1111111110011100 kind) ([]++w) ([o,o,o,z,o,o,o]++w) (by exact (rule00 kind) ([z,o,o,o]++w))
  · change Scan (table kind) ([o]++w) v at hs
    change Scan (table kind) ([o,o,o,o,o,o,o,o,o,z,z,o,o,o,z,o]++w) ([z,z,z,z,z,z,z,z,z,z,o,o,o,z,z]++v)
    exact (rule1111111110011101 kind) ([]++w) ([]++v) (by exact hs)
theorem finish_sound : ∀ s v, finish s = some v → (sem kind) s [] v := by
  intro s v h
  have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 ∨ s = 15 ∨ s = 16 ∨ s = 17 ∨ s = 18 ∨ s = 19 ∨ s = 20 ∨ s = 21 ∨ s = 22 ∨ s = 23 ∨ s = 24 ∨ s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 28 ∨ s = 29 ∨ s = 30 ∨ s = 31 ∨ 32 ≤ s := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hlarge
  all_goals try (simp only [finish,show ¬s < 32 by omega,if_false] at h)
  all_goals simp [finish,finishCore] at h
  all_goals subst v
  · rfl
  · intro L; cases kind <;> exact ⟨23,rfl⟩
  · intro L; cases kind <;> exact ⟨27,rfl⟩
  · intro L; cases kind <;> exact ⟨17,rfl⟩
  · intro L; cases kind
    · exact ⟨47,rfl⟩
    · exact ⟨45,rfl⟩
    · exact ⟨43,rfl⟩
  · intro L; cases kind <;> exact ⟨29,rfl⟩
theorem wrap (R : Bits) : run0 (table kind) (wrapCost kind) ⟨1,[o,o,o,o,z,o,o,o,o],[]++R⟩ = some (stage ([o,o,o]++R)) := by cases kind <;> rfl
theorem closed (c : Z0) (hc : good c) : ∃ k t, 0 < k ∧ good t ∧ run0 (table kind) k c = some t := by
  obtain ⟨w,rfl,hw⟩ := hc
  obtain ⟨v,out,hs,he,hskip,hacc⟩ := invariant d tick finish rows (sem kind) (tick_sound kind) (finish_sound kind)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) checked init (by decide +kernel) w hw
  have he' : emit d ⟨0,d.run 1 [o,o,o]⟩ v = some out := he
  obtain ⟨tail,ht,hq⟩ := emit_n d 0 (d.run 1 [o,o,o]) v out he' hskip
  change v = []++tail at ht
  rw [ht] at hs
  have hg : d.ok (d.run 1 ([o,o,o]++tail)) = true := by rw [DFA.run_append,← hq]; exact hacc
  obtain ⟨n,hn⟩ := hs [o,o,o,o,z,o,o,o,o]
  exact ⟨n+wrapCost kind,stage ([o,o,o]++tail),by cases kind <;> simp [wrapCost] <;> omega,⟨_,rfl,hg⟩,join0 hn (wrap kind tail)⟩
theorem first : run0 (table kind) (entryCost kind) ⟨0,[],[]⟩ = some (stage [o,o,o,o,o]) := by cases kind <;> decide +kernel
theorem never (m : Machine) (hm : compatible (table kind) m) : NeverHalts m :=
  never_of_invariant (table kind) good (entryCost kind) (stage [o,o,o,o,o] ) (first kind) ⟨_,rfl,by decide +kernel⟩ (closed kind) m hm
#print axioms never
end BB6Coverage.Agent35.Raw44ScannerFamily
