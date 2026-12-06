import DangerFrontier
import Lean.Elab.Tactic.Omega

set_option maxHeartbeats 0

namespace BB6.Agent2F321DirectMiddleEntry
open BB6.Agent2F321DirectMiddle
open BB6.Agent2F321DirectMiddleDanger
open BB6.Agent2F321DirectMiddleFrontier
open BB6.Agent31F321Density

theorem Back_snoc {w : List (Nat×Nat)} {T e A c B d h : Nat}
    (hr : Back w T e A c) (hm : HM B d A c h) :
    Back (w++[(d,h)]) T e B d := by
  induction hr with
  | nil => exact Back.cons hm (Back.nil _ _)
  | cons he ht ih => exact Back.cons he (ih hm)

/-- An entry is an anchor satisfying a predicate R but with no preceding
    direct-HM anchor satisfying R.  In particular for root reachability,
    the last complete epoch entering it is not direct-HM. -/
def Entry (R : Nat → Nat → Prop) (A c : Nat) : Prop :=
  R A c ∧ ∀ B d h, HM B d A c h → ¬ R B d

private theorem entry_descent (R : Nat → Nat → Prop) {k T e : Nat}
    (hd : Danger k T) :
    ∀ A c, (A,c)∈dangerFrontier k T e → R A c →
      ∃ B d, (B,d)∈dangerFrontier k T e ∧ Entry R B d := by
  intro A
  induction A using Nat.strongRecOn with
  | ind A ih =>
    intro c hmem hR
    classical
    by_cases he : Entry R A c
    · exact ⟨A,c,hmem,he⟩
    · have hp : ∃ B d h, HM B d A c h ∧ R B d := by
        by_cases hn : ∃ B d h, HM B d A c h ∧ R B d
        · exact hn
        · exact False.elim (he ⟨hR,fun B d h hm hB => hn ⟨B,d,h,hm,hB⟩⟩)
      obtain ⟨B,d,h,hm,hB⟩ := hp
      obtain ⟨w,hr⟩ := (dangerFrontier_iff hd).mp hmem
      have hh := Back_snoc hr hm
      have hBmem := (dangerFrontier_iff hd).mpr ⟨_,hh⟩
      have hlt : B<A := by have hq := hm_rank hm; omega
      exact ih B hlt d hBmem hB

theorem Back_preserves (R : Nat → Nat → Prop)
    (hstep : ∀ {A c T e h}, HM A c T e h → R A c → R T e)
    {w T e A c} (hr : Back w T e A c) (ha : R A c) : R T e := by
  induction hr with
  | nil => exact ha
  | cons hm ht ih => exact hstep hm (ih ha)

/-- Root-free cut theorem: a target belongs to any direct-HM-closed set
    iff some member of its bounded frontier is an entry into that set. -/
theorem danger_entry_iff (R : Nat → Nat → Prop)
    (hstep : ∀ {A c T e h}, HM A c T e h → R A c → R T e)
    {k T e : Nat} (hd : Danger k T) :
    R T e ↔ ∃ A c, (A,c)∈dangerFrontier k T e ∧ Entry R A c := by
  constructor
  · intro ht
    have hm : (T,e)∈dangerFrontier k T e := by
      exact (dangerFrontier_iff hd).mpr ⟨[],Back.nil _ _⟩
    exact entry_descent R hd T e hm ht
  · rintro ⟨A,c,hm,he⟩
    obtain ⟨w,hr⟩ := (dangerFrontier_iff hd).mp hm
    exact Back_preserves R hstep hr he.1

/-- Exact reflexive transitive closure of the unchanged source relation
    from the authentic seed.  No prepared starts are accepted here. -/
inductive Root : Nat → Nat → Prop
  | seed : Root 1 1
  | step {a d A D : Nat} : Root a d → CounterMove a d A D → Root A D

theorem highOnly_root {h a d A D : Nat}
    (hh : HighOnly h a d A D) (hr : Root a d) : Root A D := by
  induction hh with
  | nil => exact hr
  | snoc ht ih => exact Root.step (ih hr) (high_step_source _ _)

def ShiftRoot (A c : Nat) : Prop := 2≤A ∧ Root (A-2) c

theorem shiftRoot_hm {A c T e h : Nat}
    (hm : HM A c T e h) (hr : ShiftRoot A c) : ShiftRoot T e := by
  obtain ⟨a,d,hh,hmove⟩ := sourceHM_last_move (hm_iff_source.mp hm)
  have ht : 2≤T := by have hq := hm_rank hm; omega
  exact ⟨ht,Root.step (highOnly_root hh hr.2) hmove⟩

/-- Exact root-facing cut. Every reachable dangerous anchor has an
    authentic non-direct entry in the logarithmic frontier, and reaching
    any such entry suffices to reach the dangerous anchor. -/
theorem danger_root_iff {k T e : Nat} (hd : Danger k T) :
    ShiftRoot T e ↔ ∃ A c, (A,c)∈dangerFrontier k T e ∧ Entry ShiftRoot A c :=
  danger_entry_iff ShiftRoot shiftRoot_hm hd

/-- Any entry is genuinely different from the seed, and no nonempty
    High-only block followed by a Middle source move can produce it
    from an authentic small anchor. -/
theorem danger_entry_not_direct {k T e A c : Nat}
    (hd : Danger k T) (hm : (A,c)∈dangerFrontier k T e)
    (he : Entry ShiftRoot A c) :
    A≠3 ∧ ∀ B d h, ShiftRoot B d → ¬ SourceHM B d A c h := by
  have ha := dangerFrontier_large hd hm
  refine ⟨by omega,?_⟩
  intro B d h hb hs
  exact he.2 B d h (hm_iff_source.mpr hs) hb

private theorem horizon_upper (k : Nat) : 4^horizon k≤4*(42*k+44) := by
  have hpos : 42*k+44≠0 := by omega
  have hbase := (Nat.le_log2 hpos).mp (show (42*k+44).log2≤(42*k+44).log2 by omega)
  have hlog : 2*horizon k≤(42*k+44).log2+2 := by unfold horizon; omega
  have hp := Nat.pow_le_pow_right (by decide : 0<2) hlog
  rw [Nat.pow_mul,Nat.pow_add,show (2:Nat)^2=4 by decide] at hp
  omega

/-- All frontier entries lie within a polynomial factor of the target.
    This eliminates every low-scale entry uniformly, not just finitely
    many explicitly checked seeds. -/
theorem danger_entry_window {k T e A c : Nat} (hd : Danger k T)
    (hm : (A,c)∈dangerFrontier k T e) :
    A≤T ∧ T≤(4096*(42*k+44))*A := by
  obtain ⟨w,hr⟩ := (dangerFrontier_iff hd).mp hm
  have hl := danger_log_bound hd hr
  have hp := Nat.pow_le_pow_right (by decide : 0<4) hl
  have hh := horizon_upper k
  rw [Nat.pow_add,show (4:Nat)^5=1024 by decide] at hp
  have hb : 4^w.length≤4096*(42*k+44) := by omega
  exact ⟨hr.rank, Nat.le_trans (Back_quarter hr) (Nat.mul_le_mul_right A hb)⟩

#print axioms Back_snoc
#print axioms danger_entry_iff
#print axioms danger_root_iff
#print axioms danger_entry_not_direct
#print axioms danger_entry_window

end BB6.Agent2F321DirectMiddleEntry
