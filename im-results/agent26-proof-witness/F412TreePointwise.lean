import F412TreeA10LD

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent26F412Tree
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent26F412Graft

/-- Pointwise branching: only the child selected by the concrete completion
needs to satisfy the bound. This permits a genuine residual-machine
disjunction even when some external certificates are still missing. -/
theorem split_at_hole_fixed
    (B : Nat) (p : PartialMachine) (slot : Slot) (n : Nat) (hB : n+6 ≤ B)
    (hroot : p initialSlot = some (some ⟨true,true,1⟩))
    (hunknown : p slot = none)
    (hknown : (knownRun p n).isSome = true)
    (hslot : readSlot ((knownRun p n).getD blank) = slot)
    (m : Machine) (hm : compatible p m)
    (hchildren : ∀ mv : Move,
      compatible (refine p slot (some mv)) m → WeightedBound B m) :
    WeightedBound B m := by
  let c : Config := (knownRun p n).getD blank
  have hr : knownRun p n = some c := by
    cases h : knownRun p n with
    | none => simp [h] at hknown
    | some cfg => simp [c,h]
  have hu : p (readSlot c) = none := by
    rw [hslot]
    exact hunknown
  have href := compatible_refine p m slot hm
  cases ht : m slot with
  | none =>
    apply first_hole_weighted_halt B p n c hroot hr hu
    · intro d hd
      have hd6 : d < 6 := by
        unfold possibleDelays at hd
        exact List.mem_range.mp (List.mem_filter.mp hd).1
      omega
    · rw [hslot]
      simpa [ht] using href
  | some mv =>
    exact hchildren mv (by simpa [ht] using href)

theorem soundAt (B : Nat) (hB : 10008 ≤ B)
    (external : List PartialMachine) (m : Machine)
    (hext : ∀ p ∈ external, compatible p m → WeightedBound B m)
    (p : PartialMachine) (t : Tree) (fuel : Nat)
    (h : check external p t fuel = true) (hm : compatible p m) :
    WeightedBound B m := by
  induction fuel generalizing p t with
  | zero => simp [check] at h
  | succ f ih =>
    cases t with
    | bad => simp [check] at h
    | localWindow c =>
      exact weighted_never B m (BB6.Agent1NGram.never p c h m hm)
    | last n s =>
      simp only [check,Bool.and_eq_true] at h
      have hr := h.1
      simp only [reachOK,rootOK,Bool.and_eq_true,decide_eq_true_eq] at hr
      have hn : n ≤ 10000 := hr.1.1.1.1
      exact bounded_last_hole_at B p s n (by omega)
        hr.1.1.1.2 hr.1.1.2 (restOK_sound h.2) hr.1.2 hr.2 m hm
    | split n s children =>
      simp only [check,Bool.and_eq_true] at h
      have hr := h.1
      simp only [reachOK,rootOK,Bool.and_eq_true,decide_eq_true_eq] at hr
      have hn : n ≤ 10000 := hr.1.1.1.1
      apply split_at_hole_fixed B p s n (by omega) hr.1.1.1.2
        hr.1.1.2 hr.1.2 hr.2 m hm
      intro mv hc
      exact ih _ _ (List.all_eq_true.mp h.2 mv (fAllMoves_complete mv)) hc
    | external i =>
      simp only [check] at h
      cases he : external[i]? with
      | none => simp [he] at h
      | some q =>
        have hpq : p = q := tableEq_sound (by simpa [he] using h)
        subst p
        exact hext q (List.mem_of_getElem? he) hm

#print axioms soundAt
end BB6.Agent26F412Tree

namespace BB6.Agent26F412TreeA10LD
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent26F412Graft BB6.Agent26F412Tree

/-- A1=0LD is bounded except possibly for exactly one eleven-row table.
No assumption about that table's behavior is used. -/
theorem parent_disposition (B : Nat) (hB : 10008 ≤ B)
    (m : Machine) (hm : compatible parent m) :
    WeightedBound B m ∨ compatible e0 m := by
  by_cases h0 : compatible e0 m
  · exact Or.inr h0
  · left
    have hext : ∀ p ∈ ext, compatible p m → WeightedBound B m := by
      intro p hp hc
      have he : p = e0 ∨ p = e1 := by simpa [ext] using hp
      rcases he with rfl | rfl
      · exact False.elim (h0 hc)
      · exact weighted_never B m (BB6.Agent26F412Drift.never m hc)
    apply split_at_hole_fixed B parent (5,false) 14 (by omega)
      (by decide) (by decide) (by decide) (by decide) m hm
    intro mv hc
    rcases mv with ⟨w,d,q⟩
    have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> cases w <;> cases d <;>
      first
      | exact soundAt B hB ext m hext _ t0 3 checked0 hc
      | exact soundAt B hB ext m hext _ t1 3 checked1 hc
      | exact soundAt B hB ext m hext _ t2 3 checked2 hc
      | exact soundAt B hB ext m hext _ t3 3 checked3 hc
      | exact soundAt B hB ext m hext _ t4 3 checked4 hc
      | exact soundAt B hB ext m hext _ t5 3 checked5 hc
      | exact soundAt B hB ext m hext _ t6 3 checked6 hc
      | exact soundAt B hB ext m hext _ t7 3 checked7 hc
      | exact soundAt B hB ext m hext _ t8 3 checked8 hc
      | exact soundAt B hB ext m hext _ t9 3 checked9 hc
      | exact soundAt B hB ext m hext _ t10 3 checked10 hc
      | exact soundAt B hB ext m hext _ t11 3 checked11 hc
      | exact soundAt B hB ext m hext _ t12 3 checked12 hc
      | exact soundAt B hB ext m hext _ t13 3 checked13 hc
      | exact soundAt B hB ext m hext _ t14 3 checked14 hc
      | exact soundAt B hB ext m hext _ t15 3 checked15 hc
      | exact soundAt B hB ext m hext _ t16 3 checked16 hc
      | exact soundAt B hB ext m hext _ t17 3 checked17 hc
      | exact soundAt B hB ext m hext _ t18 3 checked18 hc
      | exact soundAt B hB ext m hext _ t19 3 checked19 hc
      | exact soundAt B hB ext m hext _ t20 3 checked20 hc
      | exact soundAt B hB ext m hext _ t21 3 checked21 hc
      | exact soundAt B hB ext m hext _ t22 3 checked22 hc
      | exact soundAt B hB ext m hext _ t23 3 checked23 hc

#print axioms parent_disposition
end BB6.Agent26F412TreeA10LD
