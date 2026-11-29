import Raw17_0Lc_0Rd_0Rd_0Le_0Rf
import Raw17_0Lc_0Rd_0Rd_0Le_0Rf_1Le
import ResidualExtension

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent21Raw17Compose
open BB6Coverage BB6.Agent46CanonicalCut BB6.Agent21ResidualExtension

private def outer := BB6.Agent1Raw17_0Lc_0Rd_0Rd_0Le_0Rf
private def inner := BB6.Agent1Raw17_0Lc_0Rd_0Rd_0Le_0Rf_1Le
private def target : Move := ⟨true,false,4⟩

/-- The only unresolved outer-cut branch is the F0=1LE child. -/
theorem child_residuals_empty (mv : Move) (h : mv ≠ target) :
    residuals (outer.child mv) (nextCut 6 mv) (outer.kids mv) = [] := by
  rcases mv with ⟨w,r,q⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases w <;> cases r <;>
    first | rfl | exact False.elim (h (by decide))

theorem frontier_first_move (e : List Move × PartialMachine)
    (he : e ∈ outer.frontier) : e.1.head? = some target := by
  change e ∈ residuals outer.parent 6 outer.parentCut at he
  simp only [residuals] at he
  obtain ⟨mv, hmv, he'⟩ := List.mem_flatMap.mp he
  obtain ⟨e', he'', heq⟩ := List.mem_map.mp he'
  by_contra h
  have hne : mv ≠ target := by
    intro hm
    subst mv
    apply h
    simp [heq]
  rw [child_residuals_empty mv hne] at he''
  simp at he''

/-- Every residual of the outer cut is a refinement of the exact F0=1LE
    child; compatibility therefore descends to that child parent. -/
theorem residual_compatible_inner (e : List Move × PartialMachine)
    (he : e ∈ outer.frontier) (m : Machine) (hm : compatible e.2 m) :
    compatible inner.parent m := by
  have hfirst := frontier_first_move e he
  change e ∈ residuals outer.parent 6 outer.parentCut at he
  simp only [residuals] at he
  obtain ⟨mv, hmv, he'⟩ := List.mem_flatMap.mp he
  obtain ⟨e', he'', heq⟩ := List.mem_map.mp he'
  have hmv_eq : mv = target := by simpa [heq] using hfirst
  subst mv
  have hExt := residuals_extend 1000 (outer.child target) (nextCut 6 target)
    (outer.kids target) (outer.kids_checked target (by decide)) e' he''
  have hcompatChild : compatible (outer.child target) m := by
    apply compatible_of_extension hExt
    simpa [heq] using hm
  have hEq : inner.parent = outer.child target := rfl
  simpa [hEq] using hcompatChild

/-- A complete weighted Cover for the four-hole D1=0LE, E0=0RF parent.
    The earlier outer cut supplies 23 child Covers; the new F0=1LE cut
    supplies the last child Cover. -/
theorem outer_parent_cover : Cover (WeightedBound 1000) outer.parent := by
  apply Cover.leaf
  intro m hm
  have hrest : ∀ e ∈ outer.frontier, ∀ m, compatible e.2 m → WeightedBound 1000 m := by
    intro e he m hm'
    exact inner.parent_cover.sound m (residual_compatible_inner e he m hm')
  exact outer.parent_refinement 1000 (by omega) hrest m hm

#print axioms child_residuals_empty
#print axioms frontier_first_move
#print axioms residual_compatible_inner
#print axioms outer_parent_cover

end BB6.Agent21Raw17Compose
