import F119FastInverse
namespace F119FastSixth
open F119FastInverse F119InverseTree F119
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def readyFastList (n K : Nat) : Bool := (fastGeneration n).all fun f => decide (FastReady f K)
theorem checked_ready {n K : Nat} (h : readyFastList n K=true) :
    ∀ f ∈ fastGeneration n, FastReady f K := by
  intro f hf
  unfold readyFastList at h
  exact of_decide_eq_true (List.all_eq_true.mp h f hf)
theorem readyFast0 : readyFastList 0 39=true := by decide
theorem readyFast1 : readyFastList 1 39=true := by decide
theorem readyFast2 : readyFastList 2 39=true := by decide
theorem readyFast3 : readyFastList 3 39=true := by decide
theorem fastCount4 : (fastGeneration 4).length=380 := by decide
theorem ready_below_four {n : Nat} (hn : n<4) :
    ∀ f ∈ fastGeneration n, FastReady f 39 := by
  have h : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
  rcases h with rfl|rfl|rfl|rfl
  · exact checked_ready readyFast0
  · exact checked_ready readyFast1
  · exact checked_ready readyFast2
  · exact checked_ready readyFast3
theorem root_sixth_fast_family {k : Nat} (hc : F119RootInverse2.secondClasses k)
    (hr : MacroReach start (3^k,1)) :
    ∃ f ∈ fastGeneration 4, ∃ x, Realizes f k x :=
  root_fast_family hc hr (fun _ hd => ready_below_four hd)
theorem root_halts_iff_sixth_fast_classes :
    Halts (.D 0 3 1) ↔ ∃ k, fastClasses 4 k ∧ MacroReach start (3^k,1) :=
  root_halts_iff_fast_classes (fun _ hd => ready_below_four hd)
#print axioms fastCount4
#print axioms root_halts_iff_sixth_fast_classes
end F119FastSixth
