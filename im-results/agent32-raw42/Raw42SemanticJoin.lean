import PartialCut
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent32SemanticJoin
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent8TNFPath
open BB6.Agent50TNFPilot BB6.Agent31ThreeHole BB6.Agent10ZipAudit
open BB6.Agent32PartialCut

/-- A semantic split interface. The child certificates need only expose their
    weighted Covers; their (potentially enormous) Cut data is not an argument. -/
theorem cover_from_children (B cut : Nat) (p : PartialMachine) (n : Nat) (s : Slot)
    (hcut : 0 < cut) (hs : TNFSupport p cut)
    (hr : p initialSlot = some (some ⟨true,true,1⟩))
    (hq : zipQueryOK B p n s = true)
    (hc : ∀ mv : Move, mv.next.val ≤ cut →
      Cover (WeightedBound B) (refine p s (some mv))) :
    Cover (WeightedBound B) p := by
  obtain ⟨hread,hu,_⟩ := zipQueryOK_sound hq
  have hslot : s.1.val < cut := by
    cases hk : knownRun p n with
    | none => simp [hk] at hread
    | some c =>
      have he : readSlot c = s := by simpa [hk] using hread
      rw [← he]
      exact knownRun_support p cut hcut hs n c hk
  exact .leaf p (tnf_branch_sound B cut p s hcut hs hu hslot hr
    (haltAtQuery B p n s hr hq)
    (fun mv hm => (hc mv (by omega)).sound)
    (fun q hq w r => (hc ⟨w,r,q⟩ (by simp [hq])).sound))

#print axioms cover_from_children
end BB6.Agent32SemanticJoin
