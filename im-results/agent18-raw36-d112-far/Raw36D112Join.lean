import CanonicalPrefixFast
import Raw36Cut

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent18CanonicalJoin
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent8TNFPath
open BB6.Agent50TNFPilot BB6.Agent31ThreeHole BB6.Agent10ZipAudit
open BB6.Agent47CanonicalFrontier BB6.Agent29FastZipWeight BB6.Agent19CanonicalPartial

/-- A source-checked canonical first-hole split can be joined from independent
    semantic child Covers, without retaining their computational audit trees. -/
theorem join (B : Nat) (p : PartialMachine) (cut n : Nat) (s : Slot)
    (hcut : 0 < cut) (hs : TNFSupport p cut)
    (hf : p initialSlot = some (some ⟨true,true,1⟩))
    (hq : fastQueryOK B p n s = true)
    (hk : ∀ mv, mv.next.val ≤ cut → Cover (WeightedBound B) (refine p s (some mv))) :
    Cover (WeightedBound B) p := by
  obtain ⟨hread,hhole,hw⟩ := zipQueryOK_sound ((fastQueryOK_eq B p n s).symm.trans hq)
  cases hr : knownRun p n with
  | none => simp [hr] at hread
  | some c =>
    have hsc : readSlot c = s := by simpa [hr] using hread
    have hslot : s.1.val < cut := by
      rw [← hsc]
      exact knownRun_support p cut hcut hs n c hr
    have hh : ∀ m, compatible (refine p s none) m → WeightedBound B m := by
      simpa only [hsc] using first_hole_weighted_halt B p n c hf hr (by simpa only [hsc] using hhole)
        (by simpa only [hsc] using weightOK_sound p s n B hw)
    refine Cover.leaf p ?_
    intro m hm
    rcases tnf_branch_frontier B cut p s hcut hs hhole hslot hf hh m (compatible_quotient hm) with hb | ⟨mv,hv,hq'⟩
    · exact hb
    · have hf' := refine_preserves_firstOne p s (some mv) hhole hf
      exact quotientSafe hf' (hk mv hv).sound m hq'

/-- For independent modules using literal tables, a checked exact table equality
    transports the semantic Cover to the required branch. -/
theorem transport {B : Nat} (p q : PartialMachine) (he : tableOK p q = true)
    (h : Cover (WeightedBound B) q) : Cover (WeightedBound B) p := by
  rw [tableOK_sound p q he]
  exact h

/-- No assignment produced by the literal decoder is a halt assignment. -/
theorem fromCodes_nohalt (xs : List Nat) : weightedTNFNoAssignedHalt (FAR.fromCodes xs) := by
  intro s
  rcases s with ⟨q,a⟩
  unfold FAR.fromCodes
  split <;> try simp
  split <;> simp

/-- Finite canonical branch join, with the unused fresh-label cases discharged by the cut. -/
theorem join24 (B : Nat) (p : PartialMachine) (cut n : Nat) (s : Slot)
    (hcut : 0 < cut) (hs : TNFSupport p cut)
    (hf : p initialSlot = some (some ⟨true,true,1⟩))
    (hq : fastQueryOK B p n s = true)
    (h00 : 0 ≤ cut → Cover (WeightedBound B) (refine p s (some ⟨false,false,0⟩)))
    (h01 : 1 ≤ cut → Cover (WeightedBound B) (refine p s (some ⟨false,false,1⟩)))
    (h02 : 2 ≤ cut → Cover (WeightedBound B) (refine p s (some ⟨false,false,2⟩)))
    (h03 : 3 ≤ cut → Cover (WeightedBound B) (refine p s (some ⟨false,false,3⟩)))
    (h04 : 4 ≤ cut → Cover (WeightedBound B) (refine p s (some ⟨false,false,4⟩)))
    (h05 : 5 ≤ cut → Cover (WeightedBound B) (refine p s (some ⟨false,false,5⟩)))
    (h06 : 0 ≤ cut → Cover (WeightedBound B) (refine p s (some ⟨false,true,0⟩)))
    (h07 : 1 ≤ cut → Cover (WeightedBound B) (refine p s (some ⟨false,true,1⟩)))
    (h08 : 2 ≤ cut → Cover (WeightedBound B) (refine p s (some ⟨false,true,2⟩)))
    (h09 : 3 ≤ cut → Cover (WeightedBound B) (refine p s (some ⟨false,true,3⟩)))
    (h10 : 4 ≤ cut → Cover (WeightedBound B) (refine p s (some ⟨false,true,4⟩)))
    (h11 : 5 ≤ cut → Cover (WeightedBound B) (refine p s (some ⟨false,true,5⟩)))
    (h12 : 0 ≤ cut → Cover (WeightedBound B) (refine p s (some ⟨true,false,0⟩)))
    (h13 : 1 ≤ cut → Cover (WeightedBound B) (refine p s (some ⟨true,false,1⟩)))
    (h14 : 2 ≤ cut → Cover (WeightedBound B) (refine p s (some ⟨true,false,2⟩)))
    (h15 : 3 ≤ cut → Cover (WeightedBound B) (refine p s (some ⟨true,false,3⟩)))
    (h16 : 4 ≤ cut → Cover (WeightedBound B) (refine p s (some ⟨true,false,4⟩)))
    (h17 : 5 ≤ cut → Cover (WeightedBound B) (refine p s (some ⟨true,false,5⟩)))
    (h18 : 0 ≤ cut → Cover (WeightedBound B) (refine p s (some ⟨true,true,0⟩)))
    (h19 : 1 ≤ cut → Cover (WeightedBound B) (refine p s (some ⟨true,true,1⟩)))
    (h20 : 2 ≤ cut → Cover (WeightedBound B) (refine p s (some ⟨true,true,2⟩)))
    (h21 : 3 ≤ cut → Cover (WeightedBound B) (refine p s (some ⟨true,true,3⟩)))
    (h22 : 4 ≤ cut → Cover (WeightedBound B) (refine p s (some ⟨true,true,4⟩)))
    (h23 : 5 ≤ cut → Cover (WeightedBound B) (refine p s (some ⟨true,true,5⟩)))
    : Cover (WeightedBound B) p := by
  apply join B p cut n s hcut hs hf hq
  intro mv hv
  rcases mv with ⟨w,r,q⟩
  have hq' : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq' with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact h00 hv
  · exact h06 hv
  · exact h12 hv
  · exact h18 hv
  · exact h01 hv
  · exact h07 hv
  · exact h13 hv
  · exact h19 hv
  · exact h02 hv
  · exact h08 hv
  · exact h14 hv
  · exact h20 hv
  · exact h03 hv
  · exact h09 hv
  · exact h15 hv
  · exact h21 hv
  · exact h04 hv
  · exact h10 hv
  · exact h16 hv
  · exact h22 hv
  · exact h05 hv
  · exact h11 hv
  · exact h17 hv
  · exact h23 hv

#print axioms join24
#print axioms join
#print axioms transport
#print axioms fromCodes_nohalt
end BB6.Agent18CanonicalJoin
