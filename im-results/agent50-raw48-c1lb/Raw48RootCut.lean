import Raw48SemanticCut

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent50Raw48Root
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent8TNFPath
open BB6.Agent50TNFPilot BB6.Agent31ThreeHole BB6.Agent10ZipAudit BB6.Agent10CanonicalAudit BB6.Agent50Raw48SemanticCut BB6Coverage.Agent10ZipAudit

def route : List PathEntry := (path.take 3) ++ [(5,(3,true),⟨true,false,2⟩)]
abbrev parent : PartialMachine := (pathEnd root 2 route).1
abbrev child (mv : Move) := refine parent (2,true) (some mv)
theorem parent_path : FirstHolePath parent 4 := by
  exact pathOK_sound root 2 route FirstHolePath.root (by decide)
theorem parent_root : parent initialSlot = some (some ⟨true,true,1⟩) := by decide
theorem parent_nohalt : weightedTNFNoAssignedHalt parent :=
  pathEnd_nohalt root 2 route firstOneCylinder_no_assigned_halt
theorem parent_support : TNFSupport parent 4 := by
  have h0 := firstOneCylinder_tnf_support
  have h1 := refine_support root (1,false) ⟨true,true,2⟩ 2 3 h0 (by decide) (by decide) (by decide)
  have h2 := refine_support _ (2,false) ⟨false,true,3⟩ 3 4 h1 (by decide) (by decide) (by decide)
  have h3 := refine_support _ (3,false) ⟨true,false,3⟩ 4 4 h2 (by decide) (by decide) (by decide)
  exact refine_support _ (3,true) ⟨true,false,2⟩ 4 4 h3 (by decide) (by decide) (by decide)

/-- Precisely the nine immediate cycle branches; all other moves are retained. -/
def nontrivial (mv : Move) : Bool :=
  match mv.write,mv.right,mv.next.val with
  | false,false,1 => false
  | false,false,2 => false
  | false,false,3 => false
  | false,true,2 => false
  | false,true,3 => false
  | true,false,2 => false
  | true,false,3 => false
  | true,true,2 => false
  | true,true,3 => false
  | _,_,_ => true

theorem immediate_cycle (mv : Move) (h : nontrivial mv = false) :
    ∀ m, compatible (child mv) m → NeverHalts m := by
  rcases mv with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · simp [nontrivial] at h
  · simp [nontrivial] at h
  · simp [nontrivial] at h
  · simp [nontrivial] at h
  · exact zipCycle_sound _ 8 2 true (0) (by decide) (by decide)
  · simp [nontrivial] at h
  · simp [nontrivial] at h
  · simp [nontrivial] at h
  · exact zipCycle_sound _ 8 1 false (0) (by decide) (by decide)
  · exact zipCycle_sound _ 11 1 false (5) (by decide) (by decide)
  · exact zipCycle_sound _ 7 2 true (-1) (by decide) (by decide)
  · exact zipCycle_sound _ 2 8 true (0) (by decide) (by decide)
  · exact zipCycle_sound _ 7 1 false (-1) (by decide) (by decide)
  · exact zipCycle_sound _ 7 2 true (0) (by decide) (by decide)
  · exact zipCycle_sound _ 7 1 false (-1) (by decide) (by decide)
  · exact zipCycle_sound _ 5 2 true (0) (by decide) (by decide)
  · simp [nontrivial] at h
  · simp [nontrivial] at h
  · simp [nontrivial] at h
  · simp [nontrivial] at h
  · simp [nontrivial] at h
  · simp [nontrivial] at h
  · simp [nontrivial] at h
  · simp [nontrivial] at h

/-- Parent coverage reduces to the eleven nontrivial canonical child moves.
    Fresh state F is covered by the established least-unused-label symmetry. -/
theorem cover_of_remaining (B : Nat) (hb : 12 ≤ B)
    (h : ∀ mv : Move, mv.next.val ≤ 4 → nontrivial mv = true →
      ∀ m, compatible (child mv) m → WeightedBound B m) :
    Cover (WeightedBound B) parent := by
  have hq12 : zipQueryOK 12 parent 6 (2,true) = true := by decide
  have hq : zipQueryOK B parent 6 (2,true) = true := by
    unfold zipQueryOK at hq12 ⊢
    simp only [Bool.and_eq_true] at hq12 ⊢
    refine ⟨hq12.1,hq12.2.1,?_⟩
    unfold weightOK
    apply List.all_eq_true.mpr
    intro d hd
    exact decide_eq_true (Nat.le_trans (weightOK_sound _ _ _ _ hq12.2.2 d hd) hb)
  have cert : Certified B parent 4 := by
    apply split_sound hq
    intro mv hv _ _ _ _ m hm
    cases hn : nontrivial mv with
    | false => exact weighted_never B m (immediate_cycle mv hn m hm)
    | true => exact h mv hv hn m hm
  exact .leaf parent (cert parent_root parent_nohalt parent_support (by decide))

#print axioms immediate_cycle
#print axioms cover_of_remaining
end BB6.Agent50Raw48Root
