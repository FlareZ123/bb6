import Raw131Adapter
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent46MultiParent
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50TNFPilot BB6.Agent46CanonicalCut BB6.Agent10ZipAudit BB6Coverage.Agent10ZipAudit

def afterB : PartialMachine := refine root (1,false) (some ⟨true,true,2⟩)
def root3 (w : Bool) : PartialMachine := refine afterB (2,false) (some ⟨w,false,2⟩)
def afterC : PartialMachine := refine afterB (2,false) (some ⟨false,true,3⟩)
def root5 (r : Bool) : PartialMachine := refine afterC (3,false) (some ⟨true,r,4⟩)
def raw19 := root3 false
def raw21 := root3 true
def raw134 := root5 true

theorem afterB_support : TNFSupport afterB 3 := by
  have h : TNFSupport root 2 := by simpa [root] using firstOneCylinder_tnf_support
  exact refine_support root (1,false) ⟨true,true,2⟩ 2 3 h (by decide) (by decide) (by decide)
theorem root3_support (w : Bool) : TNFSupport (root3 w) 3 :=
  refine_support afterB (2,false) ⟨w,false,2⟩ 3 3 afterB_support (by decide) (by decide) (by change 2 < 3; decide)
theorem root5_support (r : Bool) : TNFSupport (root5 r) 5 := by
  have h : TNFSupport afterC 4 :=
    refine_support afterB (2,false) ⟨false,true,3⟩ 3 4 afterB_support (by decide) (by decide) (by decide)
  exact refine_support afterC (3,false) ⟨true,r,4⟩ 4 5 h (by decide) (by decide) (by change 4 < 5; decide)
theorem root3_first (w : Bool) : root3 w initialSlot = some (some ⟨true,true,1⟩) := by cases w <;> decide
theorem root5_first (r : Bool) : root5 r initialSlot = some (some ⟨true,true,1⟩) := by cases r <;> decide
theorem root3_nohalt (w : Bool) : weightedTNFNoAssignedHalt (root3 w) :=
  weightedTNFNoAssignedHalt_refine _ _ _
    (weightedTNFNoAssignedHalt_refine _ _ _ firstOneCylinder_no_assigned_halt)
theorem root5_nohalt (r : Bool) : weightedTNFNoAssignedHalt (root5 r) :=
  weightedTNFNoAssignedHalt_refine _ _ _
    (weightedTNFNoAssignedHalt_refine _ _ _
      (weightedTNFNoAssignedHalt_refine _ _ _ firstOneCylinder_no_assigned_halt))

theorem identity_quotient (p : PartialMachine) (m : Machine) (hm : compatible p m) : TNFQuotientCompatible p m := by
  let e : StatePerm := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
  refine ⟨e,rfl,?_⟩
  have he : renameTable e m = m := by
    funext s
    rcases s with ⟨q,b⟩
    unfold renameTable
    change (m (q,b)).map (renameMove e) = m (q,b)
    cases h : m (q,b) with
    | none => rfl
    | some mv => cases mv <;> rfl
  rw [he]
  exact hm

structure CycleWitness where
  move : Move
  entry : Nat
  period : Nat
  right : Bool
  boundary : Int

def CycleWitness.valid (p : PartialMachine) (s : Slot) (x : CycleWitness) : Bool :=
  decide (0 < x.period) && zipCycle (refine p s (some x.move)) x.entry x.period x.right x.boundary

theorem CycleWitness.never {p : PartialMachine} {s : Slot} {x : CycleWitness}
    (h : x.valid p s = true) : ∀ m, compatible (refine p s (some x.move)) m → NeverHalts m := by
  have hc : 0 < x.period ∧ zipCycle (refine p s (some x.move)) x.entry x.period x.right x.boundary = true := by
    simpa only [CycleWitness.valid, Bool.and_eq_true, decide_eq_true_eq] using h
  exact zipCycle_sound _ _ _ _ _ hc.1 hc.2

theorem listed_cover (p : PartialMachine) (s : Slot) (xs : List CycleWitness)
    (h : xs.all (CycleWitness.valid p s) = true) (x : CycleWitness) (hx : x ∈ xs) (B : Nat) :
    Cover (WeightedBound B) (refine p s (some x.move)) :=
  .leaf _ (fun m hm => weighted_never B m (CycleWitness.never (List.all_eq_true.mp h x hx) m hm))

def kids (xs : List CycleWitness) (mv : Move) : Cut :=
  match xs.find? (fun x => decide (x.move = mv)) with
  | none => .unresolved
  | some x => .closed (.cycle x.entry x.period x.right x.boundary)

def firstCut (n : Nat) (s : Slot) (xs : List CycleWitness) : Cut := .split n s (kids xs)

def cycles19 : List CycleWitness :=
  [⟨⟨false,true,0⟩,0,4,true,0⟩,
   ⟨⟨true,true,0⟩,0,4,true,0⟩,
   ⟨⟨false,true,1⟩,1,3,true,1⟩,
   ⟨⟨true,true,1⟩,1,3,true,1⟩,
   ⟨⟨false,false,2⟩,5,1,false,-1⟩,
   ⟨⟨false,true,2⟩,7,1,false,1⟩,
   ⟨⟨true,false,2⟩,5,1,false,-1⟩,
   ⟨⟨true,true,2⟩,2,2,true,1⟩]
def cycles21 : List CycleWitness :=
  [⟨⟨false,false,2⟩,5,1,false,-1⟩,
   ⟨⟨false,true,2⟩,12,1,false,4⟩,
   ⟨⟨true,false,2⟩,5,1,false,-1⟩,
   ⟨⟨true,true,2⟩,2,3,true,1⟩]
def cycles134 : List CycleWitness :=
  (List.finRange 5).flatMap fun q => [false,true].map fun w =>
    ⟨⟨w,true,⟨q.val,Nat.lt_trans q.isLt (by decide)⟩⟩,q.val,5-q.val,true,Int.ofNat q.val⟩

theorem cycles19_valid : cycles19.all (CycleWitness.valid raw19 (2,true)) = true := by decide
theorem cycles21_valid : cycles21.all (CycleWitness.valid raw21 (2,true)) = true := by decide
theorem cycles134_valid : cycles134.all (CycleWitness.valid raw134 (4,false)) = true := by decide

theorem raw19_child_cover (x : CycleWitness) (hx : x ∈ cycles19) (B : Nat) :
    Cover (WeightedBound B) (refine raw19 (2,true) (some x.move)) := listed_cover _ _ _ cycles19_valid x hx B
theorem raw21_child_cover (x : CycleWitness) (hx : x ∈ cycles21) (B : Nat) :
    Cover (WeightedBound B) (refine raw21 (2,true) (some x.move)) := listed_cover _ _ _ cycles21_valid x hx B
theorem raw134_child_cover (x : CycleWitness) (hx : x ∈ cycles134) (B : Nat) :
    Cover (WeightedBound B) (refine raw134 (4,false) (some x.move)) := listed_cover _ _ _ cycles134_valid x hx B

def cut19 := firstCut 3 (2,true) cycles19
def cut21 := firstCut 3 (2,true) cycles21
def cut134 := firstCut 4 (4,false) cycles134

def frontier19 := residuals raw19 3 cut19
def frontier21 := residuals raw21 3 cut21
def frontier134 := residuals raw134 5 cut134

theorem check19 : check 9 raw19 3 cut19 = true := by decide
theorem check21 : check 9 raw21 3 cut21 = true := by decide
theorem check134 : check 10 raw134 5 cut134 = true := by decide

theorem count19 : frontier19.length = 8 := by decide
theorem count21 : frontier21.length = 12 := by decide
theorem count134 : frontier134.length = 14 := by decide
theorem mass19 : openMass 9 3 cut19 = 16*25^8 := by decide
theorem mass21 : openMass 9 3 cut21 = 20*25^8 := by decide
theorem mass134 : openMass 8 5 cut134 = 14*25^7 := by decide

theorem cover19 (B : Nat) (hB : 9 ≤ B)
    (hrest : ∀ e ∈ frontier19, Cover (WeightedBound B) e.2) : Cover (WeightedBound B) raw19 :=
  .leaf _ (fun m hm => bound_of_residuals 9 B raw19 3 cut19 hB (by decide) (root3_support false)
    (root3_first false) (root3_nohalt false) check19 (fun e he => (hrest e he).sound) m (identity_quotient _ m hm))
theorem cover21 (B : Nat) (hB : 9 ≤ B)
    (hrest : ∀ e ∈ frontier21, Cover (WeightedBound B) e.2) : Cover (WeightedBound B) raw21 :=
  .leaf _ (fun m hm => bound_of_residuals 9 B raw21 3 cut21 hB (by decide) (root3_support true)
    (root3_first true) (root3_nohalt true) check21 (fun e he => (hrest e he).sound) m (identity_quotient _ m hm))
theorem cover134 (B : Nat) (hB : 10 ≤ B)
    (hrest : ∀ e ∈ frontier134, Cover (WeightedBound B) e.2) : Cover (WeightedBound B) raw134 :=
  .leaf _ (fun m hm => bound_of_residuals 10 B raw134 5 cut134 hB (by decide) (root5_support true)
    (root5_first true) (root5_nohalt true) check134 (fun e he => (hrest e he).sound) m (identity_quotient _ m hm))

#print axioms raw19_child_cover
#print axioms raw21_child_cover
#print axioms raw134_child_cover
#print axioms cover19
#print axioms cover21
#print axioms cover134
#print axioms count19
#print axioms count21
#print axioms count134
#print axioms mass19
#print axioms mass21
#print axioms mass134
end BB6.Agent46MultiParent
