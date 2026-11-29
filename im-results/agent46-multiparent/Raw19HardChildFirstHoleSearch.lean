import Raw19_21_134

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent46MultiParent
open BB6Coverage

/-
Structural follow-up to the bounded direct-cycle search.  C1=0LA next queries
A1; C1=0LB next queries B1.  For each of the 24 ordinary moves at that
authentic first hole, search a bounded family of translated zipper cycles.
The resulting Cut/check/frontier is exact; any unresolved children remain
explicit and are not silently discharged.
-/

def raw19ZeroLA : PartialMachine :=
  refine raw19 (2,true) (some ⟨false,false,0⟩)

def raw19ZeroLB : PartialMachine :=
  refine raw19 (2,true) (some ⟨false,false,1⟩)

def allOrdinaryMoves : List Move :=
  [false,true].flatMap fun write =>
    [false,true].flatMap fun right =>
      (List.finRange 6).map fun next => ⟨write,right,next⟩

def indexedOrdinaryMoves : List (Nat × Move) :=
  (List.range 24).zip allOrdinaryMoves

def shortCycleCandidates (mv : Move) : List CycleWitness :=
  (List.range 16).flatMap fun entry =>
    (List.range 8).flatMap fun periodIndex =>
      [false,true].flatMap fun right =>
        (List.range 17).map fun boundaryCode =>
          { move := mv
            entry := entry
            period := periodIndex + 1
            right := right
            boundary := Int.ofNat boundaryCode - 8 }

def firstHoleCycleWitnesses (p : PartialMachine) (s : Slot) :
    List (Nat × CycleWitness) :=
  indexedOrdinaryMoves.filterMap fun (i,mv) =>
    match (shortCycleCandidates mv).find? (CycleWitness.valid p s) with
    | none => none
    | some x => some (i,x)

def raw19ZeroLACycleHits : List (Nat × CycleWitness) :=
  firstHoleCycleWitnesses raw19ZeroLA (0,true)

def raw19ZeroLBCycleHits : List (Nat × CycleWitness) :=
  firstHoleCycleWitnesses raw19ZeroLB (1,true)

def raw19ZeroLACycles : List CycleWitness := raw19ZeroLACycleHits.map Prod.snd
def raw19ZeroLBCycles : List CycleWitness := raw19ZeroLBCycleHits.map Prod.snd

#eval raw19ZeroLACycleHits.map fun (i,x) => (i,x.entry,x.period,x.right,x.boundary)
#eval raw19ZeroLBCycleHits.map fun (i,x) => (i,x.entry,x.period,x.right,x.boundary)

theorem raw19ZeroLACycles_valid :
    raw19ZeroLACycles.all (CycleWitness.valid raw19ZeroLA (0,true)) = true := by decide

theorem raw19ZeroLBCycles_valid :
    raw19ZeroLBCycles.all (CycleWitness.valid raw19ZeroLB (1,true)) = true := by decide

def raw19ZeroLACut : Cut := firstCut 4 (0,true) raw19ZeroLACycles
def raw19ZeroLBCut : Cut := firstCut 4 (1,true) raw19ZeroLBCycles

def raw19ZeroLAFrontier := residuals raw19ZeroLA 4 raw19ZeroLACut
def raw19ZeroLBFrontier := residuals raw19ZeroLB 4 raw19ZeroLBCut

theorem raw19ZeroLACheck : check 10 raw19ZeroLA 4 raw19ZeroLACut = true := by decide
theorem raw19ZeroLBCheck : check 10 raw19ZeroLB 4 raw19ZeroLBCut = true := by decide

theorem raw19ZeroLAChildCover (x : CycleWitness) (hx : x ∈ raw19ZeroLACycles) (B : Nat) :
    Cover (WeightedBound B) (refine raw19ZeroLA (0,true) (some x.move)) :=
  listed_cover _ _ _ raw19ZeroLACycles_valid x hx B

theorem raw19ZeroLBChildCover (x : CycleWitness) (hx : x ∈ raw19ZeroLBCycles) (B : Nat) :
    Cover (WeightedBound B) (refine raw19ZeroLB (1,true) (some x.move)) :=
  listed_cover _ _ _ raw19ZeroLBCycles_valid x hx B

theorem raw19ZeroLA_support : TNFSupport raw19ZeroLA 4 :=
  refine_support raw19 (2,true) ⟨false,false,0⟩ 3 4
    (root3_support false) (by decide) (by decide) (by decide)

theorem raw19ZeroLB_support : TNFSupport raw19ZeroLB 4 :=
  refine_support raw19 (2,true) ⟨false,false,1⟩ 3 4
    (root3_support false) (by decide) (by decide) (by decide)

theorem raw19ZeroLA_first :
    raw19ZeroLA initialSlot = some (some ⟨true,true,1⟩) := by decide

theorem raw19ZeroLB_first :
    raw19ZeroLB initialSlot = some (some ⟨true,true,1⟩) := by decide

theorem raw19ZeroLA_nohalt : weightedTNFNoAssignedHalt raw19ZeroLA :=
  weightedTNFNoAssignedHalt_refine _ _ _ (root3_nohalt false)

theorem raw19ZeroLB_nohalt : weightedTNFNoAssignedHalt raw19ZeroLB :=
  weightedTNFNoAssignedHalt_refine _ _ _ (root3_nohalt false)

theorem raw19ZeroLACover (B : Nat) (hB : 10 ≤ B)
    (hrest : ∀ e ∈ raw19ZeroLAFrontier, Cover (WeightedBound B) e.2) :
    Cover (WeightedBound B) raw19ZeroLA :=
  .leaf _ (fun m hm =>
    bound_of_residuals 10 B raw19ZeroLA 4 raw19ZeroLACut hB (by decide)
      raw19ZeroLA_support raw19ZeroLA_first raw19ZeroLA_nohalt raw19ZeroLACheck
      (fun e he => (hrest e he).sound) m (identity_quotient _ m hm))

theorem raw19ZeroLBCover (B : Nat) (hB : 10 ≤ B)
    (hrest : ∀ e ∈ raw19ZeroLBFrontier, Cover (WeightedBound B) e.2) :
    Cover (WeightedBound B) raw19ZeroLB :=
  .leaf _ (fun m hm =>
    bound_of_residuals 10 B raw19ZeroLB 4 raw19ZeroLBCut hB (by decide)
      raw19ZeroLB_support raw19ZeroLB_first raw19ZeroLB_nohalt raw19ZeroLBCheck
      (fun e he => (hrest e he).sound) m (identity_quotient _ m hm))

#eval raw19ZeroLACycles.length
#eval raw19ZeroLAFrontier.length
#eval openMass 10 4 raw19ZeroLACut
#eval raw19ZeroLBCycles.length
#eval raw19ZeroLBFrontier.length
#eval openMass 10 4 raw19ZeroLBCut

#print axioms raw19ZeroLACover
#print axioms raw19ZeroLBCover

end BB6.Agent46MultiParent
