import ZipThreeHoleAudit
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! Agent17 finite Raw133 residual: F0=1LF@6, F1=1RA@9,
A1=0LB@10, B1=0LA@11, C1=1RD@263, E1 queried@1333.
This is one last-hole leaf, not the complete six-hole parent Cover. -/

namespace BB6.Agent17Raw133FiniteLastHole
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent10ZipAudit

def parent : PartialMachine := fun s =>
  match s.1.val, s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨true,false,4⟩)
  | 3,true => some (some ⟨false,true,5⟩)
  | 4,false => some (some ⟨false,true,3⟩)
  | _,_ => none

def afterF0 := refine parent (5,false) (some ⟨true,false,5⟩)
def afterF1 := refine afterF0 (5,true) (some ⟨true,true,0⟩)
def afterA1 := refine afterF1 (0,true) (some ⟨false,false,1⟩)
def afterB1 := refine afterA1 (1,true) (some ⟨false,false,0⟩)
def finiteTable := refine afterB1 (2,true) (some ⟨true,true,3⟩)

def finiteLiteral : PartialMachine := fun s =>
  match s.1.val, s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,3⟩)
  | 3,false => some (some ⟨true,false,4⟩)
  | 3,true => some (some ⟨false,true,5⟩)
  | 4,false => some (some ⟨false,true,3⟩)
  | 4,true => none
  | 5,false => some (some ⟨true,false,5⟩)
  | 5,true => some (some ⟨true,true,0⟩)

theorem path_is_exact : finiteTable = finiteLiteral := by
  funext s
  fin_cases s.1 <;> cases s.2 <;>
    simp [finiteTable, afterB1, afterA1, afterF1, afterF0, parent, finiteLiteral, refine]

theorem finite_root :
    finiteTable initialSlot = some (some ⟨true,true,1⟩) := by
  rw [path_is_exact]
  decide

theorem finite_nohalt : weightedTNFNoAssignedHalt finiteTable := by
  rw [path_is_exact]
  intro s
  fin_cases s.1 <;> cases s.2 <;> simp [finiteLiteral]

theorem path_queries :
    zipQueryOK 3000 parent 6 (5,false) = true ∧
    zipQueryOK 3000 afterF0 9 (5,true) = true ∧
    zipQueryOK 3000 afterF1 10 (0,true) = true ∧
    zipQueryOK 3000 afterA1 11 (1,true) = true ∧
    zipQueryOK 3000 afterB1 263 (2,true) = true ∧
    zipQueryOK 3000 finiteTable 1333 (4,true) = true := by decide +kernel

theorem last_leaf_check :
    zipCheck 3000 finiteTable (.last 1333 (4,true)) = true := by decide +kernel

noncomputable def certificate : WeightedTNFCertificate 3000 finiteTable 6 :=
  certifiedZip 3000 finiteTable (.last 1333 (4,true))
    finite_root finite_nohalt last_leaf_check

theorem weighted (m : Machine) (hm : compatible finiteTable m) :
    WeightedBound 3000 m := certificate.sound m hm

theorem cover : Cover (WeightedBound 3000) finiteTable := certificate.toCover

#print axioms path_queries
#print axioms last_leaf_check
#print axioms weighted
#print axioms cover
end BB6.Agent17Raw133FiniteLastHole
