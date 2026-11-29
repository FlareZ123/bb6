import Raw36D112Join
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent18D104Cut
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent8TNFPath
open BB6.Agent50TNFPilot BB6.Agent31ThreeHole BB6.Agent10ZipAudit
open BB6.Agent29CanonicalFast BB6.Agent29FastZipWeight BB6.Agent19CanonicalPartial BB6.Agent18CanonicalJoin
def parent : PartialMachine := FAR.fromCodes [7,24,11,24,13,24,12,16,24,24,24,24]
theorem root_eq : tableOK parent (refine BB6.Agent29Raw36.parent (3,true) (some ⟨false,false,4⟩)) = true := by decide
def child (mv : Move) : PartialMachine := refine parent (4,true) (some mv)
theorem closed00 : Cover (WeightedBound 2100) (child ⟨false,false,0⟩) := Cover.leaf _ (BB6.Agent29CanonicalFast.bound _ _ 5 (.cycle 0 7 false (3)) (by decide) (supportOK_sound _ _ (by decide)) (by decide) (weightedTNFNoAssignedHalt_refine _ _ _ (fromCodes_nohalt _)) (by decide))
theorem closed02 : Cover (WeightedBound 2100) (child ⟨false,false,2⟩) := Cover.leaf _ (BB6.Agent29CanonicalFast.bound _ _ 5 (.cycle 8 1 false (0)) (by decide) (supportOK_sound _ _ (by decide)) (by decide) (weightedTNFNoAssignedHalt_refine _ _ _ (fromCodes_nohalt _)) (by decide))
theorem closed03 : Cover (WeightedBound 2100) (child ⟨false,false,3⟩) := Cover.leaf _ (BB6.Agent29CanonicalFast.bound _ _ 5 (.cycle 7 1 false (-1)) (by decide) (supportOK_sound _ _ (by decide)) (by decide) (weightedTNFNoAssignedHalt_refine _ _ _ (fromCodes_nohalt _)) (by decide))
theorem closed06 : Cover (WeightedBound 2100) (child ⟨false,true,0⟩) := Cover.leaf _ (BB6.Agent29CanonicalFast.bound _ _ 5 (.cycle 0 7 true (0)) (by decide) (supportOK_sound _ _ (by decide)) (by decide) (weightedTNFNoAssignedHalt_refine _ _ _ (fromCodes_nohalt _)) (by decide))
theorem closed08 : Cover (WeightedBound 2100) (child ⟨false,true,2⟩) := Cover.leaf _ (BB6.Agent29CanonicalFast.bound _ _ 5 (.cycle 8 1 false (2)) (by decide) (supportOK_sound _ _ (by decide)) (by decide) (weightedTNFNoAssignedHalt_refine _ _ _ (fromCodes_nohalt _)) (by decide))
theorem closed09 : Cover (WeightedBound 2100) (child ⟨false,true,3⟩) := Cover.leaf _ (BB6.Agent29CanonicalFast.bound _ _ 5 (.cycle 7 1 false (1)) (by decide) (supportOK_sound _ _ (by decide)) (by decide) (weightedTNFNoAssignedHalt_refine _ _ _ (fromCodes_nohalt _)) (by decide))
theorem closed15 : Cover (WeightedBound 2100) (child ⟨true,false,3⟩) := Cover.leaf _ (BB6.Agent29CanonicalFast.bound _ _ 5 (.cycle 7 1 false (-1)) (by decide) (supportOK_sound _ _ (by decide)) (by decide) (weightedTNFNoAssignedHalt_refine _ _ _ (fromCodes_nohalt _)) (by decide))
theorem closed18 : Cover (WeightedBound 2100) (child ⟨true,true,0⟩) := Cover.leaf _ (BB6.Agent29CanonicalFast.bound _ _ 5 (.cycle 0 7 true (0)) (by decide) (supportOK_sound _ _ (by decide)) (by decide) (weightedTNFNoAssignedHalt_refine _ _ _ (fromCodes_nohalt _)) (by decide))
theorem closed19 : Cover (WeightedBound 2100) (child ⟨true,true,1⟩) := Cover.leaf _ (BB6.Agent29CanonicalFast.bound _ _ 5 (.cycle 1 6 true (0)) (by decide) (supportOK_sound _ _ (by decide)) (by decide) (weightedTNFNoAssignedHalt_refine _ _ _ (fromCodes_nohalt _)) (by decide))
theorem cut2100
    (h01 : Cover (WeightedBound 2100) (child ⟨false,false,1⟩))
    (h04 : Cover (WeightedBound 2100) (child ⟨false,false,4⟩))
    (h05 : Cover (WeightedBound 2100) (child ⟨false,false,5⟩))
    (h07 : Cover (WeightedBound 2100) (child ⟨false,true,1⟩))
    (h10 : Cover (WeightedBound 2100) (child ⟨false,true,4⟩))
    (h11 : Cover (WeightedBound 2100) (child ⟨false,true,5⟩))
    (h12 : Cover (WeightedBound 2100) (child ⟨true,false,0⟩))
    (h13 : Cover (WeightedBound 2100) (child ⟨true,false,1⟩))
    (h14 : Cover (WeightedBound 2100) (child ⟨true,false,2⟩))
    (h16 : Cover (WeightedBound 2100) (child ⟨true,false,4⟩))
    (h17 : Cover (WeightedBound 2100) (child ⟨true,false,5⟩))
    (h20 : Cover (WeightedBound 2100) (child ⟨true,true,2⟩))
    (h21 : Cover (WeightedBound 2100) (child ⟨true,true,3⟩))
    (h22 : Cover (WeightedBound 2100) (child ⟨true,true,4⟩))
    (h23 : Cover (WeightedBound 2100) (child ⟨true,true,5⟩))
    : Cover (WeightedBound 2100) parent := join24 _ _ 5 6 (4,true) (by decide) (supportOK_sound _ _ (by decide)) (by decide) (by decide)
  (fun _ => closed00)
  (fun _ => h01)
  (fun _ => closed02)
  (fun _ => closed03)
  (fun _ => h04)
  (fun _ => h05)
  (fun _ => closed06)
  (fun _ => h07)
  (fun _ => closed08)
  (fun _ => closed09)
  (fun _ => h10)
  (fun _ => h11)
  (fun _ => h12)
  (fun _ => h13)
  (fun _ => h14)
  (fun _ => closed15)
  (fun _ => h16)
  (fun _ => h17)
  (fun _ => closed18)
  (fun _ => closed19)
  (fun _ => h20)
  (fun _ => h21)
  (fun _ => h22)
  (fun _ => h23)
#print axioms cut2100
end BB6.Agent18D104Cut
