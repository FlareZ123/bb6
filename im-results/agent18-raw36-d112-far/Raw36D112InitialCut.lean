import Raw36D112Join
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent8TNFPath
open BB6.Agent50TNFPilot BB6.Agent31ThreeHole BB6.Agent10ZipAudit
open BB6.Agent29CanonicalFast BB6.Agent29FastZipWeight BB6.Agent19CanonicalPartial
open BB6.Agent18CanonicalJoin
namespace BB6.Agent18
def closed02_table : PartialMachine := (FAR.fromCodes [7, 8, 11, 24, 13, 24, 12, 2, 24, 24, 24, 24])
theorem closed02_cover : Cover (WeightedBound 2600) closed02_table := Cover.leaf _ (BB6.Agent29CanonicalFast.bound _ _ 4 (.cycle 8 1 false (0)) (by decide) (supportOK_sound _ _ (by decide)) (by decide) (fromCodes_nohalt _) (by decide))
def closed03_table : PartialMachine := (FAR.fromCodes [7, 12, 11, 24, 13, 24, 12, 2, 24, 24, 24, 24])
theorem closed03_cover : Cover (WeightedBound 2600) closed03_table := Cover.leaf _ (BB6.Agent29CanonicalFast.bound _ _ 4 (.cycle 7 1 false (-1)) (by decide) (supportOK_sound _ _ (by decide)) (by decide) (fromCodes_nohalt _) (by decide))
def closed06_table : PartialMachine := (FAR.fromCodes [7, 1, 11, 24, 13, 24, 12, 2, 24, 24, 24, 24])
theorem closed06_cover : Cover (WeightedBound 2600) closed06_table := Cover.leaf _ (BB6.Agent29CanonicalFast.bound _ _ 4 (.cycle 0 8 true (0)) (by decide) (supportOK_sound _ _ (by decide)) (by decide) (fromCodes_nohalt _) (by decide))
def closed15_table : PartialMachine := (FAR.fromCodes [7, 14, 11, 24, 13, 24, 12, 2, 24, 24, 24, 24])
theorem closed15_cover : Cover (WeightedBound 2600) closed15_table := Cover.leaf _ (BB6.Agent29CanonicalFast.bound _ _ 4 (.cycle 7 1 false (-1)) (by decide) (supportOK_sound _ _ (by decide)) (by decide) (fromCodes_nohalt _) (by decide))
def closed18_table : PartialMachine := (FAR.fromCodes [7, 3, 11, 24, 13, 24, 12, 2, 24, 24, 24, 24])
theorem closed18_cover : Cover (WeightedBound 2600) closed18_table := Cover.leaf _ (BB6.Agent29CanonicalFast.bound _ _ 4 (.cycle 0 8 true (0)) (by decide) (supportOK_sound _ _ (by decide)) (by decide) (fromCodes_nohalt _) (by decide))
def closed21_table : PartialMachine := (FAR.fromCodes [7, 15, 11, 24, 13, 24, 12, 2, 24, 24, 24, 24])
theorem closed21_cover : Cover (WeightedBound 2600) closed21_table := Cover.leaf _ (BB6.Agent29CanonicalFast.bound _ _ 4 (.cycle 5 2 true (0)) (by decide) (supportOK_sound _ _ (by decide)) (by decide) (fromCodes_nohalt _) (by decide))
def d112parent : PartialMachine := (FAR.fromCodes [7, 24, 11, 24, 13, 24, 12, 2, 24, 24, 24, 24])
theorem d112_root_eq : tableOK d112parent (refine BB6.Agent29Raw36.parent (3,true) (some ⟨true,false,0⟩)) = true := by decide
theorem d112_cut
    (h00 : Cover (WeightedBound 2600) (refine d112parent (0,true) (some ⟨false,false,0⟩)))
    (h01 : Cover (WeightedBound 2600) (refine d112parent (0,true) (some ⟨false,false,1⟩)))
    (h04 : Cover (WeightedBound 2600) (refine d112parent (0,true) (some ⟨false,false,4⟩)))
    (h07 : Cover (WeightedBound 2600) (refine d112parent (0,true) (some ⟨false,true,1⟩)))
    (h08 : Cover (WeightedBound 2600) (refine d112parent (0,true) (some ⟨false,true,2⟩)))
    (h09 : Cover (WeightedBound 2600) (refine d112parent (0,true) (some ⟨false,true,3⟩)))
    (h10 : Cover (WeightedBound 2600) (refine d112parent (0,true) (some ⟨false,true,4⟩)))
    (h12 : Cover (WeightedBound 2600) (refine d112parent (0,true) (some ⟨true,false,0⟩)))
    (h13 : Cover (WeightedBound 2600) (refine d112parent (0,true) (some ⟨true,false,1⟩)))
    (h14 : Cover (WeightedBound 2600) (refine d112parent (0,true) (some ⟨true,false,2⟩)))
    (h16 : Cover (WeightedBound 2600) (refine d112parent (0,true) (some ⟨true,false,4⟩)))
    (h19 : Cover (WeightedBound 2600) (refine d112parent (0,true) (some ⟨true,true,1⟩)))
    (h20 : Cover (WeightedBound 2600) (refine d112parent (0,true) (some ⟨true,true,2⟩)))
    (h22 : Cover (WeightedBound 2600) (refine d112parent (0,true) (some ⟨true,true,4⟩)))
    : Cover (WeightedBound 2600) d112parent := join24 _ _ 4 6 (0,true) (by decide) (supportOK_sound _ _ (by decide)) (by decide) (by decide)
  (fun _ => h00)
  (fun _ => h01)
  (fun _ => transport _ closed02_table (by decide) closed02_cover)
  (fun _ => transport _ closed03_table (by decide) closed03_cover)
  (fun _ => h04)
  (by omega)
  (fun _ => transport _ closed06_table (by decide) closed06_cover)
  (fun _ => h07)
  (fun _ => h08)
  (fun _ => h09)
  (fun _ => h10)
  (by omega)
  (fun _ => h12)
  (fun _ => h13)
  (fun _ => h14)
  (fun _ => transport _ closed15_table (by decide) closed15_cover)
  (fun _ => h16)
  (by omega)
  (fun _ => transport _ closed18_table (by decide) closed18_cover)
  (fun _ => h19)
  (fun _ => h20)
  (fun _ => transport _ closed21_table (by decide) closed21_cover)
  (fun _ => h22)
  (by omega)
#print axioms d112_cut
end BB6.Agent18
