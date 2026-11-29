import ZipThreeHoleAudit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent12Raw46Late
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent8TNFPath
open BB6.Agent50TNFPilot BB6.Agent31ThreeHole BB6.Agent10ZipAudit BB6Coverage.Agent10ZipAudit
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,1⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,false,2⟩)
  | 4,false => some (some ⟨false,true,1⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,true => some (some ⟨true,false,0⟩)
  | _,_ => none

theorem checked : zipCheck 2135 table (.last 2134 (5,false)) = true := by decide

def halted : Machine := weightedTNFDefaultCompletion (refine table (5,false) none)
theorem attaining : HaltsAfter halted 2134 := by
  have hv : zipQueryOK 2135 table 2134 (5,false) = true := by decide
  obtain ⟨hread,hhole,hw⟩ := zipQueryOK_sound hv
  cases hr : knownRun table 2134 with
  | none => simp [hr] at hread
  | some c =>
    have hs : readSlot c = (5,false) := by simpa [hr] using hread
    apply first_hole_halts table 2134 c hr
    · simpa [hs] using hhole
    · rw [hs]; exact weightedTNFDefaultCompletion_compatible _
#print axioms checked
#print axioms attaining
end BB6.Agent12Raw46Late
