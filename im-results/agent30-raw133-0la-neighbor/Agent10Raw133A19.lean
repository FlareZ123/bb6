import Agent10Raw133A19Base
import Raw133A10A19Branch00
import Raw133A10A19Branch01
import Raw133A10A19Branch02
import Raw133A10A19Branch03
import Raw133A10A19Branch04
import Raw133A10A19Branch05
import Raw133A10A19Branch06
import Raw133A10A19Branch07
import Raw133A10A19Branch08
import Raw133A10A19Branch09
import Raw133A10A19Branch10
import Raw133A10A19Branch11
import Raw133A10A19Branch12
import Raw133A10A19Branch13
import Raw133A10A19Branch14
import Raw133A10A19Branch15
import Raw133A10A19Branch16
import Raw133A10A19Branch17
import Raw133A10A19Branch18
import Raw133A10A19Branch19
import Raw133A10A19Branch20
import Raw133A10A19Branch21
import Raw133A10A19Branch22
import Raw133A10A19Branch23

namespace BB6.Agent10Raw133A19
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6.Agent46CanonicalCut BB6.Agent31ThreeHole BB6.Agent50TNFPilot
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem children (mv : Move) : Cover (WeightedBound 1000000) (child mv) := by
  rcases mv with ⟨w,r,q⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · rw [show child ⟨false,false,0⟩ = BB6.Agent10Raw133A19X00.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133A19X00.child_cover _ (by decide +kernel)
  · rw [show child ⟨false,true,0⟩ = BB6.Agent10Raw133A19X06.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133A19X06.child_cover _ (by decide +kernel)
  · rw [show child ⟨true,false,0⟩ = BB6.Agent10Raw133A19X12.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133A19X12.child_cover _ (by decide +kernel)
  · rw [show child ⟨true,true,0⟩ = BB6.Agent10Raw133A19X18.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133A19X18.child_cover _ (by decide +kernel)
  · rw [show child ⟨false,false,1⟩ = BB6.Agent10Raw133A19X01.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133A19X01.child_cover _ (by decide +kernel)
  · rw [show child ⟨false,true,1⟩ = BB6.Agent10Raw133A19X07.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133A19X07.child_cover _ (by decide +kernel)
  · rw [show child ⟨true,false,1⟩ = BB6.Agent10Raw133A19X13.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133A19X13.child_cover _ (by decide +kernel)
  · rw [show child ⟨true,true,1⟩ = BB6.Agent10Raw133A19X19.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133A19X19.child_cover _ (by decide +kernel)
  · rw [show child ⟨false,false,2⟩ = BB6.Agent10Raw133A19X02.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133A19X02.child_cover _ (by decide +kernel)
  · rw [show child ⟨false,true,2⟩ = BB6.Agent10Raw133A19X08.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133A19X08.child_cover _ (by decide +kernel)
  · rw [show child ⟨true,false,2⟩ = BB6.Agent10Raw133A19X14.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133A19X14.child_cover _ (by decide +kernel)
  · rw [show child ⟨true,true,2⟩ = BB6.Agent10Raw133A19X20.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133A19X20.child_cover _ (by decide +kernel)
  · rw [show child ⟨false,false,3⟩ = BB6.Agent10Raw133A19X03.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133A19X03.child_cover _ (by decide +kernel)
  · rw [show child ⟨false,true,3⟩ = BB6.Agent10Raw133A19X09.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133A19X09.child_cover _ (by decide +kernel)
  · rw [show child ⟨true,false,3⟩ = BB6.Agent10Raw133A19X15.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133A19X15.child_cover _ (by decide +kernel)
  · rw [show child ⟨true,true,3⟩ = BB6.Agent10Raw133A19X21.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133A19X21.child_cover _ (by decide +kernel)
  · rw [show child ⟨false,false,4⟩ = BB6.Agent10Raw133A19X04.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133A19X04.child_cover _ (by decide +kernel)
  · rw [show child ⟨false,true,4⟩ = BB6.Agent10Raw133A19X10.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133A19X10.child_cover _ (by decide +kernel)
  · rw [show child ⟨true,false,4⟩ = BB6.Agent10Raw133A19X16.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133A19X16.child_cover _ (by decide +kernel)
  · rw [show child ⟨true,true,4⟩ = BB6.Agent10Raw133A19X22.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133A19X22.child_cover _ (by decide +kernel)
  · rw [show child ⟨false,false,5⟩ = BB6.Agent10Raw133A19X05.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133A19X05.child_cover _ (by decide +kernel)
  · rw [show child ⟨false,true,5⟩ = BB6.Agent10Raw133A19X11.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133A19X11.child_cover _ (by decide +kernel)
  · rw [show child ⟨true,false,5⟩ = BB6.Agent10Raw133A19X17.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133A19X17.child_cover _ (by decide +kernel)
  · rw [show child ⟨true,true,5⟩ = BB6.Agent10Raw133A19X23.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133A19X23.child_cover _ (by decide +kernel)

theorem cover : Cover (WeightedBound 1000000) parent := parent_cover_of_children children
#print axioms children
#print axioms cover
end BB6.Agent10Raw133A19
