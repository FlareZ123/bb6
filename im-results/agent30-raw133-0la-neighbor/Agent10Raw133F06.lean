import Agent10Raw133F06Base
import Raw133A10F06Branch00
import Raw133A10F06Branch01
import Raw133A10F06Branch02
import Raw133A10F06Branch03
import Raw133A10F06Branch04
import Raw133A10F06Branch05
import Raw133A10F06Branch06
import Raw133A10F06Branch07
import Raw133A10F06Branch08
import Raw133A10F06Branch09
import Raw133A10F06Branch10
import Raw133A10F06Branch11
import Raw133A10F06Branch12
import Raw133A10F06Branch13
import Raw133A10F06Branch14
import Raw133A10F06Branch15
import Raw133A10F06Branch16
import Raw133A10F06Branch17
import Raw133A10F06Branch18
import Raw133A10F06Branch19
import Raw133A10F06Branch20
import Raw133A10F06Branch21
import Raw133A10F06Branch22
import Raw133A10F06Branch23

namespace BB6.Agent10Raw133F06
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6.Agent46CanonicalCut BB6.Agent31ThreeHole BB6.Agent50TNFPilot
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem children (mv : Move) : Cover (WeightedBound 1000000) (child mv) := by
  rcases mv with ⟨w,r,q⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · rw [show child ⟨false,false,0⟩ = BB6.Agent10Raw133F06X00.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F06X00.child_cover _ (by decide +kernel)
  · rw [show child ⟨false,true,0⟩ = BB6.Agent10Raw133F06X06.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F06X06.child_cover _ (by decide +kernel)
  · rw [show child ⟨true,false,0⟩ = BB6.Agent10Raw133F06X12.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F06X12.child_cover _ (by decide +kernel)
  · rw [show child ⟨true,true,0⟩ = BB6.Agent10Raw133F06X18.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F06X18.child_cover _ (by decide +kernel)
  · rw [show child ⟨false,false,1⟩ = BB6.Agent10Raw133F06X01.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F06X01.child_cover _ (by decide +kernel)
  · rw [show child ⟨false,true,1⟩ = BB6.Agent10Raw133F06X07.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F06X07.child_cover _ (by decide +kernel)
  · rw [show child ⟨true,false,1⟩ = BB6.Agent10Raw133F06X13.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F06X13.child_cover _ (by decide +kernel)
  · rw [show child ⟨true,true,1⟩ = BB6.Agent10Raw133F06X19.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F06X19.child_cover _ (by decide +kernel)
  · rw [show child ⟨false,false,2⟩ = BB6.Agent10Raw133F06X02.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F06X02.child_cover _ (by decide +kernel)
  · rw [show child ⟨false,true,2⟩ = BB6.Agent10Raw133F06X08.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F06X08.child_cover _ (by decide +kernel)
  · rw [show child ⟨true,false,2⟩ = BB6.Agent10Raw133F06X14.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F06X14.child_cover _ (by decide +kernel)
  · rw [show child ⟨true,true,2⟩ = BB6.Agent10Raw133F06X20.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F06X20.child_cover _ (by decide +kernel)
  · rw [show child ⟨false,false,3⟩ = BB6.Agent10Raw133F06X03.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F06X03.child_cover _ (by decide +kernel)
  · rw [show child ⟨false,true,3⟩ = BB6.Agent10Raw133F06X09.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F06X09.child_cover _ (by decide +kernel)
  · rw [show child ⟨true,false,3⟩ = BB6.Agent10Raw133F06X15.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F06X15.child_cover _ (by decide +kernel)
  · rw [show child ⟨true,true,3⟩ = BB6.Agent10Raw133F06X21.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F06X21.child_cover _ (by decide +kernel)
  · rw [show child ⟨false,false,4⟩ = BB6.Agent10Raw133F06X04.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F06X04.child_cover _ (by decide +kernel)
  · rw [show child ⟨false,true,4⟩ = BB6.Agent10Raw133F06X10.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F06X10.child_cover _ (by decide +kernel)
  · rw [show child ⟨true,false,4⟩ = BB6.Agent10Raw133F06X16.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F06X16.child_cover _ (by decide +kernel)
  · rw [show child ⟨true,true,4⟩ = BB6.Agent10Raw133F06X22.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F06X22.child_cover _ (by decide +kernel)
  · rw [show child ⟨false,false,5⟩ = BB6.Agent10Raw133F06X05.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F06X05.child_cover _ (by decide +kernel)
  · rw [show child ⟨false,true,5⟩ = BB6.Agent10Raw133F06X11.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F06X11.child_cover _ (by decide +kernel)
  · rw [show child ⟨true,false,5⟩ = BB6.Agent10Raw133F06X17.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F06X17.child_cover _ (by decide +kernel)
  · rw [show child ⟨true,true,5⟩ = BB6.Agent10Raw133F06X23.actualChild from
      BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)]
    exact BB6.Agent10Raw133F06X23.child_cover _ (by decide +kernel)

theorem cover : Cover (WeightedBound 1000000) parent :=
  parent_cover_of_children children
#print axioms children
#print axioms cover
end BB6.Agent10Raw133F06
