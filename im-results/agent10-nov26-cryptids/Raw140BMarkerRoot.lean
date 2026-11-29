import Raw140Sweep
import Raw140VariantTransfer
import Raw140BMarkerBlankExit

namespace Raw140BMarkerRoot
open BB6BlockFAR Raw140Orbit Raw140Extra Raw140Double Raw140VariantTransfer
open Raw140Sweep (RState)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
attribute [local irreducible] run boundary

def s0 : RState := ⟨2,true,[(S 6,1)],[]⟩
def s1 : RState := ⟨2,true,[(S 5,5),(S 6,8),(S 4,1)],[(S 6,1),(S 0,1),(S 5,1)]⟩
def s2 : RState := ⟨2,true,[(S 4,1),(S 5,3),(S 6,4),(S 4,1)],[(S 4,7),(S 6,1),(S 2,2),(S 1,1)]⟩
def s3 : RState := ⟨1,false,[(S 0,1),(S 4,1),(S 5,12),(S 6,2),(S 4,1)],[(S 4,1),(S 0,1),(S 5,1)]⟩
def s4 : RState := ⟨1,false,[(S 1,1),(S 5,1),(S 4,1),(S 5,14),(S 4,1)],[(S 6,2),(S 2,1)]⟩
def seed : RState := ⟨1,true,[(S 5,32)],[(S 6,1),(S 4,2),(S 6,1),(S 4,1)]⟩
def marked : RState := ⟨4,true,[(S 1,2),(S 3,2),(S 1,1),(S 3,4),(S 5,28)],[(S 4,1),(S 2,1)]⟩
def drainStart : RState := ⟨4,false,[(S 5,23)],[(S 1,10),(S 5,1),(S 1,4),(S 5,2),(S 4,1),(S 2,1)]⟩

private theorem seedBase : run base 5985 primBlank = some seed.prim := by
  have h0 : run base 2 primBlank = some s0.prim := by
    exact base_start
  have h1 := Raw140Sweep.execute_sound base 256 1045 s0 s1 (by decide +kernel)
  have h2 := Raw140Sweep.execute_sound base 256 779 s1 s2 (by decide +kernel)
  have h3 := Raw140Sweep.execute_sound base 256 769 s2 s3 (by decide +kernel)
  have h4 := Raw140Sweep.execute_sound base 256 773 s3 s4 (by decide +kernel)
  have h5 := Raw140Sweep.execute_sound base 152 2617 s4 seed (by decide +kernel)
  exact join (join (join (join (join h0 h1) h2) h3) h4) h5

theorem seed43 : run M43 5985 primBlank = some seed.prim :=
  run_ext M43 (fill_extends _ _) _ _ _ seedBase

theorem seed74 : run M74 5985 primBlank = some seed.prim :=
  run_ext M74 (fill_extends _ _) _ _ _ seedBase

theorem marked43 : run M43 6570 primBlank = some marked.prim :=
  join seed43 (Raw140Sweep.execute_sound M43 146 585 seed marked (by decide +kernel))

theorem marked74 : run M74 6572 primBlank = some marked.prim :=
  join seed74 (Raw140Sweep.execute_sound M74 147 587 seed marked (by decide +kernel))

private theorem drainBridge : run base 1537 marked.prim = some drainStart.prim :=
  Raw140Sweep.execute_sound base 367 1537 marked drainStart (by decide +kernel)

theorem drainStart43 : run M43 8107 primBlank = some drainStart.prim :=
  join marked43 (run_ext M43 (fill_extends _ _) _ _ _ drainBridge)
theorem drainStart74 : run M74 8109 primBlank = some drainStart.prim :=
  join marked74 (run_ext M74 (fill_extends _ _) _ _ _ drainBridge)

#print axioms seed43
#print axioms seed74
#print axioms drainStart43
#print axioms drainStart74
end Raw140BMarkerRoot
