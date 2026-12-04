import Raw134LdRFCore
import SparseBlankDelay
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6Coverage.Agent1Raw134LdRF
open BB6Coverage.Agent31Pump
open BB6Coverage.Agent1Raw134LdRD (W C Rch Pos)
open BB6Coverage.Agent1Raw134LdLate (table)
open BB6.Agent13BlankDelay

theorem nonhalt {p : PartialMachine} (kit : Kit p) (t : Nat)
    (ent : run0 p t ⟨0,[],[]⟩ = some (H 9 0 []))
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  classical
  let cost : Nat → Nat := fun n => Classical.choose (growth kit n)
  have hc : ∀ n, 0 < cost n ∧ run0 p (cost n) (family kit n) = some (family kit (n+1)) :=
    fun n => Classical.choose_spec (growth kit n)
  exact never_of_growth p (family kit) t cost ent (fun n => (hc n).1) (fun n => (hc n).2) m hm
theorem bounded {p : PartialMachine} (kit : Kit p) (t B : Nat)
    (ent : run0 p t ⟨0,[],[]⟩ = some (H 9 0 []))
    (m : Machine) (hm : compatible p m) : WeightedBound B m := by
  intro k d hk hd
  have h := nonhalt kit t ent m hm (k+1)
  rw [hk.2] at h
  contradiction


namespace Row37
def p : PartialMachine := table ⟨true,false,0⟩ ⟨true,false,0⟩ ⟨true,true,5⟩ ⟨true,true,0⟩
theorem kit : Kit p where
  pre4 := by intro L R; exact ⟨46,rfl⟩
  pre3 := by intro L R; exact ⟨48,rfl⟩
  pre1 := by intro L R; exact ⟨38,rfl⟩
  pre0 := by intro L; exact ⟨46,by decide,rfl⟩
  bstep := by intro L R; rfl
  bexit := by intro L R; rfl
  sweep4 := by exact ⟨18,by intro L R; rfl⟩
  edge4 := by exact ⟨18,by intro R; rfl⟩
  edge1 := by exact ⟨15,by intro R; rfl⟩
  push1 := by exact ⟨11,by intro L R; rfl⟩
  pushS := by exact ⟨20,by intro L R; rfl⟩
  pushC := by exact ⟨9,by intro L R; rfl⟩
  exit := by exact ⟨6,by intro L R; rfl⟩
  exit0 := by exact ⟨6,by decide,by intro L; rfl⟩
theorem entry : run0 p 390 ⟨0,[],[]⟩ = some (H 9 0 []) := by decide +kernel
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m := nonhalt kit 390 entry m hm
theorem cover : Cover (WeightedBound 210002) p := .leaf p (bounded kit 390 210002 entry)
#print axioms cover
end Row37

namespace Row38
def p : PartialMachine := table ⟨true,false,0⟩ ⟨true,false,4⟩ ⟨true,true,5⟩ ⟨true,true,0⟩
theorem kit : Kit p where
  pre4 := by intro L R; exact ⟨54,rfl⟩
  pre3 := by intro L R; exact ⟨52,rfl⟩
  pre1 := by intro L R; exact ⟨46,rfl⟩
  pre0 := by intro L; exact ⟨54,by decide,rfl⟩
  bstep := by intro L R; rfl
  bexit := by intro L R; rfl
  sweep4 := by exact ⟨22,by intro L R; rfl⟩
  edge4 := by exact ⟨22,by intro R; rfl⟩
  edge1 := by exact ⟨19,by intro R; rfl⟩
  push1 := by exact ⟨11,by intro L R; rfl⟩
  pushS := by exact ⟨20,by intro L R; rfl⟩
  pushC := by exact ⟨9,by intro L R; rfl⟩
  exit := by exact ⟨6,by intro L R; rfl⟩
  exit0 := by exact ⟨6,by decide,by intro L; rfl⟩
theorem entry : run0 p 418 ⟨0,[],[]⟩ = some (H 9 0 []) := by decide +kernel
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m := nonhalt kit 418 entry m hm
theorem cover : Cover (WeightedBound 210002) p := .leaf p (bounded kit 418 210002 entry)
#print axioms cover
end Row38

namespace Row40
def p : PartialMachine := table ⟨true,false,0⟩ ⟨true,true,0⟩ ⟨true,true,5⟩ ⟨true,true,0⟩
theorem kit : Kit p where
  pre4 := by intro L R; exact ⟨50,rfl⟩
  pre3 := by intro L R; exact ⟨50,rfl⟩
  pre1 := by intro L R; exact ⟨42,rfl⟩
  pre0 := by intro L; exact ⟨50,by decide,rfl⟩
  bstep := by intro L R; rfl
  bexit := by intro L R; rfl
  sweep4 := by exact ⟨20,by intro L R; rfl⟩
  edge4 := by exact ⟨20,by intro R; rfl⟩
  edge1 := by exact ⟨17,by intro R; rfl⟩
  push1 := by exact ⟨11,by intro L R; rfl⟩
  pushS := by exact ⟨20,by intro L R; rfl⟩
  pushC := by exact ⟨9,by intro L R; rfl⟩
  exit := by exact ⟨6,by intro L R; rfl⟩
  exit0 := by exact ⟨6,by decide,by intro L; rfl⟩
theorem entry : run0 p 404 ⟨0,[],[]⟩ = some (H 9 0 []) := by decide +kernel
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m := nonhalt kit 404 entry m hm
theorem cover : Cover (WeightedBound 210002) p := .leaf p (bounded kit 404 210002 entry)
#print axioms cover
end Row40
end BB6Coverage.Agent1Raw134LdRF
