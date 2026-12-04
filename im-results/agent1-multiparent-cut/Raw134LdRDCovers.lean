import Raw134LdRDCore
import SparseBlankDelay
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent1Raw134LdRD
open BB6Coverage.Agent31Pump
open BB6Coverage.Agent1Raw134LdLate (table)
open BB6.Agent13BlankDelay

theorem nonhalt {p : PartialMachine} (kit : Kit p) (t : Nat)
    (ent : run0 p t ⟨0,[],[]⟩ = some (family6 0))
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  classical
  let cost : Nat → Nat := fun n => Classical.choose (growth kit n)
  have hc : ∀ n, 0 < cost n ∧ run0 p (cost n) (family6 n) = some (family6 (n+1)) :=
    fun n => Classical.choose_spec (growth kit n)
  exact never_of_growth p family6 t cost ent (fun n => (hc n).1) (fun n => (hc n).2) m hm

theorem bounded {p : PartialMachine} (kit : Kit p) (t B : Nat)
    (ent : run0 p t ⟨0,[],[]⟩ = some (family6 0))
    (m : Machine) (hm : compatible p m) : WeightedBound B m := by
  intro k d hk hd
  have h := nonhalt kit t ent m hm (k+1)
  rw [hk.2] at h
  contradiction

namespace Row4
def p : PartialMachine := table ⟨true,false,0⟩ ⟨false,true,3⟩ ⟨true,false,0⟩ ⟨true,true,0⟩
theorem kit : Kit p := by
  constructor
  · exact ⟨203,by decide,by intro L; rfl⟩
  · exact ⟨372,by decide,by intro L; rfl⟩
  · exact ⟨214,by intro L R; rfl⟩
  · exact ⟨74,by intro L R; rfl⟩
  · exact ⟨15,by intro L R; rfl⟩
  · exact ⟨39,by intro R; rfl⟩
  · exact ⟨9,by intro L R; rfl⟩
  · exact ⟨70,by intro L R; rfl⟩
  · exact ⟨104,by intro L R; rfl⟩
  · exact ⟨302,by intro L R; rfl⟩
  · exact ⟨437,by decide,by intro L; rfl⟩
  · exact ⟨552,by decide,by intro L; rfl⟩
theorem entry : run0 p 1466 ⟨0,[],[]⟩ = some (family6 0) := by decide +kernel
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m := nonhalt kit 1466 entry m hm
theorem cover : Cover (WeightedBound 210002) p := .leaf p (bounded kit 1466 210002 entry)
#print axioms cover
end Row4

namespace Row13
def p : PartialMachine := table ⟨true,false,4⟩ ⟨false,true,3⟩ ⟨true,false,0⟩ ⟨true,true,0⟩
theorem kit : Kit p := by
  constructor
  · exact ⟨203,by decide,by intro L; rfl⟩
  · exact ⟨372,by decide,by intro L; rfl⟩
  · exact ⟨218,by intro L R; rfl⟩
  · exact ⟨78,by intro L R; rfl⟩
  · exact ⟨15,by intro L R; rfl⟩
  · exact ⟨39,by intro R; rfl⟩
  · exact ⟨9,by intro L R; rfl⟩
  · exact ⟨74,by intro L R; rfl⟩
  · exact ⟨120,by intro L R; rfl⟩
  · exact ⟨334,by intro L R; rfl⟩
  · exact ⟨465,by decide,by intro L; rfl⟩
  · exact ⟨588,by decide,by intro L; rfl⟩
theorem entry : run0 p 1518 ⟨0,[],[]⟩ = some (family6 0) := by decide +kernel
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m := nonhalt kit 1518 entry m hm
theorem cover : Cover (WeightedBound 210002) p := .leaf p (bounded kit 1518 210002 entry)
#print axioms cover
end Row13

namespace Row24
def p : PartialMachine := table ⟨true,false,0⟩ ⟨false,true,3⟩ ⟨true,false,4⟩ ⟨true,true,0⟩
theorem kit : Kit p := by
  constructor
  · exact ⟨243,by decide,by intro L; rfl⟩
  · exact ⟨444,by decide,by intro L; rfl⟩
  · exact ⟨258,by intro L R; rfl⟩
  · exact ⟨94,by intro L R; rfl⟩
  · exact ⟨19,by intro L R; rfl⟩
  · exact ⟨47,by intro R; rfl⟩
  · exact ⟨9,by intro L R; rfl⟩
  · exact ⟨82,by intro L R; rfl⟩
  · exact ⟨120,by intro L R; rfl⟩
  · exact ⟨358,by intro L R; rfl⟩
  · exact ⟨513,by decide,by intro L; rfl⟩
  · exact ⟨640,by decide,by intro L; rfl⟩
theorem entry : run0 p 1714 ⟨0,[],[]⟩ = some (family6 0) := by decide +kernel
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m := nonhalt kit 1714 entry m hm
theorem cover : Cover (WeightedBound 210002) p := .leaf p (bounded kit 1714 210002 entry)
#print axioms cover
end Row24

namespace Row32
def p : PartialMachine := table ⟨true,false,0⟩ ⟨false,true,3⟩ ⟨true,false,5⟩ ⟨true,true,0⟩
theorem kit : Kit p := by
  constructor
  · exact ⟨223,by decide,by intro L; rfl⟩
  · exact ⟨408,by decide,by intro L; rfl⟩
  · exact ⟨236,by intro L R; rfl⟩
  · exact ⟨84,by intro L R; rfl⟩
  · exact ⟨17,by intro L R; rfl⟩
  · exact ⟨43,by intro R; rfl⟩
  · exact ⟨9,by intro L R; rfl⟩
  · exact ⟨76,by intro L R; rfl⟩
  · exact ⟨112,by intro L R; rfl⟩
  · exact ⟨330,by intro L R; rfl⟩
  · exact ⟨475,by decide,by intro L; rfl⟩
  · exact ⟨596,by decide,by intro L; rfl⟩
theorem entry : run0 p 1590 ⟨0,[],[]⟩ = some (family6 0) := by decide +kernel
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m := nonhalt kit 1590 entry m hm
theorem cover : Cover (WeightedBound 210002) p := .leaf p (bounded kit 1590 210002 entry)
#print axioms cover
end Row32
end BB6Coverage.Agent1Raw134LdRD
