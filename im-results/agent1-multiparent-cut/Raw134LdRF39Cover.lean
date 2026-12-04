import Raw134LdRF39Growth
import SparseBlankDelay
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent1Raw134LdRF39
open BB6Coverage.Agent31Pump
open BB6Coverage.Agent1Raw134LdRD (W C Rch Pos)
open BB6Coverage.Agent1Raw134LdLate (table)
open BB6.Agent13BlankDelay

def p : PartialMachine := table ⟨true,false,0⟩ ⟨true,false,5⟩ ⟨true,true,5⟩ ⟨true,true,0⟩
theorem kit : Kit p where
  pre4 := by intro L R; exact ⟨50,rfl⟩
  pre3 := by intro L R; exact ⟨50,rfl⟩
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
theorem special : Special p where
  xpre := by intro L; exact ⟨102,by decide,rfl⟩
  ypre := by intro L; exact ⟨75,by decide,rfl⟩
  onepre := by exact ⟨13,by intro L R; rfl⟩
theorem entry : run0 p 4811 ⟨0,[],[]⟩ = some (X 10 6) := by decide +kernel

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m := by
  classical
  let cost : Nat → Nat := fun n => Classical.choose (growth kit special n)
  have hc : ∀ n, 0 < cost n ∧ run0 p (cost n) (family kit special n) = some (family kit special (n+1)) :=
    fun n => Classical.choose_spec (growth kit special n)
  exact never_of_growth p (family kit special) 4811 cost entry (fun n => (hc n).1) (fun n => (hc n).2) m hm
theorem cover : Cover (WeightedBound 210002) p := by
  apply Cover.leaf p
  intro m hm k d hk hd
  have h := never m hm (k+1)
  rw [hk.2] at h
  contradiction
#print axioms cover
end BB6Coverage.Agent1Raw134LdRF39
