import H215CriticalFive
import H215FResidues
import H215Evaluator
namespace H215.Compressed
open Q

/-- Search only at verified macro endpoints. Fuel counts macro events, while
    the result is the exact number of primitive steps. -/
def reachTarget (target : Cfg) : Nat → Cfg → Option Nat
  | 0,c => if sameCfg c target then some 0 else none
  | fuel+1,c => if sameCfg c target then some 0 else
      (advance c).bind fun (t,d) => (reachTarget target fuel d).map (t+·)

theorem reachTarget_sound {target c : Cfg} {fuel n : Nat}
    (h : reachTarget target fuel c = some n) :
    run n (sem c) = some (sem target) := by
  induction fuel generalizing c n with
  | zero =>
    simp only [reachTarget] at h
    split at h
    · rename_i hs
      have hn := Option.some.inj h
      rw [←hn, sameCfg_sound hs]
      rfl
    · contradiction
  | succ fuel ih =>
    simp only [reachTarget] at h
    split at h
    · rename_i hs
      have hn := Option.some.inj h
      rw [←hn, sameCfg_sound hs]
      rfl
    · cases ha : advance c with
      | none => simp [ha] at h
      | some pair =>
        rcases pair with ⟨t,d⟩
        simp only [ha,Option.bind] at h
        cases hr : reachTarget target fuel d with
        | none => simp [hr] at h
        | some z =>
          simp only [hr,Option.map,Option.some.injEq] at h
          rw [←h]
          exact chain (advance_sound ha) (ih hr)

def criticalC (m : Nat) : Cfg :=
  ⟨A,false,c11 (cp (9*m+3) (cj (2*m) (cmark []))),co 1 []⟩

theorem criticalC_sem (m : Nat) : sem (criticalC m) = critical m := by
  simp only [criticalC,sem,read_c11,read_cp,read_cj,read_cmark,read_co_one,read_nil,critical,A0]

def smallZeroTarget : Cfg := ⟨A,false,c11 (cp 25 (czz (co 1 []))),co 1 []⟩
def smallOneTarget : Cfg := ⟨A,false,c11 (cp 44 (co 16 [])),co 1 (cz 1 [])⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallZeroCheck : reachTarget smallZeroTarget 2000 (criticalC 0) = some 2027 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem smallOneCheck : reachTarget smallOneTarget 2000 (criticalC 1) = some 10028 := by decide

end H215.Compressed
namespace H215

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem smallZeroSem : Compressed.sem Compressed.smallZeroTarget = markedEdge 25 := by
  simp only [Compressed.smallZeroTarget,Compressed.sem,Compressed.read_c11,
    Compressed.read_cp,Compressed.read_czz,Compressed.read_co_one,Compressed.read_nil,
    markedEdge,A0] <;> rfl

theorem smallOneSem : Compressed.sem Compressed.smallOneTarget =
    A0 (pre [true,true] (P 44 (Ones 16 blank))) (cons true (Z 1 blank)) := by
  simp only [Compressed.smallOneTarget,Compressed.sem,Compressed.read_c11,
    Compressed.read_cp,Compressed.read_co_one,Compressed.read_co,Compressed.read_cz,
    Compressed.read_nil,A0] <;> rfl

attribute [local irreducible] run
theorem critical_small_zero : run 2027 (critical 0) = some (markedEdge 25) := by
  have h := Compressed.reachTarget_sound Compressed.smallZeroCheck
  rw [Compressed.criticalC_sem,smallZeroSem] at h
  exact h

theorem critical_small_one : run 10028 (critical 1) =
    some (A0 (pre [true,true] (P 44 (Ones 16 blank))) (cons true (Z 1 blank))) := by
  have h := Compressed.reachTarget_sound Compressed.smallOneCheck
  rw [Compressed.criticalC_sem,smallOneSem] at h
  exact h

#print axioms critical_small_zero
#print axioms critical_small_one
end H215
