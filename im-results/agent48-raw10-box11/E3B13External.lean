import BankRows
import E3B13Hard0Proof
import E3B13Hard1Proof
import BlockFARBridge
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent48E3B13
open BB6Coverage BB6.Agent49BoxBridge BB6.Agent48Bank
open BB6.Agent49Box6 (fromCodes partialEq partialEq_sound)
def smallBank : List (Σ p : PartialMachine, Cert p) := [row9,row10,row267,row268,row269,row270,row437,row438,row439,row440,row441,row442,row443,row536,row537,row538,row539,row540,row541,row542,row543,row544]
def p0 : PartialMachine := fromCodes #[8,14,11,13,17,13,11,22,3,5,4,25]
def p1 : PartialMachine := fromCodes #[8,14,11,13,17,13,11,22,3,13,4,25]
theorem same0 : p0 = BB6BlockFAR.partialTable BB6BlockFAR.E3B13Hard0.machine := partialEq_sound (by decide +kernel)
theorem same1 : p1 = BB6BlockFAR.partialTable BB6BlockFAR.E3B13Hard1.machine := partialEq_sound (by decide +kernel)
def ext (p : PartialMachine) : Bool := partialEq p p0 || partialEq p p1 || bankCheck smallBank p
theorem ext_sound (B : Nat) (p : PartialMachine) (h : ext p = true) (m : Machine) (hm : compatible p m) : DecidedBelow B m := by
  simp only [ext,Bool.or_eq_true] at h
  rcases h with (h0 | h1) | hb
  · rw [partialEq_sound h0,same0] at hm
    exact Or.inl (BB6BlockFAR.transfer_never BB6BlockFAR.E3B13Hard0.machine m hm BB6BlockFAR.E3B13Hard0.never)
  · rw [partialEq_sound h1,same1] at hm
    exact Or.inl (BB6BlockFAR.transfer_never BB6BlockFAR.E3B13Hard1.machine m hm BB6BlockFAR.E3B13Hard1.never)
  · exact bankCheck_sound smallBank B p hb m hm
#print axioms ext_sound

open BB6.Agent48Box12 BB6.Agent48PackedFinite
open BB6.Agent49Box (Fits)
open BB6.Agent49Box6 (code decode code_ok)
theorem splitAll (B : Nat) (p : PartialMachine) (s : Slot)
    (h : ∀ v ∈ List.range 25, ∀ m, Fits BB6.Agent48Box11.baseBox m → compatible (refine p s (decode v)) m → DecidedBelow B m)
    (m : Machine) (hm : Fits BB6.Agent48Box11.baseBox m) (hp : compatible p m) : DecidedBelow B m := by
  have hc := code_ok (m s)
  apply h (code (m s)) (List.mem_range.mpr hc.1) m hm
  rw [hc.2]
  exact compatible_refine p m s hp
end BB6.Agent48E3B13
