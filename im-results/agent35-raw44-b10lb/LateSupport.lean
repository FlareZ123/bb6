import PackedZipAudit
import ZipThreeHoleAudit
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6.Agent35.Raw44B10LB.Late
open BB6Coverage BB6.Agent10ZipAudit BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent50TNFPilot BB6.Agent10ZipAudit BB6.Agent16PackedZip

theorem weight_le (p : PartialMachine) (s : Slot) (n B : Nat) (h : n + 6 ≤ B) : weightOK p s n B = true := by
  unfold weightOK possibleDelays
  rw [List.all_eq_true]
  intro d hd
  have hd' := List.mem_range.mp (List.mem_filter.mp hd).1
  apply decide_eq_true
  omega

theorem last_checked (B : Nat) (p : PartialMachine) (n : Nat) (s : Slot)
    (hb : n+6 ≤ B) (hr : pread p n = some s) (hh : p s = none) (ht : restOK p s = true) :
    zipCheck B p (.last n s) = true := by
  rw [zipCheck,zipQueryOK,←pread_eq,hr,hh,weight_le p s n B hb,ht]
  simp

theorem cycle_checked (B : Nat) (p : PartialMachine) (e k : Nat) (r : Bool) (b : Int)
    (hk : 0 < k) (hc : pcycle p e k r b = true) : zipCheck B p (.cycle e k r b) = true := by
  rw [zipCheck,←pcycle_eq,hc]
  simp [hk]
#print axioms last_checked
#print axioms cycle_checked
end BB6.Agent35.Raw44B10LB.Late
