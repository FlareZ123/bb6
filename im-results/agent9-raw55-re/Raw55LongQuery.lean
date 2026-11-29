import PackedZipAudit
import ZipThreeHoleAudit

namespace BB6.Agent9Raw55LongQuery
open BB6Coverage BB6Coverage.Agent50Zipper BB6.Agent16PackedZip
open BB6.Agent31ThreeHole BB6.Agent10ZipAudit BB6Coverage.Agent10ZipAudit
open BB6.Agent13BlankDelay BB6.Agent50TNFPilot

/-- Concatenation of exact runs in the already-certified packed zipper. -/
theorem prun_add (p : PartialMachine) (n k : Nat) (z : Packed) :
    prun p (n+k) z = (prun p n z).bind (prun p k) := by
  induction n generalizing z with
  | zero => simp [prun]
  | succ n ih =>
    rw [show n+1+k=n+k+1 by omega]
    simp only [prun]
    cases pstep p z with
    | none => rfl
    | some t => exact ih t

/-- Join two individually kernel-checked blocks without replaying either. -/
theorem append {p : PartialMachine} {n k : Nat} {z x y : Packed}
    (a : prun p n z = some x) (b : prun p k x = some y) :
    prun p (n+k) z = some y := by
  rw [prun_add,a]
  exact b

/-- A checkpointed packed run discharges exactly the existing last-hole check. -/
theorem last_of_run (B : Nat) (p : PartialMachine) (n : Nat) (s : Slot)
    (z : Packed) (hr : prun p n (pack BB6Coverage.Agent31Pump.start) = some z)
    (hs : read z = s) (hh : p s = none)
    (hw : weightOK p s n B = true) (hrest : restOK p s = true) :
    zipCheck B p (.last n s) = true := by
  have hread : zipRead p n = some s := by
    rw [← pread_eq, pread, hr, Option.map_some, hs]
  simp [zipCheck,zipQueryOK,hread,hh,hw,hrest]

#print axioms prun_add
#print axioms append
#print axioms last_of_run
end BB6.Agent9Raw55LongQuery
