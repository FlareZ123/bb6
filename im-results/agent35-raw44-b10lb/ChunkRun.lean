import LateSupport
set_option maxHeartbeats 0
namespace BB6.Agent35.Raw44B10LB.Late
open BB6Coverage BB6.Agent16PackedZip BB6.Agent10ZipAudit

theorem prun_add (p : PartialMachine) (a b : Nat) (z : Packed) :
  prun p (a+b) z = (prun p a z).bind (prun p b) := by
  induction a generalizing z with
  | zero => simp [prun]
  | succ a ih =>
    rw [Nat.succ_add, prun, prun]
    cases h : pstep p z with
    | none => rfl
    | some t => exact ih t

theorem prun_join (p : PartialMachine) (a b : Nat) (x y z : Packed)
    (ha : prun p a x = some y) (hb : prun p b y = some z) : prun p (a+b) x = some z := by
  rw [prun_add, ha]
  exact hb
#print axioms prun_join
end BB6.Agent35.Raw44B10LB.Late
