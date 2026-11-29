import ZipAuditCore
set_option maxHeartbeats 0
namespace BB6.Agent43.Raw54RootOneRFChunk
open BB6Coverage BB6Coverage.Agent50Zipper BB6Coverage.Agent50SideCycle BB6Coverage.Agent10ZipAudit

theorem window_add (p : PartialMachine) (r : Bool) (b : Int) (n k : Nat) (z : Z) :
    zipWindow p r b (n+k) z = (zipWindow p r b n z).bind (zipWindow p r b k) := by
  induction n generalizing z with
  | zero => simp [zipWindow]
  | succ n ih =>
    rw [show n+1+k=n+k+1 by omega]
    by_cases hs : side r b z.h
    · simp only [zipWindow,hs,ite_eq_left]
      cases h : step p z with
      | none => simp
      | some t => simp only [Option.bind_some,ih]
    · simp [zipWindow,hs]

theorem window_join {p : PartialMachine} {r : Bool} {b : Int} {n k : Nat} {a c d : Z}
    (h : zipWindow p r b n a = some c) (g : zipWindow p r b k c = some d) :
    zipWindow p r b (n+k) a = some d := by
  rw [window_add,h]; exact g
#print axioms window_join
end BB6.Agent43.Raw54RootOneRFChunk
