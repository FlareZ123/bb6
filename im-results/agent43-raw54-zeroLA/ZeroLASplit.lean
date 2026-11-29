import ZeroLAPrefix
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent43.Raw54ZeroLA
open BB6Coverage BB6Coverage.Agent50Zipper BB6Coverage.Agent10ZipAudit
open BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6.Agent31ThreeHole
open BB6.Agent10ZipAudit BB6.Agent48PrefixAudit BB6.Agent46StateClosure

theorem splitAt_of (B : Nat) (p : PartialMachine) (cut t : Nat) (z : Z)
    (n : Nat) (s : Slot) (kids : Move → Cut) (c : Z)
    (ha : advance p t z n = some c) (hq : queryAt B p n s c = true)
    (hk : ∀ mv, (if mv.next.val ≤ cut then
          checkAt B (refine p s (some mv)) (nextCut cut mv) n c (kids mv)
        else true) = true) :
    checkAt B p cut t z (.split n s kids) = true := by
  simp only [checkAt,ha,hq,Bool.true_and]
  exact allMoves_of _ hk

theorem fin6_cases (q : Fin 6) : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega

#print axioms splitAt_of
#print axioms fin6_cases
end BB6.Agent43.Raw54ZeroLA
