import ZeroLABase
import ZipPrefixAudit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent43.Raw54ZeroLA
open BB6Coverage BB6Coverage.Agent50Zipper BB6Coverage.Agent10ZipAudit
open BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6.Agent31ThreeHole
open BB6.Agent10ZipAudit BB6.Agent48PrefixAudit BB6.Agent46StateClosure

def checkAt (B : Nat) (p : PartialMachine) (cut t : Nat) (z : Z) : Cut → Bool
  | .unresolved => true
  | .closed a => BB6.Agent48PrefixAudit.checkAt B p t z a
  | .bounded q C _ => tableOK p q && decide (C ≤ B)
  | .state mask => stateCheck p mask
  | .split n s kids => match advance p t z n with
    | none => false
    | some c => queryAt B p n s c && allMoves (fun mv =>
        if mv.next.val ≤ cut then
          checkAt B (refine p s (some mv)) (nextCut cut mv) n c (kids mv)
        else true)
termination_by structural a => a

theorem checkAt_eq (B : Nat) (p : PartialMachine) (cut : Nat) (a : Cut)
    (t : Nat) (z : Z) (h : zrun p t BB6Coverage.Agent31Pump.start = some z) :
    checkAt B p cut t z a = BB6.Agent46CanonicalCut.check B p cut a := by
  induction a generalizing p cut t z with
  | unresolved => rfl
  | closed a => exact BB6.Agent48PrefixAudit.checkAt_eq B p a t z h
  | bounded q C safe => rfl
  | state mask => rfl
  | split n s kids ih =>
    rw [checkAt,BB6.Agent46CanonicalCut.check,advance_eq p t z h]
    cases hr : zrun p n BB6Coverage.Agent31Pump.start with
    | none => simp [zipQueryOK,zipRead,hr]
    | some c =>
      simp only [queryAt_eq B p n s c hr]
      by_cases hq : zipQueryOK B p n s = true
      · have hq' : queryAt B p n s c = true := (queryAt_eq B p n s c hr).trans hq
        have hu := queryAt_hole B p n s c hq'
        simp only [hq,Bool.true_and]
        apply congrArg allMoves
        funext mv
        by_cases hm : mv.next.val ≤ cut
        · simp only [hm,if_pos]
          exact ih mv (refine p s (some mv)) (nextCut cut mv) n c (refineRun p s mv hu n BB6Coverage.Agent31Pump.start c hr)
        · simp [hm]
      · have hf : zipQueryOK B p n s = false := Bool.eq_false_iff.mpr hq
        simp only [hf,Bool.false_and]

def prefixCheck (B : Nat) (p : PartialMachine) (cut : Nat) (a : Cut) : Bool := checkAt B p cut 0 BB6Coverage.Agent31Pump.start a

theorem prefixCheck_eq (B : Nat) (p : PartialMachine) (cut : Nat) (a : Cut) :
    prefixCheck B p cut a = BB6.Agent46CanonicalCut.check B p cut a := checkAt_eq B p cut a 0 BB6Coverage.Agent31Pump.start rfl

#print axioms prefixCheck_eq
end BB6.Agent43.Raw54ZeroLA
