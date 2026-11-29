import F421CreditGap

namespace F421CreditLedger
open F421SecondaryLifetimes F421TertiaryGuard BB6Coverage.Agent41F421.EpochWords

def QGap (B : Nat) : List PC → Prop
  | [] => True
  | c::cs => (c.q=3*B-1 ∨ 3*B+2≤c.q) ∧ QGap (2*B) cs

theorem creditGapToQ (B p : Nat) (ts : List Tag) (cs : List PC)
    (hB : 1≤B) (hg : CreditGap B p ts) (he : augQ B cs=creditDiff p ts) : QGap B cs := by
  induction cs generalizing B p ts with
  | nil => trivial
  | cons c cs ih =>
    cases ts with
    | nil => simp [augQ,creditDiff] at he
    | cons t ts =>
      rcases t with ⟨l,q⟩
      simp only [augQ,creditDiff,List.cons.injEq] at he
      refine ⟨?_,ih (2*B) q ts (by omega) hg.2 he.2⟩
      rcases hg.1 with h|h
      · left; omega
      · right; omega

#print axioms creditGapToQ
end F421CreditLedger
