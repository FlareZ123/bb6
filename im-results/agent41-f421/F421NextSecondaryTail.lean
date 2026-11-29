import F421TertiaryExactSeed
import F421SecondaryEpoch

namespace BB6Coverage.Agent41F421.EpochWords
open Agent31Pump
open Regular (P Q Z R)

/-- Mark every row after the tertiary zero crossing, with one extra marked
    row at the formerly unmarked barrier. -/
def newSecondaryTail (xs : List TC) (z r : Nat) : List TC :=
  xs.map (fun c => ⟨c.z,c.r+1,true⟩) ++ [⟨z,r,true⟩]

theorem newSecondaryCount (xs : List TC) (z r : Nat) :
    counter (newSecondaryTail xs z r)+1=2^(xs.length+1) := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    change 1+2*counter (newSecondaryTail cs z r)+1=2^(cs.length+1+1)
    rw [Nat.pow_succ]
    omega

theorem newSecondaryGood (xs : List TC) (z r : Nat) (hg : tailGood xs) (hw : rWide xs)
    (hz : 2≤z) (hr : 2≤r) : stailGood (newSecondaryTail (tTailFinal xs) z r) := by
  induction xs with
  | nil => exact ⟨hz,by simpa [counter] using hr,trivial⟩
  | cons c cs ih =>
    change 2≤c.z-counter (c::cs) ∧ counter (newSecondaryTail (tTailFinal cs) z r)+2≤c.r+counter cs+bit c.f+1 ∧ _
    have hc := newSecondaryCount (tTailFinal cs) z r
    rw [tTailFinalLength] at hc
    have h1 := hg.1
    have h2 := hw.1
    exact ⟨by omega,by omega,ih hg.2.2 hw.2⟩

theorem newSecondaryShape (a b x y z r v : Nat) (cs : List PC) (xs : List TC) (V : List Bool) :
    secBody a b x y z r v cs xs V=sbody a b x y cs (newSecondaryTail xs z r) (Q++rep P v++R++V) := by
  have hh : stail (newSecondaryTail xs z r) (Q++rep P v++R++V)=secCells xs++Z++rep Q z++rep P r++Q++rep P v++R++V := by
    induction xs with
    | nil => simp [newSecondaryTail,stail,scell,secCells,List.append_assoc]
    | cons c cs ih =>
      change stail (⟨c.z,c.r+1,true⟩::newSecondaryTail cs z r) _=_
      simp only [stail,List.flatMap_cons,scell,ite_true] at ⊢
      have h : List.flatMap scell (newSecondaryTail cs z r) ++ (Q++rep P v++R++V)=_ := ih
      simp only [secCells,List.flatMap_cons,List.append_assoc] at h ⊢
      rw [h]
  unfold secBody sbody
  rw [hh]
  simp only [List.append_assoc]

#print axioms newSecondaryGood
#print axioms newSecondaryShape
end BB6Coverage.Agent41F421.EpochWords
