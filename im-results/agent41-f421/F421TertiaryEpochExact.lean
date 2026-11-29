import F421TertiaryZeroExact

namespace BB6Coverage.Agent41F421.EpochWords
open F421TertiaryGuard (QBudget)

def tIter : Nat → Nat × Nat × List PC → Nat × Nat × List PC
  | 0, s => s
  | k+1, (a,b,cs) => tIter k (tNext a b cs)

theorem tertiaryEpochExact (n slack a b x y : Nat) (cs : List PC) (xs : List TC) (U : List Bool)
    (hp : primary (n+slack) a b cs) (hx : 3≤x) (hy : n+2≤y) (hc : counter xs=n) (hg : tailGood xs) :
    let (a',b',ds) := tIter n (a,b,cs)
    primary slack a' b' ds ∧ clear (tTailFinal xs) ∧ tailGood (tTailFinal xs) ∧
      reaches n (body a b x y cs xs U) (body a' b' (x+n) (y-n) ds (tTailFinal xs) U) := by
  induction n generalizing a b x y cs xs with
  | zero =>
    rw [tTailFinalZero xs hc]
    refine ⟨by simpa [tIter] using hp,zeroClear xs hc,hg,?_⟩
    simp only [Nat.add_zero,Nat.sub_zero]; exact ⟨0,by decide,rfl⟩
  | succ n ih =>
    obtain ⟨lo,c,hi,he,hclear,hvalid,hf,hz,hg',hc'⟩ := tailDecrease xs hg (by omega)
    rw [he] at hc hc' hg ⊢
    rw [show n+1+slack=n+slack+1 by omega] at hp
    have hs := primaryCycleExact (n+slack) a b x y cs lo hi c U hp hx (by omega) hvalid hclear hf hz
    rcases hn : tNext a b cs with ⟨a1,b1,cs1⟩
    rw [hn] at hs
    have hcount : counter (touch lo++target c::hi)=n := by omega
    have ht := ih a1 b1 (x+1) (y-1) cs1 (touch lo++target c::hi) hs.1 (by omega) (by omega) hcount hg'
    rcases he' : tIter n (a1,b1,cs1) with ⟨a2,b2,ds⟩
    rw [he',tTailFinalDecrement lo hi c hf hclear hg hc'] at ht
    simp only [tIter,hn,he']
    refine ⟨ht.1,ht.2.1,ht.2.2.1,?_⟩
    have h := reachesTrans hs.2 ht.2.2.2
    simpa only [show 1+n=n+1 by omega,show x+1+n=x+(n+1) by omega,show y-1-n=y-(n+1) by omega] using h


/-- The entire tertiary phase and its zero crossing have an exact primary
    endpoint independent of the tail, permitting certified arithmetic skips. -/
theorem tertiaryToSecondaryExact (n a b x y z r v : Nat) (cs : List PC) (xs : List TC) (V : List Bool)
    (hp : primary (n+1) a b cs) (hx : 3≤x) (hy : n+2≤y) (hr : 1≤r) (hc : counter xs=n) (hg : tailGood xs) :
    let (a1,b1,cs1) := tIter n (a,b,cs)
    let (a',b',ds) := tZeroNext a1 b1 cs1
    a'=2*2^ds.length-1 ∧ 3*2^ds.length-1≤b' ∧ pLower 3 ds ∧ QBudget 1 1 ds ∧ 3≤ds.length ∧
      tailGood (tTailFinal xs) ∧ clear (tTailFinal xs) ∧
      reaches (n+1) (body a b x y cs xs (zeroSuffix z r v V)) (secBody a' b' (x+n) (y-n) z r v ds (tTailFinal xs) V) := by
  have hs := tertiaryEpochExact n 1 a b x y cs xs (zeroSuffix z r v V) hp hx hy hc hg
  rcases he : tIter n (a,b,cs) with ⟨a1,b1,cs1⟩
  rw [he] at hs
  obtain ⟨hp1,hcl,hg1,ht⟩ := hs
  have hz := primaryZeroExact a1 b1 (x+n) (y-n) z r v cs1 (tTailFinal xs) V hp1 (by omega) (by omega) hr (tailValidOf _ hg1) hcl
  rcases he' : tZeroNext a1 b1 cs1 with ⟨a2,b2,ds⟩
  rw [he'] at hz
  obtain ⟨ha,hb,hpl,hqb,hds,hu⟩ := hz
  change (let (a',b',ds) := tZeroNext a1 b1 cs1; a'=2*2^ds.length-1 ∧ 3*2^ds.length-1≤b' ∧ pLower 3 ds ∧ QBudget 1 1 ds ∧ 3≤ds.length ∧ tailGood (tTailFinal xs) ∧ clear (tTailFinal xs) ∧ reaches (n+1) (body a b x y cs xs (zeroSuffix z r v V)) (secBody a' b' (x+n) (y-n) z r v ds (tTailFinal xs) V))
  rw [he']
  exact ⟨ha,hb,hpl,hqb,hds,hg1,hcl,reachesTrans ht hu⟩

#print axioms tertiaryEpochExact
#print axioms tertiaryToSecondaryExact
end BB6Coverage.Agent41F421.EpochWords
