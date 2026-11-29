import F421TertiaryEpochExact

namespace BB6Coverage.Agent41F421.Compressed
open BB6Coverage Agent31Pump Agent50Zipper EpochWords F421PostSecondarySeed
open F421TertiaryGuard
set_option maxRecDepth 10000
set_option maxHeartbeats 0
attribute [local irreducible] fBound tertiaryV tIter tZeroNext

/-- The primary state at the authentic second secondary seed is an exact
    closed arithmetic recurrence, with no dependence on the giant tail. -/
theorem blankTertiaryZeroExact (m : Machine) (hm : compatible table m) :
    ∃ (M S a b : Nat) (ds : List PC) (zs : List PC) (d : PC) (t n : Nat) (pos : Int),
      M=2^8215 ∧ S+1=2^8214 ∧
      (a,b,ds)=(let (a1,b1,cs1) := tIter S (15,39,tertiaryPrimary M); tZeroNext a1 b1 cs1) ∧
      a=2*2^ds.length-1 ∧ 3*2^ds.length-1≤b ∧ pLower 3 ds ∧ QBudget 1 1 ds ∧ 3≤ds.length ∧
      zs.length=8214 ∧ tailGood (tertiaryTail zs) ∧ 13≤d.p ∧ 9≤d.q ∧ 6*M-1≤t ∧
      fBound+24*M+4*M+12*M+(1+(4*M-9))+5+14+17+S+1≤n ∧
      run m n blank=some (embed ⟨3,pos,secBody a b (65*M-3+S) (t+3*M+M/2-3-S) (d.p-2) (d.q+1) 229369 ds (tTailFinal (tertiaryTail zs)) tertiaryV,[true]⟩) := by
  obtain ⟨zs,d,t,M,n,pos,hM,hlen,hgood,hp,hq,ht,hbound,hrun⟩ := blankTertiarySeed m hm
  have he : M=2^8214*2 := by rw [hM]; exact Nat.pow_succ 2 8214
  have hm2 : M/2=2^8214 := by rw [he,Nat.mul_div_cancel _ (by decide)]
  have hpow : 2≤2^8214 := Nat.pow_le_pow_right (n:=2) (by decide) (show 1≤8214 by decide)
  have hm4 : 4≤M := by omega
  have hcount := tertiaryCounter zs
  rw [hlen,←hm2] at hcount
  let N := counter (tertiaryTail zs)
  have hN : N+1=M/2 := hcount
  have hg : primary (N+1) 15 39 (tertiaryPrimary M) := by rw [hN]; exact tertiaryPrimaryGuard M hm4
  have hs := tertiaryToSecondaryExact N 15 39 (65*M-3) (t+3*M+M/2-3) (d.p-2) (d.q+1) 229369
      (tertiaryPrimary M) (tertiaryTail zs) tertiaryV hg (by omega) (by omega) (by omega) rfl hgood
  rcases hi : tIter N (15,39,tertiaryPrimary M) with ⟨a1,b1,cs1⟩
  rw [hi] at hs
  simp only at hs
  rcases hz : tZeroNext a1 b1 cs1 with ⟨a,b,ds⟩
  rw [hz] at hs
  obtain ⟨ha,hb,hpl,hqb,hds,htg,hcl,hreach⟩ := hs
  have hreach' : reaches (N+1) (tertiarySeedWord zs d t M) _ := hreach
  obtain ⟨k,p,hk,hk'⟩ := followFrontier m hm n (N+1) pos _ _ hrun hreach'
  refine ⟨M,N,a,b,ds,zs,d,t,k,p,hM,by omega,?_,ha,hb,hpl,hqb,hds,hlen,hgood,hp,hq,ht,by omega,hk'⟩
  rw [hi]
  exact hz.symm

#print axioms blankTertiaryZeroExact
end BB6Coverage.Agent41F421.Compressed
