import F421TertiarySeed

namespace BB6Coverage.Agent41F421.Compressed
open BB6Coverage Agent31Pump Agent50Zipper EpochWords F421PostSecondarySeed
open F421TertiaryGuard
set_option maxRecDepth 10000
set_option maxHeartbeats 0
attribute [local irreducible] fBound tertiaryV

/-- Every completion reaches the next secondary phase, after the entire
    8214-bit tertiary countdown. The primary endpoint remains existential. -/
theorem blankTertiaryZero (m : Machine) (hm : compatible table m) :
    ∃ a b ds ys z r x y n pos, a=2*2^ds.length-1 ∧ 3*2^ds.length-1≤b ∧
      pLower 3 ds ∧ QBudget 1 1 ds ∧ 3≤ds.length ∧ ys.length=8214 ∧
      tailGood ys ∧ clear ys ∧ 11≤z ∧ 10≤r ∧ 2^8214+4≤x ∧ 2^8214+3≤y ∧
      fBound+24*2^8215+4*2^8215+12*2^8215+(1+(4*2^8215-9))+5+14+17+2^8214≤n ∧
      run m n blank=some (embed ⟨3,pos,secBody a b x y z r 229369 ds ys tertiaryV,[true]⟩) := by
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
  obtain ⟨a,b,ds,ys,ha,hb,hpl,hqb,hds,hys,htg,hcl,hreach⟩ :=
    tertiaryToSecondary N 15 39 (65*M-3) (t+3*M+M/2-3) (d.p-2) (d.q+1) 229369
      (tertiaryPrimary M) (tertiaryTail zs) tertiaryV hg (by omega) (by omega) (by omega) rfl hgood
  have hreach' : reaches (N+1) (tertiarySeedWord zs d t M) _ := hreach
  obtain ⟨k,p,hk,hk'⟩ := followFrontier m hm n (N+1) pos _ _ hrun hreach'
  refine ⟨a,b,ds,ys,d.p-2,d.q+1,65*M-3+N,t+3*M+M/2-3-N,k,p,ha,hb,hpl,hqb,hds,?_,htg,hcl,by omega,by omega,by omega,by omega,?_,hk'⟩
  · simpa [tertiaryTail,hlen] using hys
  · rw [hM] at hbound
    omega

#print axioms blankTertiaryZero
end BB6Coverage.Agent41F421.Compressed
