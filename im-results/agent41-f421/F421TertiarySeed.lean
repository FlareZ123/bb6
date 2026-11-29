import F421TertiarySeedBudget

namespace BB6Coverage.Agent41F421.EpochWords
open Agent31Pump
open Regular (P Q Z R E repAdd rotateP rotateQ)
open F421BulkProfile F421TertiaryGuard

theorem shiftedTertiaryTail (cs : List PC) (hv : ∀ c∈cs, 2≤c.p ∧ 2≤c.q) :
    shifted (tertiaryTail cs)=near true (dec cs) := by
  unfold shifted tertiaryTail near dec MergedDrain.rows
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro c hc
  have h := hv c hc
  simp [Function.comp_def,shiftRow,tertiaryCell,MergedDrain.toRow,show c.p-2+1=c.p-1 by omega,show c.q-1+1=c.q by omega]

theorem shiftZeroSuffixFull (z r v : Nat) (V : List Bool) :
    [true]++zeroSuffix z r v V=rep P (z+1)++rep Q r++Z++rep Q (v+1)++[true]++V := by
  have h : [false]++Z++rep P v++R++V=Z++rep Q (v+1)++[true]++V := by
    rw [show [false]++Z=Z++[false] from rfl,List.append_assoc Z,rotateQ]
    simp only [List.append_assoc]
    rw [←List.append_assoc [false],show [false]++R=Q++[true] from rfl]
    simp only [List.append_assoc]
    rw [←List.append_assoc (rep Q v) Q,show rep Q v++Q=rep Q (v+1) by change rep Q v++rep Q 1=_; rw [←repAdd]]
  rw [shiftZeroSuffix]
  simp only [List.append_assoc] at h ⊢
  rw [h]

def tertiaryPrimary (M : Nat) : List PC := [⟨38*M-2,16*M-1⟩,⟨20*M-4,32*M-1⟩,⟨16,24*M-17⟩]

theorem tertiaryPrimaryGuard (M : Nat) (hM : 4≤M) : primary (M/2) 15 39 (tertiaryPrimary M) := by
  refine ⟨rfl,by decide,?_,?_⟩
  · intro c hc
    simp only [tertiaryPrimary,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl|rfl <;> dsimp <;> omega
  · refine ⟨_,_,_,[],rfl,?_,?_,?_,by simp [qMod]⟩ <;> dsimp <;> omega

end BB6Coverage.Agent41F421.EpochWords

namespace BB6Coverage.Agent41F421.Compressed
open BB6Coverage Agent31Pump Agent50Zipper EpochWords F421PostSecondarySeed
open F421BulkProfile F421TertiaryGuard
open Regular (P Q Z R E repAdd rotateP rotateQ)
set_option maxRecDepth 10000
set_option maxHeartbeats 0

def tertiaryV : List Bool := [false]++rep P 49147++rep Q 835585++collapseTail

theorem tertiarySuffixShape (d : PC) (hp : 2≤d.p) :
    [true]++zeroSuffix (d.p-2) (d.q+1) 229369 tertiaryV=rep P (d.p-1)++rep Q (d.q+1)++mTail := by
  rw [shiftZeroSuffixFull,show d.p-2+1=d.p-1 by omega]
  have h : [true]++tertiaryV=rep P 49148++rep Q 835585++collapseTail := by
    unfold tertiaryV
    simp only [List.append_assoc]
    rw [←List.append_assoc [true] [false],show [true]++[false]=P from rfl]
    rw [←List.append_assoc P (rep P 49147),show P++rep P 49147=rep P 49148 by change rep P 1++rep P 49147=_; rw [←repAdd]]
  unfold mTail
  simp only [List.append_assoc] at h ⊢
  rw [h]

attribute [local irreducible] fBound collapseTail tertiaryV

def tertiarySeedWord (zs : List PC) (d : PC) (t M : Nat) : List Bool :=
  body 15 39 (65*M-3) (t+3*M+M/2-3) (tertiaryPrimary M) (tertiaryTail zs) (zeroSuffix (d.p-2) (d.q+1) 229369 tertiaryV)

theorem owordEq (zs : List PC) (d : PC) (t M : Nat) (hv : ∀ c∈zs, 2≤c.p ∧ 2≤c.q) (hp : 2≤d.p) :
    oword zs d t M=tertiarySeedWord zs d t M := by
  let U := zeroSuffix (d.p-2) (d.q+1) 229369 tertiaryV
  let y := t+3*M+M/2-3
  have hs := shiftTail (tertiaryTail zs) U
  rw [shiftedTertiaryTail zs hv] at hs
  have ht : R++tail (tertiaryTail zs) U=[true]++near true (dec zs)++[true]++U := by
    change ([true]++[true])++tail (tertiaryTail zs) U=_
    rw [List.append_assoc,hs]
    simp only [List.append_assoc]
  have he : E++rep Q y=Q++rep P y++[true] := by
    change (Q++[true])++rep Q y=_
    rw [List.append_assoc,rotateP]
    simp only [List.append_assoc]
  have hlast := tertiarySuffixShape d hp
  change [true]++U=_ at hlast
  unfold oword collapse57Word tertiarySeedWord body
  change rep P 15++rep Q 39++rep P 16++rep Q (24*M-17)++rep P (20*M-4)++rep Q (32*M-1)++rep P (38*M-2)++rep Q (16*M-1)++rep P (65*M-3)++E++rep Q y++near true (dec zs)++rep P (d.p-1)++rep Q (d.q+1)++mTail =
    rep P 15++rep Q 39++pw false (tertiaryPrimary M)++rep P (65*M-3)++Q++rep P y++R++tail (tertiaryTail zs) U
  simp only [tertiaryPrimary,wordCons,Bool.false_eq_true,ite_false,List.append_nil]
  have hnil : pw false []=[] := rfl
  rw [hnil]
  simp only [List.append_assoc,List.nil_append] at ht he hlast ⊢
  rw [ht]
  rw [hlast]
  rw [←List.append_assoc E (rep Q y),he]
  simp only [List.append_assoc]

/-- Strengthen the accepted edge-57 source trace to the guarded tertiary seed,
    retaining the complete positional budget and the authentic suffix. -/
theorem blankTertiarySeedWide (m : Machine) (hm : compatible table m) :
    ∃ zs d t M n pos, M=2^8215 ∧ zs.length=8214 ∧ tailGood (tertiaryTail zs) ∧ rWide (tertiaryTail zs) ∧
      13≤d.p ∧ 9≤d.q ∧ 6*M-1≤t ∧
      fBound+24*M+4*M+12*M+(1+(4*M-9))+5+14+17≤n ∧
      run m n blank=some (embed ⟨3,pos,tertiarySeedWord zs d t M,[true]⟩) := by
  obtain ⟨ks,c,cs,t,n,pos,hl,hbulk,hrev,ht,hn,hr⟩ := blankPostSecondaryN m hm
  let M := 2^ks.length
  have hM : 4≤M := Nat.pow_le_pow_right (n:=2) (by decide) (show 2≤ks.length by omega)
  have hlen : cs.length+1=ks.length := by
    have h := congrArg List.length hrev
    simpa [dec] using h.symm
  have hcs : cs.length=8214 := by omega
  have hnon : cs≠[] := by intro h; rw [h] at hcs; contradiction
  have hM2 : M=2^cs.length*2 := by dsimp [M]; rw [←hlen,Nat.pow_succ]
  have hM2' : M/2=2^cs.length := by rw [hM2,Nat.mul_div_cancel _ (by decide)]
  have hpow : 2^cs.length=2^(cs.length-1)*2 := by
    calc
      2^cs.length = 2^(cs.length-1+1) := congrArg (fun k : Nat => 2^k) (by omega)
      _ = _ := Nat.pow_succ _ _
  have hM4 : M/2/2=2^(cs.length-1) := by rw [hM2',hpow,Nat.mul_div_cancel _ (by decide)]
  have hg := reverseBudgetOf 1 ks (by decide) hbulk
  rw [hrev] at hg
  have hc : 14*(M/2)≤c.p+1 := by rw [hM2']; simpa only [Nat.one_mul] using hg.1
  have hcq : 7*(M/2)+2≤c.q := by rw [hM2']; simpa only [Nat.one_mul] using hg.2.1
  obtain ⟨ys,d,hf,hv,hp,hq,hylen,hy,hw⟩ := finishAllButLastWide cs hnon hg.2.2
  have hf' : F421StrictCarryPlan.finish ((M/2-2)/2) (MergedDrain.rows true cs)=MergedDrain.rows false ys++[MergedDrain.toRow true d] := by
    simpa only [show (M/2-2)/2=2^(cs.length-1)-1 by omega] using hf
  let z := tailFirst (MergedDrain.toRow true c) M
  let zs := z::ys
  have hz : M/2+1≤z.p-2 ∧ 2≤z.q-1 := by
    change M/2+1≤c.p-(M/2-2)-1-2 ∧ 2≤c.q+(M/2-2)/2+1-1
    omega
  have hzvalid : 2≤z.p ∧ 2≤z.q := by omega
  have hzlen : zs.length=cs.length := by simp only [zs,List.length_cons]; omega
  have hcount := tertiaryCounter zs
  rw [hzlen,←hM2'] at hcount
  have hgood : tailGood (tertiaryTail zs) := by
    change counter (tertiaryTail zs)+2≤z.p-2 ∧ 2≤z.q-1 ∧ tailGood (tertiaryTail ys)
    exact ⟨by omega,hz.2,hy⟩
  have hwide : rWide (tertiaryTail zs) := by
    change 2^((tertiaryTail ys).length+1)≤z.q-1 ∧ rWide (tertiaryTail ys)
    have he : (tertiaryTail ys).length+1=cs.length := by simpa [tertiaryTail] using hylen
    rw [he,←hM2']
    exact ⟨by change M/2≤c.q+(M/2-2)/2+1-1; omega,hw⟩
  have hvzs : ∀ x∈zs, 2≤x.p ∧ 2≤x.q := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact hzvalid
    · exact hv x hx
  have hReach : reaches 17 (nword c cs t M) (oword zs d t M) := collapse57Reach _ _ _ _ _ _ _ hM (by change M/2<c.p; omega) (by change 2≤c.q; omega) hf' hv (by omega) (by omega)
  obtain ⟨k,p,hk,hk'⟩ := followFrontier m hm n 17 pos _ _ hr hReach
  rw [owordEq zs d t M hvzs (by omega)] at hk'
  refine ⟨zs,d,t,M,k,p,by simp [M,hl],hzlen.trans hcs,hgood,hwide,hp,hq,ht,Nat.le_trans (Nat.add_le_add_right hn _) hk,hk'⟩

theorem blankTertiarySeed (m : Machine) (hm : compatible table m) :
    ∃ zs d t M n pos, M=2^8215 ∧ zs.length=8214 ∧ tailGood (tertiaryTail zs) ∧
      13≤d.p ∧ 9≤d.q ∧ 6*M-1≤t ∧
      fBound+24*M+4*M+12*M+(1+(4*M-9))+5+14+17≤n ∧
      run m n blank=some (embed ⟨3,pos,tertiarySeedWord zs d t M,[true]⟩) := by
  obtain ⟨zs,d,t,M,n,pos,hM,hlen,hg,_,hp,hq,ht,hn,hr⟩ := blankTertiarySeedWide m hm
  exact ⟨zs,d,t,M,n,pos,hM,hlen,hg,hp,hq,ht,hn,hr⟩

#print axioms shiftedTertiaryTail
#print axioms owordEq
#print axioms blankTertiarySeed
end BB6Coverage.Agent41F421.Compressed
