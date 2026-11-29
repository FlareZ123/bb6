import F421TailSplit

namespace BB6Coverage.Agent41F421.EpochWords
open Agent31Pump
open Regular (P Q Z E)
open F421DrainPlan (Row)

def tailFirst (c : Row) (M : Nat) : PC :=
  ⟨c.p-(M/2-2)-1,c.q+(M/2-2)/2+1⟩

def collapse57Word (zs : List PC) (d : PC) (t M : Nat) (U : List Bool) : List Bool :=
  rep P 15++rep Q 39++rep P 16++rep Q (24*M-17)++
  rep P (20*M-4)++rep Q (32*M-1)++rep P (38*M-2)++rep Q (16*M-1)++
  rep P (65*M-3)++E++rep Q (t+3*M+M/2-3)++
  near true (dec zs)++rep P (d.p-1)++rep Q (d.q+1)++U

/-- The last six edges of the secondary-to-tertiary boundary crossing.
    The bulk suffix has only one remaining mark; the even return moves the
    mark through the entire bulk suffix and leaves the unit-row barrier. -/
theorem collapse57Reach (c : Row) (cs : List Row) (ys : List PC) (d : PC) (t M : Nat) (U : List Bool)
    (hM : 4≤M) (hc : M/2<c.p) (hq : 2≤c.q)
    (hf : F421StrictCarryPlan.finish ((M/2-2)/2) cs = MergedDrain.rows false ys++[MergedDrain.toRow true d])
    (hv : ∀ x∈ys, 2≤x.p ∧ 2≤x.q) (hp : 2≤d.p) (hdq : 2≤d.q) :
    reaches 17 (collapse51Word c cs t M U) (collapse57Word (tailFirst c M::ys) d t M U) := by
  let zs := tailFirst c M::ys
  let r := t+3*M+M/2-2
  let ws : List PC := [⟨24*M-12,20*M-5⟩,⟨32*M+2,38*M-3⟩,⟨16*M+1,65*M-4⟩,⟨1,r⟩]++zs
  have hvs : valid ws := by
    intro x hx
    simp only [ws,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,zs] at hx
    rcases hx with ((rfl|rfl|rfl|rfl)|(rfl|hx))
    all_goals first | exact ⟨by dsimp [r,tailFirst]; omega,by dsimp [r,tailFirst]; omega⟩ | exact ⟨by have := hv x hx; omega,(hv x hx).2⟩
  have h₁ := carryNear 15 15 d.p ws (rep Q d.q++U) (by decide) (by omega) hvs
  have hq' : Q++rep Q d.q=rep Q (d.q+1) := by
    change rep Q 1++rep Q d.q=rep Q (d.q+1)
    rw [←Regular.repAdd,Nat.add_comm]
  let V := near true (dec zs)++rep P (d.p-1)++rep Q (d.q+1)++U
  have h₁' : reaches 1 (collapse51Word c cs t M U)
      (rep P 17++rep Q 16++rep P (24*M-13)++Z++rep Q (20*M-5)++
       rep P (32*M+1)++Z++rep Q (38*M-3)++rep P (16*M)++Z++rep Q (65*M-4)++Z++rep Q r++V) := by
    unfold collapse51Word
    rw [hf,GeneralDrain.nearAppend]
    change reaches 1 _ _
    have hlast : GeneralDrain.nearWord [MergedDrain.toRow true d]=rep P d.p++Z++rep Q d.q := by
      simp [GeneralDrain.nearWord,GeneralDrain.rowWord,MergedDrain.toRow]
    rw [hlast]
    change reaches 1 (rep P 15++rep Q 15++rep P (24*M-12)++rep Q (20*M-5)++
      rep P (32*M+2)++rep Q (38*M-3)++rep P (16*M+1)++rep Q (65*M-4)++P++rep Q r++
      rep P (tailFirst c M).p++rep Q (tailFirst c M).q++
      (near false ys++(rep P d.p++Z++rep Q d.q))++U) _
    simp only [ws,decAppend,nearAppend,dec,List.map_cons,List.map_nil,nearCons,nearSingleton,List.cons_append,List.nil_append] at h₁
    simp only [show rep P 0=[] by rfl,show rep P 1=P by simp [rep],show 24*M-12-1=24*M-13 by omega,
      show 32*M+2-1=32*M+1 by omega,show 16*M+1-1=16*M by omega,
      ite_true,ite_false,List.nil_append,List.append_nil,List.append_assoc] at h₁
    simp only [V,zs,tailFirst,nearCons,dec,List.map_cons,ite_true,ite_false,List.append_nil,List.append_assoc] at h₁ ⊢
    rw [←List.append_assoc Q (rep Q d.q),hq'] at h₁
    exact h₁
  have h₂ := threeMarkedDrain 17 16 (24*M-13) (20*M-5) (32*M+1) (38*M-3) (16*M) (65*M-4)
    (Z++rep Q r++V) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h₃ := zeroBarrierReturnDrain3 31 23 (24*M-20) (20*M-1) (32*M-2) (38*M-1) (16*M-1) (65*M-3) r V
    (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by dsimp [r]; omega)
  simp only [show 17+14=31 by decide,show 16+7=23 by decide,show 24*M-13-7=24*M-20 by omega,
    show 20*M-5+4=20*M-1 by omega,show 32*M+1-3=32*M-2 by omega,show 38*M-3+2=38*M-1 by omega,
    show 65*M-4+1=65*M-3 by omega,List.append_assoc] at h₂
  simp only [show 31+8=39 by decide,show 23-7=16 by decide,show 24*M-20+3=24*M-17 by omega,
    show 20*M-1-3=20*M-4 by omega,show 32*M-2+1=32*M-1 by omega,
    show 38*M-1-1=38*M-2 by omega,List.append_assoc] at h₃
  simp only [List.append_assoc] at h₁'
  have h := reachesTrans (reachesTrans h₁' h₂) h₃
  simpa only [collapse57Word,V,zs,r,show t+3*M+M/2-2-1=t+3*M+M/2-3 by omega,List.append_assoc] using h

#print axioms collapse57Reach
end BB6Coverage.Agent41F421.EpochWords

namespace BB6Coverage.Agent41F421.Compressed
open BB6Coverage Agent31Pump Agent50Zipper EpochWords F421PostSecondarySeed
open F421TertiaryGuard F421BulkProfile
open Regular (P Q)
set_option maxRecDepth 10000
set_option maxHeartbeats 0

def oword (zs : List PC) (d : PC) (t M : Nat) : List Bool := collapse57Word zs d t M mTail

attribute [local irreducible] fBound

/-- The actual blank-tape F421 reaches the next tertiary seed, completing
    the 57-edge compressed boundary crossing. All 8214 marked suffix
    rows are retained symbolically rather than enumerating their runs. -/
theorem blankPostSecondaryO (m : Machine) (hm : compatible table m) :
    ∃ zs d t M n pos, M=2^8215 ∧ zs.length=8214 ∧
      (∀ z∈zs, 2≤z.p ∧ 2≤z.q) ∧ 2≤d.p ∧ 2≤d.q ∧ 6*M-1≤t ∧
      fBound+24*M+4*M+12*M+(1+(4*M-9))+5+14+17≤n ∧
      run m n blank=some (embed ⟨3,pos,oword zs d t M,[true]⟩) := by
  obtain ⟨ks,c,cs,t,n,pos,hl,hbulk,hrev,ht,hn,hr⟩ := blankPostSecondaryN m hm
  let M := 2^ks.length
  have hM : 4≤M := Nat.pow_le_pow_right (n:=2) (by decide) (show 2≤ks.length by omega)
  have hlen : cs.length+1=ks.length := by
    have h := congrArg List.length hrev
    simpa [dec] using h.symm
  have hcs : cs.length=8214 := by omega
  have hnon : cs≠[] := by intro h; rw [h] at hcs; contradiction
  have hM2 : M=2^cs.length*2 := by
    dsimp [M]; rw [←hlen,Nat.pow_succ]
  have hM2' : M/2=2^cs.length := by rw [hM2,Nat.mul_div_cancel _ (by decide)]
  have hpow : 2^cs.length=2^(cs.length-1)*2 := by
    calc
      2^cs.length = 2^(cs.length-1+1) := congrArg (fun k : Nat => 2^k) (by omega)
      _ = _ := Nat.pow_succ _ _
  have hM4 : M/2/2=2^(cs.length-1) := by rw [hM2',hpow,Nat.mul_div_cancel _ (by decide)]
  have hgood := bulkCarryZero (M/2) ks hbulk (by omega)
  rw [hrev] at hgood
  change M/2<c.p ∧ 2≤c.q ∧ F421StrictCarryPlan.good (M/2-(M/2+1)/2) (MergedDrain.rows true cs) at hgood
  obtain ⟨hc,hcq,hgood⟩ := hgood
  have hg : F421StrictCarryPlan.good (2^(cs.length-1)) (MergedDrain.rows true cs) := by
    rw [show M/2-(M/2+1)/2=M/2/2 by omega,hM4] at hgood
    exact hgood
  obtain ⟨ys,d,hf,hv,hp,hq,hylen⟩ := finishAllButLast cs hnon hg
  have hf' : F421StrictCarryPlan.finish ((M/2-2)/2) (MergedDrain.rows true cs)=MergedDrain.rows false ys++[MergedDrain.toRow true d] := by
    simpa only [show (M/2-2)/2=2^(cs.length-1)-1 by omega] using hf
  let zs := tailFirst (MergedDrain.toRow true c) M::ys
  have hReach : reaches 17 (nword c cs t M) (oword zs d t M) := collapse57Reach _ _ _ _ _ _ _ hM hc hcq hf' hv hp hq
  obtain ⟨k,p,hk,hk'⟩ := followFrontier m hm n 17 pos _ _ hr hReach
  refine ⟨zs,d,t,M,k,p,by simp [M,hl],by simp only [zs,List.length_cons]; omega,?_,hp,hq,ht,?_,hk'⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · change 2≤c.p-(M/2-2)-1 ∧ 2≤c.q+(M/2-2)/2+1
      exact ⟨by omega,by omega⟩
    · exact hv x hx
  · exact Nat.le_trans (Nat.add_le_add_right hn _) hk

#print axioms blankPostSecondaryO
end BB6Coverage.Agent41F421.Compressed
