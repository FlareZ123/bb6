import F421BulkK

namespace BB6Coverage.Agent41F421.Compressed
open BB6Coverage Agent31Pump Agent50Zipper EpochWords F421PostSecondarySeed
open F421TertiaryGuard F421PendingData F421BulkProfile
open Regular (P Q E)
set_option maxRecDepth 10000
set_option maxHeartbeats 0

attribute [local irreducible] hword fBound

def afterITail : List Bool := Regular.oddOutputs (sSegs remainingTail.tail)++P++postSuffix

theorem tailSplitI : remainingTail=⟨24575,548864,false⟩::remainingTail.tail := by rfl

theorem afterFTailEq : afterFTail=rep P 49150++rep Q 835584++rep P 24575++Regular.Z++rep Q 548863++afterITail := by
  unfold afterFTail afterITail
  rw [tailSplitI]
  simp only [sSegs,List.map_cons,Regular.oddOutputs,List.flatMap_cons,Regular.oddOutputOne,List.tail_cons,List.append_assoc]

def iword (is : List PC) (t M : Nat) : List Bool :=
  rep P (40*M-1)++rep Q (36*M-1)++pw false (is++[⟨2*M-1,t+3*M⟩,⟨20*M,64*M-3⟩])++Regular.Z++rep Q 229371++rep P 49149++Regular.Z++rep Q 835584++rep P 24574++rep Q 548864++afterITail

def kTail : List Bool := rep P 49149++Regular.Z++rep Q 835584++rep P 24574++rep Q 548864++afterITail

def kword (ks : List PC) (t M : Nat) : List Bool :=
  rep P (16*M-1)++rep Q (16*M-1)++pw false (ks++[⟨M-1,t+3*M⟩,⟨18*M,64*M-3⟩,⟨36*M,36*M-1⟩])++P++rep Q 229370++kTail

theorem hwordExpanded (hs : List PC) (t M : Nat) : hword hs t M=
    rep P (32*M-1)++rep Q (32*M-1)++pw false (hs++[⟨4*M-1,t+2*M⟩,⟨24*M,62*M-3⟩])++P++rep Q 229371++rep P 49150++rep Q 835584++rep P 24575++Regular.Z++rep Q 548863++afterITail := by
  unfold hword
  rw [afterFTailEq]
  simp only [List.append_assoc]

theorem iwordExpanded (is : List PC) (t M : Nat) : iword is t M=
    rep P (40*M-1)++rep Q (36*M-1)++pw false (is++[⟨2*M-1,t+3*M⟩,⟨20*M,64*M-3⟩])++Regular.Z++rep Q 229371++kTail := by
  unfold iword kTail
  simp only [List.append_assoc]

attribute [local irreducible] iword kword kTail afterITail

theorem blankPostSecondaryI (m : Machine) (hm : compatible table m) :
    ∃ is t n pos, is.length=8215 ∧ bulk 15 7 1 is ∧ 6*2^is.length-1≤t ∧
      fBound+24*2^is.length+4*2^is.length≤n ∧ run m n blank=some (embed ⟨3,pos,iword is t (2^is.length),[true]⟩) := by
  obtain ⟨hs,t,n,pos,hl,hbulk,ht,hn,hr⟩ := blankPostSecondaryH m hm
  let M := 2^hs.length
  have hM : 4≤M := Nat.pow_le_pow_right (n:=2) (by decide) (show 2≤hs.length by omega)
  obtain ⟨is,hil,his,hReach⟩ := bulkIReach hs t 229371 49150 835584 24575 548863 afterITail hM ht (by decide) (by decide) (by decide) (by decide) hbulk
  rw [hwordExpanded] at hr
  have hReach' : reaches (4*M) (rep P (32*M-1)++rep Q (32*M-1)++pw false (hs++[⟨4*M-1,t+2*M⟩,⟨24*M,62*M-3⟩])++P++rep Q 229371++rep P 49150++rep Q 835584++rep P 24575++Regular.Z++rep Q 548863++afterITail) (iword is t M) := by
    unfold iword
    simpa only [show 49150-1=49149 by decide,show 24575-1=24574 by decide,show 548863+1=548864 by decide] using hReach
  obtain ⟨k,p,hk,hk'⟩ := followFrontier m hm n (4*M) pos _ _ hr hReach'
  refine ⟨is,t,k,p,hil.trans hl,his,by rw [hil]; exact ht,?_,?_⟩
  · rw [hil]
    exact Nat.le_trans (Nat.add_le_add_right hn _) hk
  · rw [hil]; exact hk'

theorem blankPostSecondaryK (m : Machine) (hm : compatible table m) :
    ∃ ks t n pos, ks.length=8215 ∧ bulk 14 7 1 ks ∧ 6*2^ks.length-1≤t ∧
      fBound+24*2^ks.length+4*2^ks.length+12*2^ks.length≤n ∧ run m n blank=some (embed ⟨3,pos,kword ks t (2^ks.length),[true]⟩) := by
  obtain ⟨is,t,n,pos,hl,hbulk,ht,hn,hr⟩ := blankPostSecondaryI m hm
  let M := 2^is.length
  have hM : 4≤M := Nat.pow_le_pow_right (n:=2) (by decide) (show 2≤is.length by omega)
  obtain ⟨ks,hkl,hks,hReach⟩ := bulkKReach is t 229372 kTail hM ht (by decide) hbulk
  rw [iwordExpanded] at hr
  have hReach' : reaches (12*M) (rep P (40*M-1)++rep Q (36*M-1)++pw false (is++[⟨2*M-1,t+3*M⟩,⟨20*M,64*M-3⟩])++Regular.Z++rep Q 229371++kTail) (kword ks t M) := by
    unfold kword
    simpa only [show 229372-1=229371 by decide,show 229372-2=229370 by decide] using hReach
  obtain ⟨k,p,hk,hk'⟩ := followFrontier m hm n (12*M) pos _ _ hr hReach'
  refine ⟨ks,t,k,p,hkl.trans hl,hks,by rw [hkl]; exact ht,?_,?_⟩
  · rw [hkl]; exact Nat.le_trans (Nat.add_le_add_right hn _) hk
  · rw [hkl]; exact hk'

#print axioms blankPostSecondaryI
#print axioms blankPostSecondaryK
end BB6Coverage.Agent41F421.Compressed
