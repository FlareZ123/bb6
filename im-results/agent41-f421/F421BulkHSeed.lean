import F421BulkH

namespace BB6Coverage.Agent41F421.Compressed
open BB6Coverage Agent31Pump Agent50Zipper EpochWords F421PostSecondarySeed
open F421TertiaryGuard F421PendingData F421BulkProfile
open Regular (P Q Z E)
set_option maxRecDepth 10000
set_option maxHeartbeats 0

attribute [local irreducible] postFParams postFCount postCCount postDCount postECount crossPGap crossQGap wideQ

theorem authenticBulkF : ∃ fs t, fs.length=8215 ∧ bulk 18 6 1 fs ∧ 6*2^fs.length-1≤t ∧
    let M := 2^fs.length
    postFParams a b 1671166 cells=(32*M-1,24*M-1,fs++[⟨5*M-1,t+2*M⟩,⟨2*M,10*M-1⟩,⟨4*M,28*M-1⟩]) := by
  obtain ⟨xs,hl,hg,hc⟩ := sourceBulkSplit
  have hm : 4≤2^xs.length := Nat.pow_le_pow_right (n:=2) (by decide) (show 2≤xs.length by omega)
  obtain ⟨fs,t,hfl,hf,ht,hF⟩ := bulkF xs 1671166 (by decide) hm hg
  refine ⟨fs,t,hfl.trans hl,hf,by rw [hfl]; exact ht,?_⟩
  rw [hfl]
  have ha : a=8*2^xs.length-1 := by rw [hl]; change 2*2^8217-1=8*2^8215-1; rw [show 8217=8215+2 by decide,Nat.pow_add]; omega
  have hb : b=12*2^xs.length-1 := by rw [hl]; change 3*2^8217-1=12*2^8215-1; rw [show 8217=8215+2 by decide,Nat.pow_add]; omega
  rw [ha,hb,hc]
  exact hF

def afterFTail : List Bool := rep P 49150++rep Q 835584++Regular.oddOutputs (sSegs remainingTail)++P++postSuffix

def hword (hs : List PC) (t M : Nat) : List Bool :=
  rep P (32*M-1)++rep Q (32*M-1)++pw false (hs++[⟨4*M-1,t+2*M⟩,⟨24*M,62*M-3⟩])++P++rep Q 229371++afterFTail

def fBound : Nat := 24+seedBound+32750+2^8217+2+postCCount a b 1671166 cells+postDCount a b 1671166 cells+postECount a b 1671166 cells+postFCount a b 1671166 cells

theorem postFWord (a b x : Nat) (cs : List PC) (fs : List PC) (t M : Nat)
    (he : postFParams a b x cs=(32*M-1,24*M-1,fs++[⟨5*M-1,t+2*M⟩,⟨2*M,10*M-1⟩,⟨4*M,28*M-1⟩])) :
    postSecondaryF a b x 229374 49151 835584 cs (sSegs remainingTail) postSuffix=
    rep P (32*M-1)++rep Q (24*M-1)++pw false (fs++[⟨5*M-1,t+2*M⟩,⟨2*M,10*M-1⟩,⟨4*M,28*M-1⟩])++Regular.Z++rep Q 229372++afterFTail := by
  unfold postSecondaryF
  rw [he]
  simp only [afterFTail,List.append_assoc]

attribute [local irreducible] hword afterFTail

theorem blankPostSecondaryH (m : Machine) (hm : compatible table m) :
    ∃ hs t n pos, hs.length=8215 ∧ bulk 17 6 1 hs ∧ 6*2^hs.length-1≤t ∧
      fBound+24*2^hs.length≤n ∧ run m n blank=some (embed ⟨3,pos,hword hs t (2^hs.length),[true]⟩) := by
  obtain ⟨fs,t,hl,hbulk,ht,hF⟩ := authenticBulkF
  let M := 2^fs.length
  have hM : 4≤M := Nat.pow_le_pow_right (n:=2) (by decide) (show 2≤fs.length by omega)
  obtain ⟨hs,hsl,hhs,hReach⟩ := bulkHReach fs t 229373 afterFTail hM ht (by decide) hbulk
  obtain ⟨n,pos,hn,hr⟩ := blankPostSecondaryF m hm
  rw [postFWord a b 1671166 cells fs t M hF] at hr
  have hReach' : reaches (24*M)
    (rep P (32*M-1)++rep Q (24*M-1)++pw false (fs++[⟨5*M-1,t+2*M⟩,⟨2*M,10*M-1⟩,⟨4*M,28*M-1⟩])++Regular.Z++rep Q 229372++afterFTail)
    (hword hs t M) := by
      unfold hword
      simpa only [show 229373-1=229372 by decide,show 229373-2=229371 by decide] using hReach
  obtain ⟨k,p,hk,hk'⟩ := followFrontier m hm n (24*M) pos _ _ hr hReach'
  refine ⟨hs,t,k,p,hsl.trans hl,hhs,by rw [hsl]; exact ht,?_,?_⟩
  · rw [hsl]
    exact Nat.le_trans (Nat.add_le_add_right (show fBound≤n from hn) _) hk
  · rw [hsl]
    exact hk'

#print axioms blankPostSecondaryH
end BB6Coverage.Agent41F421.Compressed
