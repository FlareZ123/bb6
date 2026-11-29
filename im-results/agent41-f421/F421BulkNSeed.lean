import F421BulkMSeed
import F421ThreeBarrier

namespace BB6Coverage.Agent41F421.EpochWords
open Agent31Pump
open Regular (P Q Z E)
open F421DrainPlan (Row)

def collapse51Word (c : Row) (cs : List Row) (t M : Nat) (U : List Bool) : List Bool :=
  rep P 15++rep Q 15++rep P (24*M-12)++rep Q (20*M-5)++
  rep P (32*M+2)++rep Q (38*M-3)++rep P (16*M+1)++rep Q (65*M-4)++
  P++rep Q (t+3*M+M/2-2)++rep P (c.p-(M/2-2)-1)++rep Q (c.q+(M/2-2)/2+1)++
  GeneralDrain.nearWord (F421StrictCarryPlan.finish ((M/2-2)/2) cs)++U

theorem collapse51Reach (c : Row) (cs : List Row) (t M : Nat) (U : List Bool) (hM : 4≤M) :
    reaches 14 (collapse45Word c cs t M U) (collapse51Word c cs t M U) := by
  let V := rep P (c.p-(M/2-2)-1)++rep Q (c.q+(M/2-2)/2+1)++
    GeneralDrain.nearWord (F421StrictCarryPlan.finish ((M/2-2)/2) cs)++U
  let r := t+3*M+M/2-1
  have hr : 1≤r := by dsimp [r]; omega
  have h₁ := zeroBarrierReturnDrain (24*M-9) (20*M-5) (32*M+4) (38*M-3) (16*M+2) (65*M-4) r V
    (by omega) (by omega) (by omega) (by omega) (by omega) hr (by omega)
  have h₂ := oddEThreeDrain 7 (24*M-5) (20*M-8) (32*M+5) (38*M-4) (16*M+2) (65*M-4)
    (rep Q (r-1)++V) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  simp only [show 24*M-9+4=24*M-5 by omega,show 20*M-5-3=20*M-8 by omega,
    show 32*M+4+1=32*M+5 by omega,show 38*M-3-1=38*M-4 by omega,List.append_assoc] at h₁
  simp only [show 7+8=15 by decide,show 24*M-5-7=24*M-12 by omega,
    show 20*M-8+3=20*M-5 by omega,show 32*M+5-3=32*M+2 by omega,
    show 38*M-4+1=38*M-3 by omega,show 16*M+2-1=16*M+1 by omega,List.append_assoc] at h₂
  have h := reachesTrans h₁ h₂
  simpa only [collapse45Word,collapse51Word,V,r,show t+3*M+M/2-1-1=t+3*M+M/2-2 by omega,List.append_assoc] using h

#print axioms collapse51Reach
end BB6Coverage.Agent41F421.EpochWords

namespace BB6Coverage.Agent41F421.Compressed
open BB6Coverage Agent31Pump Agent50Zipper EpochWords F421PostSecondarySeed
open F421TertiaryGuard F421BulkProfile
open Regular (P Q)
set_option maxRecDepth 10000
set_option maxHeartbeats 0

def nword (c : PC) (cs : List PC) (t M : Nat) : List Bool :=
  collapse51Word (MergedDrain.toRow true c) (MergedDrain.rows true cs) t M mTail

attribute [local irreducible] fBound

theorem blankPostSecondaryN (m : Machine) (hm : compatible table m) :
    ∃ ks c cs t n pos, ks.length=8215 ∧ bulk 14 7 1 ks ∧ (dec ks).reverse=c::cs ∧
      6*2^ks.length-1≤t ∧
      fBound+24*2^ks.length+4*2^ks.length+12*2^ks.length+(1+(4*2^ks.length-9))+5+14≤n ∧
      run m n blank=some (embed ⟨3,pos,nword c cs t (2^ks.length),[true]⟩) := by
  obtain ⟨ks,c,cs,t,n,pos,hl,hbulk,hrev,ht,hn,hr⟩ := blankPostSecondaryM m hm
  let M := 2^ks.length
  have hM : 4≤M := Nat.pow_le_pow_right (n:=2) (by decide) (show 2≤ks.length by omega)
  have h : reaches 14 (mword c cs t M) (nword c cs t M) := collapse51Reach _ _ _ _ _ hM
  obtain ⟨k,p,hk,hk'⟩ := followFrontier m hm n 14 pos _ _ hr h
  exact ⟨ks,c,cs,t,k,p,hl,hbulk,hrev,ht,Nat.le_trans (Nat.add_le_add_right hn _) hk,hk'⟩

#print axioms blankPostSecondaryN
end BB6Coverage.Agent41F421.Compressed
