import F421BulkLShape
import F421UnitCollapsePlan

namespace BB6Coverage.Agent41F421.Compressed
open BB6Coverage Agent31Pump Agent50Zipper EpochWords F421PostSecondarySeed
open F421TertiaryGuard F421BulkProfile
open Regular (P Q Z)
set_option maxRecDepth 10000
set_option maxHeartbeats 0

def mTail : List Bool :=
  Regular.Z++rep Q 229370++rep P 49148++rep Q 835585++collapseTail

def mword (c : PC) (cs : List PC) (t M : Nat) : List Bool :=
  collapse45Word (MergedDrain.toRow true c) (MergedDrain.rows true cs) t M mTail

attribute [local irreducible] fBound collapseTail F421StrictCarryPlan.finish

theorem blankPostSecondaryM (m : Machine) (hm : compatible table m) :
    ∃ ks c cs t n pos, ks.length=8215 ∧ bulk 14 7 1 ks ∧ (dec ks).reverse=c::cs ∧
      6*2^ks.length-1≤t ∧
      fBound+24*2^ks.length+4*2^ks.length+12*2^ks.length+(1+(4*2^ks.length-9))+5≤n ∧
      run m n blank=some (embed ⟨3,pos,mword c cs t (2^ks.length),[true]⟩) := by
  obtain ⟨ks,t,n,pos,hl,hbulk,ht,hn,hr⟩ := blankPostSecondaryL m hm
  let M := 2^ks.length
  have hM : 4≤M := Nat.pow_le_pow_right (n:=2) (by decide) (show 2≤ks.length by omega)
  have hm4 : M%4=0 := by
    change 2^ks.length%4=0
    have h : 2^ks.length=2^(ks.length-2)*4 := by
      change 2^ks.length=2^(ks.length-2)*2^2
      rw [←Nat.pow_add]
      congr 1
      omega
    rw [h]
    exact Nat.mul_mod_left _ _
  have he : M%2=0 := by omega
  have hg := collapseTailGood M t (MergedDrain.rows true (dec ks).reverse) hM he
    (collapseGood ks t hM ht hbulk)
  cases hrev : (dec ks).reverse with
  | nil =>
    have h := congrArg List.length hrev
    simp [dec,hl] at h
  | cons c cs =>
    rw [hrev] at hg
    have hc : M/2-2<c.p := hg.1
    have h := collapse45Reach (MergedDrain.toRow true c) (MergedDrain.rows true cs) t M mTail hM hm4 hc rfl
    have hReach : reaches 5 (lword ks t M) (mword c cs t M) := by
      unfold lword mword mTail at *
      rw [collapseFinishShape ks t M hM he,hrev]
      simpa only [MergedDrain.rows,List.map_cons,List.append_assoc] using h
    obtain ⟨k,p,hk,hk'⟩ := followFrontier m hm n 5 pos _ _ hr hReach
    exact ⟨ks,c,cs,t,k,p,hl,hbulk,hrev,ht,Nat.le_trans (Nat.add_le_add_right hn _) hk,hk'⟩

#print axioms blankPostSecondaryM
end BB6Coverage.Agent41F421.Compressed
