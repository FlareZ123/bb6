import F421UnitCollapse
import F421StrictCarryPlan

namespace BB6Coverage.Agent41F421.EpochWords
open Agent31Pump
open Regular (P Q Z)
open F421DrainPlan (Row)

theorem finishEvenMarkedHead (k : Nat) (c : Row) (cs : List Row)
    (hk : k%2=0) (hm : c.mark=true) :
    F421StrictCarryPlan.finish k (c::cs)=⟨c.p-k,c.q+k/2,true⟩::F421StrictCarryPlan.finish (k/2) cs := by
  have h1 : (k+1)/2=k/2 := by omega
  have h2 : k-k/2=k/2 := by omega
  have h3 : (k+1)%2=1 := by omega
  simp [F421StrictCarryPlan.finish,F421StrictCarryPlan.update,F421StrictCarryPlan.borrows,
    F421StrictCarryPlan.hits,F421DrainPlan.bit,hm,h1,h2,h3]

/-- The first residual bulk row stays marked after the even truncated carry.
    Its P run loses one further unit in the return; its Q run gains one.
    The entire residual suffix stays symbolic. -/
theorem unitCollapseStrict (a b p₁ q₁ p₂ q₂ r k : Nat) (c : Row) (cs : List Row) (U : List Bool)
    (hb : 2≤b) (hp₁ : 5≤p₁) (hq₁ : 2≤q₁) (hp₂ : 3≤p₂) (hq₂ : 2≤q₂)
    (hr : 2≤r) (hk : k%2=0) (hc : k<c.p) (hm : c.mark=true) :
    reaches 5
      (rep P a++rep Q b++GeneralDrain.nearWord ([⟨p₁,q₁,false⟩,⟨p₂,q₂,false⟩,⟨1,r,false⟩]++F421StrictCarryPlan.finish k (c::cs))++U)
      (rep P (a+8)++rep Q (b+4)++rep P (p₁-4)++rep Q (q₁+2)++rep P (p₂-2)++rep Q (q₂+1)++Z++rep Q r++rep P (c.p-k-1)++rep Q (c.q+k/2+1)++GeneralDrain.nearWord (F421StrictCarryPlan.finish (k/2) cs)++U) := by
  rw [finishEvenMarkedHead k c cs hk hm]
  have h := unitCollapseReturnDrain a b p₁ q₁ p₂ q₂ r (c.p-k)
    (rep Q (c.q+k/2)++GeneralDrain.nearWord (F421StrictCarryPlan.finish (k/2) cs)++U)
    hb hp₁ hq₁ hp₂ hq₂ hr (by omega)
  have hq : Q++rep Q (c.q+k/2)=rep Q (c.q+k/2+1) := by
    change rep Q 1++rep Q (c.q+k/2)=_
    rw [←Regular.repAdd,Nat.add_comm]
  simp only [List.cons_append,List.nil_append,GeneralDrain.nearWord,List.flatMap_cons,GeneralDrain.rowWord,
    Bool.false_eq_true,ite_false,ite_true,List.append_nil,List.nil_append,show rep P 1=P by simp [rep],List.append_assoc]
  simp only [←List.append_assoc Q (rep Q (c.q+k/2)),hq,List.append_assoc] at h
  exact h

/-- Three exposed rows leave exactly this residual carry. -/
theorem collapseTailGood (M t : Nat) (xs : List Row) (hM : 4≤M) (he : M%2=0)
    (h : F421StrictCarryPlan.good (4*M-9)
      ([⟨36*M-1,36*M-1,true⟩,⟨18*M-1,64*M-3,true⟩,⟨M-2,t+3*M,true⟩]++xs)) :
    F421StrictCarryPlan.good (M/2-2) xs := by
  have h1 : 4*M-9-(4*M-9+1)/2=2*M-5 := by omega
  have h2 : 2*M-5-(2*M-5+1)/2=M-3 := by omega
  have h3 : M-3-(M-3+1)/2=M/2-2 := by omega
  simp only [List.cons_append,List.nil_append,F421StrictCarryPlan.good,F421StrictCarryPlan.borrows,
    F421StrictCarryPlan.hits,F421DrainPlan.bit,ite_true,h1,h2,h3] at h
  exact h.2.2.2.2.2.2

def collapse45Word (c : Row) (cs : List Row) (t M : Nat) (U : List Bool) : List Bool :=
  rep P (24*M-9)++rep Q (20*M-5)++rep P (32*M+4)++rep Q (38*M-3)++
  rep P (16*M+2)++rep Q (65*M-4)++Z++rep Q (t+3*M+M/2-1)++
  rep P (c.p-(M/2-2)-1)++rep Q (c.q+(M/2-2)/2+1)++
  GeneralDrain.nearWord (F421StrictCarryPlan.finish ((M/2-2)/2) cs)++U

/-- Exact edge-45 source word after the L collapse, in the natural M scale. -/
theorem collapse45Reach (c : Row) (cs : List Row) (t M : Nat) (U : List Bool)
    (hM : 4≤M) (hm4 : M%4=0) (hc : M/2-2<c.p) (hm : c.mark=true) :
    reaches 5 (rep P (16*M-1+2+2*(4*M-9))++rep Q (16*M-1+1+(4*M-9))++
      GeneralDrain.nearWord ([⟨32*M+8,38*M-5,false⟩,⟨16*M+4,65*M-5,false⟩,⟨1,t+3*M+M/2-1,false⟩]++
      F421StrictCarryPlan.finish (M/2-2) (c::cs))++U)
      (collapse45Word c cs t M U) := by
  have h := unitCollapseStrict (16*M-1+2+2*(4*M-9)) (16*M-1+1+(4*M-9))
    (32*M+8) (38*M-5) (16*M+4) (65*M-5) (t+3*M+M/2-1) (M/2-2) c cs U
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hc hm
  unfold collapse45Word
  simpa only [show 16*M-1+2+2*(4*M-9)+8=24*M-9 by omega,
    show 16*M-1+1+(4*M-9)+4=20*M-5 by omega,show 32*M+8-4=32*M+4 by omega,
    show 38*M-5+2=38*M-3 by omega,show 16*M+4-2=16*M+2 by omega,show 65*M-5+1=65*M-4 by omega] using h

#print axioms collapse45Reach
#print axioms finishEvenMarkedHead
#print axioms unitCollapseStrict
end BB6Coverage.Agent41F421.EpochWords
