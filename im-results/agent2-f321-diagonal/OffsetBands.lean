import NearFarStrip

namespace BB6.Agent2NearFar
open BB6.Agent31F321Density
open BB6.Agent31F321ArbitraryFar
set_option maxHeartbeats 1000000

private theorem noEqual' {A D R C : Nat} (hf : CounterMove A D R C)
    (hR : R=4*A+6) (hc : C=1) : A≠D := by cases hf <;> omega

/-- Every nonempty interior Far history lies in one of two offset bands
    unless its count is exponentially large. In the leading-high m+1
    case the upper offset bound is absolute (independent of j). -/
theorem leading_band {k s r c h j a d A D : Nat}
    (hc : c=1∨c=2) (h0 : HighBlock h r c a d)
    (hs : Packets j a d A D) (hj : 0<j) (hf : CounterMove A D (4*A+6) 1)
    (hD : D+2*s=3*A+1)
    (hd : 7*(4*A+6)+168*k+190=2^(24*k+27)) :
    let m := 24*k+21
    let P := 2^m
    (h≤m ∧ 52*P≤21*((m+6)*j)+504*k+570+42*s) ∨
    (h=m+1 ∧ c=1 ∧ 14*s+168*k+204≤8*P) := by
  dsimp only
  let m := 24*k+21
  let P := 2^m
  change (h≤m ∧ 52*P≤21*((m+6)*j)+504*k+570+42*s) ∨
    (h=m+1 ∧ c=1 ∧ 14*s+168*k+204≤8*P)
  have hbound := (arbitrary_far_feeder hc hj h0 hs hf (noEqual' hf rfl rfl) hd).1
  have hpow : 2^(24*k+27)=64*P := by
    change 2^(m+6)=64*2^m
    rw [Nat.pow_add,show (2:Nat)^6=64 by decide,Nat.mul_comm]
  rw [hpow] at hd
  have ha : 7*A+42*k+58=16*P := by omega
  have hcap : 7*(A+D+5)<64*P := by omega
  have hfin : 7*(A+D+5)+168*k+190+14*s=64*P := by omega
  have hw := (highBalance h0).2
  have hmon := packet_rank hs
  have hupper := packet_upper (m:=m) hs hcap
  have hfar : 3*a+3≤d := (packets_first hs hj).1
  by_cases hh : h≤m
  · left
    refine ⟨hh,?_⟩
    have hp := Nat.pow_le_pow_right (by decide : 0<2) hh
    have hW : d+3≤5*P := by
      rcases hc with hc | hc <;> rw [hc] at hw <;> omega
    have hr0 : 3*(a+d+5)≤4*(d+3) := by omega
    omega
  · right
    have hh' : h=m+1 := by omega
    have hc' : c=1 := by rcases hc with hc | hc <;> have := hbound.2 <;> omega
    refine ⟨hh',hc',?_⟩
    rw [hh',hc',Nat.pow_succ] at hw
    have hW : d+3=8*P := by omega
    omega

private theorem pow_ge' (n : Nat) : n+1≤2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

private theorem scale_small' (k : Nat) : 64*(2520*k+2906)<2^(24*k+21) := by
  have hp := pow_ge' k
  have h := Nat.pow_le_pow_right (by decide : 0<2) (show k+21≤24*k+21 by omega)
  rw [Nat.pow_add,show (2:Nat)^21=2097152 by decide] at h
  omega

/-- A disjoint central MiddleOdd strip P≤s≤9P/8 also forces
    exponentially many interior Far letters, not just the near-Far strip.
    The j=0 case is excluded by the exact pure-High second counter. -/
theorem central_strip_many {k s r c h j a d A D : Nat}
    (hc : c=1∨c=2) (h0 : HighBlock h r c a d)
    (hs : Packets j a d A D) (hf : CounterMove A D (4*A+6) 1)
    (hD : D+2*s=3*A+1)
    (hd : 7*(4*A+6)+168*k+190=2^(24*k+27))
    (hlo : 2^(24*k+21)≤s) (hhi : 8*s≤9*2^(24*k+21)) :
    0<j ∧ 2^(24*k+21)<5*((24*k+27)*j) := by
  let m := 24*k+21
  let P := 2^m
  change P≤s at hlo
  change 8*s≤9*P at hhi
  have hpow : 2^(24*k+27)=64*P := by
    change 2^(m+6)=64*2^m
    rw [Nat.pow_add,show (2:Nat)^6=64 by decide,Nat.mul_comm]
  have hd' := hd
  rw [hpow] at hd'
  have ha : 7*A+42*k+58=16*P := by omega
  have hscale : 64*(2520*k+2906)<P := scale_small' k
  have hw := (highBalance h0).2
  have hj : 0<j := by
    by_cases he : j=0
    · subst j
      cases hs
      have hV : 7*(d+3)+126*k+146+14*s=48*P := by omega
      have hvlo : 4*P<d+3 := by omega
      have hvhi : d+3<5*P := by omega
      by_cases hh : h<m
      · have hp := Nat.pow_le_pow_right (by decide : 0<2) (show h+1≤m by omega)
        rw [Nat.pow_succ] at hp
        rcases hc with hc | hc <;> rw [hc] at hw <;> omega
      · by_cases hh' : h=m
        · rw [hh'] at hw
          rcases hc with hc | hc <;> rw [hc] at hw <;> omega
        · have hp := Nat.pow_le_pow_right (by decide : 0<2) (show m+1≤h by omega)
          rw [Nat.pow_succ] at hp
          rcases hc with hc | hc <;> rw [hc] at hw <;> omega
    · omega
  refine ⟨hj,?_⟩
  have hb := leading_band hc h0 hs hj hf hD hd
  dsimp only at hb
  rw [show 24*k+21+6=24*k+27 by omega] at hb
  change P<5*((24*k+27)*j)
  rcases hb with ⟨_,hcount⟩ | ⟨_,_,hoff⟩
  · change 52*P≤21*((24*k+27)*j)+504*k+570+42*s at hcount
    omega
  · change 14*s+168*k+204≤8*P at hoff
    omega

theorem source_central_strip_many {k s r c A D : Nat}
    (hc : c=1∨c=2) (hs : SourceInterior r c A D)
    (hf : CounterMove A D (4*A+6) 1) (hD : D+2*s=3*A+1)
    (hd : 7*(4*A+6)+168*k+190=2^(24*k+27))
    (hlo : 2^(24*k+21)≤s) (hhi : 8*s≤9*2^(24*k+21)) :
    ∃ j, InteriorRun j r c A D ∧ 0<j ∧
      2^(24*k+21)<5*((24*k+27)*j) := by
  obtain ⟨j,hi⟩ := source_interior_count hs
  obtain ⟨h,a,d,hh,hp⟩ := decompose hi
  exact ⟨j,hi,central_strip_many hc hh hp hf hD hd hlo hhi⟩

#print axioms leading_band
#print axioms central_strip_many
#print axioms source_central_strip_many
end BB6.Agent2NearFar
