import ArbitraryFar
import Lean.Elab.Tactic.Omega

namespace BB6.Agent2NearFar
open BB6.Agent31F321Density
open BB6.Agent31F321ArbitraryFar
set_option maxHeartbeats 1000000

private theorem noEqual {A D R C : Nat} (hf : CounterMove A D R C)
    (hR : R=4*A+6) (hc : C=1) : A≠D := by cases hf <;> omega

/-- Uniform quantitative obstruction for every non-Equal dangerous-anchor
    producer, including MiddleOdd offsets s>0. No root assumption, no
    bound on the number of interior Far packets. -/
theorem nearFar_packet_bound {k s r c h j a d A D : Nat}
    (hc : c=1∨c=2) (h0 : HighBlock h r c a d)
    (hs : Packets j a d A D) (hf : CounterMove A D (4*A+6) 1)
    (hD : D+2*s=3*A+1)
    (hd : 7*(4*A+6)+168*k+190=2^(24*k+27)) :
    let m := 24*k+21
    let P := 2^m
    64*P ≤ 105*((m+6)*j)+2520*k+2906+224*s := by
  dsimp only
  let m := 24*k+21
  let P := 2^m
  change 64*P ≤ 105*((m+6)*j)+2520*k+2906+224*s
  have hpow : 2^(24*k+27)=64*P := by
    change 2^(m+6)=64*2^m
    rw [Nat.pow_add,show (2:Nat)^6=64 by decide,Nat.mul_comm]
  rw [hpow] at hd
  have ha : 7*A+42*k+58=16*P := by omega
  have hcap : 7*(A+D+5)<64*P := by omega
  have hw := (highBalance h0).2
  have hmon := packet_rank hs
  have hupper := packet_upper (m:=m) hs hcap
  by_cases hj : j=0
  · subst j
    cases hs
    by_cases hh : h≤m
    · have hp := Nat.pow_le_pow_right (by decide : 0<2) hh
      have hW : d+3≤5*P := by
        rcases hc with hc | hc <;> rw [hc] at hw <;> omega
      omega
    · have hp := Nat.pow_le_pow_right (by decide : 0<2) (show m+1≤h by omega)
      rw [Nat.pow_succ] at hp
      rcases hc with hc | hc <;> rw [hc] at hw <;> omega
  · have hj' : 0<j := by omega
    have hne : A≠D := noEqual hf rfl rfl
    have hbound := (arbitrary_far_feeder hc hj' h0 hs hf hne
      (by rw [hpow]; exact hd)).1
    have ⟨hf0,hfirst⟩ := packets_first hs hj'
    by_cases hh : h≤m
    · have hp := Nat.pow_le_pow_right (by decide : 0<2) hh
      have hW : d+3≤5*P := by
        rcases hc with hc | hc <;> rw [hc] at hw <;> omega
      have hr0 : 3*(a+d+5)≤4*(d+3) := by omega
      have hfin : 7*(A+D+5)+168*k+190+14*s=64*P := by omega
      omega
    · have hh' : h=m+1 := by omega
      have hc' : c=1 := by rcases hc with hc | hc <;> have := hbound.2 <;> omega
      rw [hh',hc',Nat.pow_succ] at hw
      have hW : d+3=8*P := by omega
      have hsmallU : 15*(a+2)≤d+11+2*s := by
        rcases hfirst with hH | hF | he
        · exfalso
          have hcontra : 7*(a+d+5)≥64*P+7 := by omega
          omega
        · omega
        · omega
      have hr0 : 15*(a+d+5)≤128*P+8+2*s := by omega
      have hfin : 7*(A+D+5)+168*k+190+14*s=64*P := by omega
      omega

private theorem pow_ge (n : Nat) : n+1≤2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

private theorem scale_small (k : Nat) : 64*(2520*k+2906)<2^(24*k+21) := by
  have hp := pow_ge k
  have h := Nat.pow_le_pow_right (by decide : 0<2) (show k+21≤24*k+21 by omega)
  rw [Nat.pow_add,show (2:Nat)^21=2097152 by decide] at h
  omega

/-- A strip of offsets linear in the exponentially large target scale,
    not merely fixed offsets: 20*s≤P retains the original FarOne lower
    bound P<2(m+6)j. -/
theorem nearFar_twice {k s r c h j a d A D : Nat}
    (hc : c=1∨c=2) (h0 : HighBlock h r c a d)
    (hs : Packets j a d A D) (hf : CounterMove A D (4*A+6) 1)
    (hD : D+2*s=3*A+1)
    (hd : 7*(4*A+6)+168*k+190=2^(24*k+27))
    (hoff : 20*s≤2^(24*k+21)) :
    0<j ∧ 2^(24*k+21)<2*((24*k+27)*j) := by
  have hb := nearFar_packet_bound hc h0 hs hf hD hd
  dsimp only at hb
  rw [show 24*k+21+6=24*k+27 by omega] at hb
  have hscale := scale_small k
  constructor
  · by_cases hj : j=0
    · subst j; simp at hb; omega
    · omega
  · omega

/-- A wider near-Far strip, 4*s≤P, still forces an exponential
    interior Far count at every leading High length. -/
theorem nearFar_sixteen {k s r c h j a d A D : Nat}
    (hc : c=1∨c=2) (h0 : HighBlock h r c a d)
    (hs : Packets j a d A D) (hf : CounterMove A D (4*A+6) 1)
    (hD : D+2*s=3*A+1)
    (hd : 7*(4*A+6)+168*k+190=2^(24*k+27))
    (hoff : 4*s≤2^(24*k+21)) :
    0<j ∧ 2^(24*k+21)<16*((24*k+27)*j) := by
  have hb := nearFar_packet_bound hc h0 hs hf hD hd
  dsimp only at hb
  rw [show 24*k+21+6=24*k+27 by omega] at hb
  have hscale := scale_small k
  constructor
  · by_cases hj : j=0
    · subst j; simp at hb; omega
    · omega
  · omega

/-- Direct literal source-interior form of the offset/Far-count tradeoff. -/
theorem source_nearFar_bound {k s r c A D : Nat}
    (hc : c=1∨c=2) (hs : SourceInterior r c A D)
    (hf : CounterMove A D (4*A+6) 1) (hD : D+2*s=3*A+1)
    (hd : 7*(4*A+6)+168*k+190=2^(24*k+27)) :
    ∃ j, InteriorRun j r c A D ∧
      64*2^(24*k+21) ≤ 105*((24*k+27)*j)+2520*k+2906+224*s := by
  obtain ⟨j,hi⟩ := source_interior_count hs
  obtain ⟨h,a,d,hh,hp⟩ := decompose hi
  exact ⟨j,hi,nearFar_packet_bound hc hh hp hf hD hd⟩

theorem source_nearFar_sixteen {k s r c A D : Nat}
    (hc : c=1∨c=2) (hs : SourceInterior r c A D)
    (hf : CounterMove A D (4*A+6) 1) (hD : D+2*s=3*A+1)
    (hd : 7*(4*A+6)+168*k+190=2^(24*k+27))
    (hoff : 4*s≤2^(24*k+21)) :
    ∃ j, InteriorRun j r c A D ∧ 0<j ∧
      2^(24*k+21)<16*((24*k+27)*j) := by
  obtain ⟨j,hi⟩ := source_interior_count hs
  obtain ⟨h,a,d,hh,hp⟩ := decompose hi
  exact ⟨j,hi,nearFar_sixteen hc hh hp hf hD hd hoff⟩

#print axioms nearFar_packet_bound
#print axioms nearFar_twice
#print axioms nearFar_sixteen
#print axioms source_nearFar_bound
#print axioms source_nearFar_sixteen
end BB6.Agent2NearFar
