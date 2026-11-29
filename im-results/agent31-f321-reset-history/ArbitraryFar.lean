import SourceCounter
import Lean.Elab.Tactic.Omega

namespace BB6.Agent31F321ArbitraryFar
open BB6.Agent31F321Density
set_option maxHeartbeats 500000

/-- High block with every source guard retained. -/
inductive HighBlock : Nat → Nat → Nat → Nat → Nat → Prop where
 | nil (a d : Nat) : HighBlock 0 a d a d
 | cons {b a d A D : Nat} (hg : d+2≤a)
     (tail : HighBlock b (a-d-2) (2*d+3) A D) : HighBlock (b+1) a d A D

theorem highBalance {b a d A D : Nat} (h : HighBlock b a d A D) :
    A+D=a+d+b ∧ D+3=2^b*(d+3) := by
  induction h with
  | nil => simp
  | @cons b a d A D hg tail ih =>
    rcases ih with ⟨hx,hv⟩
    constructor
    · omega
    · rw [Nat.pow_succ,Nat.mul_assoc,←show 2*d+3+3=2*(d+3) by omega]
      exact hv

/-- A suffix starting with Far, split into j packets F H^b.
    Every Far output is interior: its second coordinate is at least 3. -/
inductive Packets : Nat → Nat → Nat → Nat → Nat → Prop where
 | nil (a d : Nat) : Packets 0 a d a d
 | cons {j b a d p q A D : Nat} (hf : 3*a+3≤d)
     (hh : HighBlock b (4*a+6) (d-3*a) p q)
     (tail : Packets j p q A D) : Packets (j+1) a d A D

theorem packet_rank {j a d A D : Nat} (h : Packets j a d A D) :
    a+d+6*j≤A+D := by
  induction h with
  | nil => omega
  | cons hf hh tail ih => have hb := (highBalance hh).1; omega

/-- All post-Far High blocks are at most m, at any interior-Far count. -/
theorem packet_upper {m j a d A D : Nat} (h : Packets j a d A D)
    (hcap : 7*(A+D+5)<64*2^m) : A+D≤a+d+(m+6)*j := by
  induction h with
  | nil => simp
  | @cons j b a d p q A D hf hh tail ih =>
    have ⟨hs,hv⟩ := highBalance hh
    have hr := packet_rank tail
    have hmin : 6≤d-3*a+3 := by omega
    have hb : b≤m := by
      by_cases hn : b≤m
      · exact hn
      exfalso
      have hp := Nat.pow_le_pow_right (by decide : 0<2) (show m+1≤b by omega)
      rw [Nat.pow_succ] at hp
      have hm := Nat.mul_le_mul hp hmin
      rw [←hv] at hm
      have he : 2^m*2*6=12*2^m := by
        rw [Nat.mul_assoc,show (2:Nat)*6=12 by decide,Nat.mul_comm]
      rw [he] at hm
      omega
    have ht := ih hcap
    rw [Nat.mul_succ]
    omega

private theorem pow_ge (n : Nat) : n+1≤2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

private theorem scale_large (k : Nat) : 504*k+444 < 2^(24*k+21) := by
  have hp := pow_ge k
  have h := Nat.pow_le_pow_right (by decide : 0<2) (show k+21≤24*k+21 by omega)
  rw [Nat.pow_add,show (2:Nat)^21=2097152 by decide] at h
  omega

private theorem boundary {A D R C : Nat} (h : CounterMove A D R C) (hc : C=1) (hne : A≠D) :
    R=4*A+6 ∧ A+1≤D ∧ D≤3*A+1 := by
  cases h <;> omega

/-- Arbitrary number j>0 of interior Far transitions. The initial High
    length either has one of the three known short-feeder forms, or j is
    exponential in k up to the linear divisor m+6. No root assumption. -/
theorem arbitrary_far_feeder {k r c h j a d A D R : Nat}
    (hc : c=1∨c=2) (hj : 0<j) (h0 : HighBlock h r c a d)
    (hs : Packets j a d A D) (hf : CounterMove A D R 1) (hne : A≠D)
    (hd : 7*R+168*k+190=2^(24*k+27)) :
    let m := 24*k+21
    let P := 2^m
    (h≤m+1 ∧ (c=2 → h≤m)) ∧
    7*(A+D+5)<64*P ∧
    A+D≤a+d+(m+6)*j ∧
    (h<m → P<(m+6)*j) ∧
    (96*P ≤ 28*(2^h*(c+3))+21*(m+6)*j+252*k+222) ∧
    ((c=1 ∧ (h=m∨h=m+1)) ∨ (c=2 ∧ h=m) ∨ P<(m+6)*j) := by
  dsimp only
  let m := 24*k+21
  let P := 2^m
  have hpow : 2^(24*k+27)=64*P := by
    change 2^(m+6)=64*2^m
    rw [Nat.pow_add,show (2:Nat)^6=64 by decide,Nat.mul_comm]
  rw [hpow] at hd
  have ⟨hr,hlo,hhi⟩ := boundary hf rfl hne
  have ha : 7*A+42*k+58=16*P := by omega
  have hcap : 7*(A+D+5)<64*P := by omega
  have hupper := packet_upper hs hcap
  have hmon := packet_rank hs
  have hfar : 3*a+3≤d := by cases hs <;> omega
  have hw := (highBalance h0).2
  have hWcap : 7*(d+3)<64*P := by omega
  have hbound : h≤m+1 ∧ (c=2 → h≤m) := by
    constructor
    · by_cases hn : h≤m+1
      · exact hn
      exfalso
      have hp := Nat.pow_le_pow_right (by decide : 0<2) (show m+2≤h by omega)
      rw [Nat.pow_add,show (2:Nat)^2=4 by decide] at hp
      rcases hc with hc | hc <;> rw [hc] at hw <;> omega
    · intro hc2
      by_cases hn : h≤m
      · exact hn
      exfalso
      have hp := Nat.pow_le_pow_right (by decide : 0<2) (show m+1≤h by omega)
      rw [Nat.pow_succ] at hp
      rw [hc2] at hw
      omega
  have hsmall : 504*k+444<P := scale_large k
  have hquant : 96*P ≤ 28*(2^h*(c+3))+21*(m+6)*j+252*k+222 := by
    have h1 : 3*(a+d+5)≤4*(d+3) := by omega
    have h2 : 3*(A+D+5)≤3*(a+d+5)+3*((m+6)*j) := by omega
    have h3 : 96*P≤21*(A+D+5)+252*k+222 := by omega
    rw [←hw]
    have he : 21*(m+6)*j=21*((m+6)*j) := by ac_rfl
    rw [he]
    omega
  have hlong : h<m → P<(m+6)*j := by
    intro hh
    have hp := Nat.pow_le_pow_right (by decide : 0<2) (show h+1≤m by omega)
    rw [Nat.pow_succ] at hp
    have hW : 2*(d+3)≤5*P := by
      rcases hc with hc | hc <;> rw [hc] at hw <;> omega
    have he : 21*(m+6)*j=21*((m+6)*j) := by ac_rfl
    rw [←hw,he] at hquant
    omega
  refine ⟨hbound,hcap,hupper,hlong,hquant,?_⟩
  by_cases hlt : h<m
  · exact Or.inr (Or.inr (hlong hlt))
  · rcases hc with hc | hc
    · exact Or.inl ⟨hc,by omega⟩
    · exact Or.inr (Or.inl ⟨hc,by have := hbound.2 hc; omega⟩)

/-- Literal interior High/Far trace, counting Far letters, with no bound
    on the number of packets. Far-to-small is excluded by its exact guard. -/
inductive InteriorRun : Nat → Nat → Nat → Nat → Nat → Prop where
 | nil (a d : Nat) : InteriorRun 0 a d a d
 | high {j a d A D : Nat} (hg : d+2≤a)
     (tail : InteriorRun j (a-d-2) (2*d+3) A D) : InteriorRun j a d A D
 | far {j a d A D : Nat} (hg : 3*a+3≤d)
     (tail : InteriorRun j (4*a+6) (d-3*a) A D) : InteriorRun (j+1) a d A D

theorem decompose {j r c A D : Nat} (h : InteriorRun j r c A D) :
    ∃ h a d, HighBlock h r c a d ∧ Packets j a d A D := by
  induction h with
  | nil a d => exact ⟨0,a,d,HighBlock.nil a d,Packets.nil a d⟩
  | high hg tail ih =>
    obtain ⟨h,a,d,hh,hp⟩ := ih
    exact ⟨h+1,a,d,HighBlock.cons hg hh,hp⟩
  | @far j a d A D hg tail ih =>
    obtain ⟨h,p,q,hh,hp⟩ := ih
    exact ⟨0,a,d,HighBlock.nil a d,Packets.cons hg hh hp⟩

/-- Source paths for which each output second coordinate is at least three:
    these are precisely the interior part of a complete small-anchor epoch. -/
inductive SourceInterior : Nat → Nat → Nat → Nat → Prop where
 | nil (a d : Nat) : SourceInterior a d a d
 | cons {a d p q A D : Nat} (hm : CounterMove a d p q) (hq : 3≤q)
     (ht : SourceInterior p q A D) : SourceInterior a d A D

theorem source_interior_count {a d A D : Nat} (h : SourceInterior a d A D) :
    ∃ j, InteriorRun j a d A D := by
  induction h with
  | nil a d => exact ⟨0,InteriorRun.nil a d⟩
  | cons hm hq ht ih =>
    obtain ⟨j,hj⟩ := ih
    cases hm with
    | high hg => exact ⟨j,InteriorRun.high (by omega) hj⟩
    | far h1 h2 => exact ⟨j+1,InteriorRun.far (by omega) hj⟩
    | equal => omega
    | middleEven => omega
    | middleOdd => omega

/-- Source-interior form of the dichotomy: every literal feeder either
    contains no Far, has one of three leading blocks, or has exponentially
    many Far letters. The existential packet form retains every guard. -/
theorem source_feeder_dichotomy {k r c A D R : Nat}
    (hc : c=1∨c=2) (hs : SourceInterior r c A D)
    (hf : CounterMove A D R 1) (hne : A≠D)
    (hd : 7*R+168*k+190=2^(24*k+27)) :
    let m := 24*k+21
    ∃ j h a d, InteriorRun j r c A D ∧ HighBlock h r c a d ∧
      Packets j a d A D ∧
      (j=0 ∨ (c=1 ∧ (h=m∨h=m+1)) ∨ (c=2 ∧ h=m) ∨ 2^m<(m+6)*j) := by
  obtain ⟨j,hi⟩ := source_interior_count hs
  obtain ⟨h,a,d,hh,hp⟩ := decompose hi
  refine ⟨j,h,a,d,hi,hh,hp,?_⟩
  by_cases hj : j=0
  · exact Or.inl hj
  · exact Or.inr (arbitrary_far_feeder hc (by omega) hh hp hf hne hd).2.2.2.2.2

#print axioms source_interior_count
#print axioms decompose
#print axioms source_feeder_dichotomy

#print axioms highBalance
#print axioms packet_rank
#print axioms packet_upper
#print axioms arbitrary_far_feeder
end BB6.Agent31F321ArbitraryFar
