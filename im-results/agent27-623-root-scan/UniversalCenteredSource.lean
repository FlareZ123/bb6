import FlatDrainChargeSource
import CenteredYPhysicalSource

namespace BB6.Agent27UniversalCenteredSource
open BusyBeaver.M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA
open BB6.Agent49FlatDrainSource
open BB6.Agent27FlatDrainChargeSource
open BB6.Agent27CenteredYPhysicalSource
open BB6.Agent27CenteredYResidualUpdate

/-- The source's actual parity and side determine the offset, including
    successful returns outside the sufficient survival cone. -/
def gamma (a d : Nat) : Int := centeredConstant (sectorOf a d)

theorem gamma_left (a d : Nat) (h : d≤a) : 10≤gamma a d ∧ gamma a d≤18 := by
  by_cases hp : d%2=1 <;> simp [gamma,sectorOf,centeredConstant,h,hp]

theorem gamma_right (a d : Nat) (h : a<d) : 2≤gamma a d ∧ gamma a d≤4 := by
  have hn : ¬d≤a := by omega
  by_cases hp : d%2=1 <;> simp [gamma,sectorOf,centeredConstant,hn,hp]

/-- Reduce every successful even-first return to bounded corrections in
    the actual unsorted output counters, including axis and diagonal cases.
    t is the centered offset in twice the unsorted gap. -/
theorem universal_charge_package (ell a d b e : Nat) (ha : a%2=0)
    (hp : 2*(min a d+3) ≤ 3^ell)
    (hs : highLevelNext (.D a d) = some (.D b e)) :
    ∃ c : Charge, ∃ t : Int,
      c.len≤ell ∧ -20≤t ∧ t≤16 ∧
      (e : Int) ≤ 3*sourceQ a d+14+4*(ell : Int) ∧
      4+(c.len : Int) ≤ (b : Int)+e-(a : Int)-d-sourceQ a d ∧
      (b : Int)+e-(a : Int)-d-sourceQ a d ≤ 9+3*(ell : Int) ∧
      2*((b : Int)-e) = sourceX a d + t + 2*(c.drift-c.excess) := by
  have hpack (A B Z : Nat) (hB : B≤min a d+3)
      (hbase : drainB A B Z = some (.D b e))
      (ht : -20≤gamma a d+2*((A : Int)-Z-3*(B : Int)-sourceP a d+3*sourceQ a d) ∧
        gamma a d+2*((A : Int)-Z-3*(B : Int)-sourceP a d+3*sourceQ a d)≤16)
      (he0 : (Z : Int)+3*(B : Int)≤3*sourceQ a d+14)
      (hm : 4≤(A : Int)+Z+3*(B : Int)-a-d-sourceQ a d ∧
        (A : Int)+Z+3*(B : Int)-a-d-sourceQ a d≤9) :
      ∃ c : Charge, ∃ t : Int,
        c.len≤ell ∧ -20≤t ∧ t≤16 ∧
      (e : Int) ≤ 3*sourceQ a d+14+4*(ell : Int) ∧
      4+(c.len : Int) ≤ (b : Int)+e-(a : Int)-d-sourceQ a d ∧
      (b : Int)+e-(a : Int)-d-sourceQ a d ≤ 9+3*(ell : Int) ∧
        2*((b : Int)-e) = sourceX a d + t + 2*(c.drift-c.excess) := by
    obtain ⟨c,hl,hb,he⟩ := original_charge ell A B Z b e (by omega) hbase
    obtain ⟨_,_,_,hE,_,_⟩ := charge_bounds c ell hl
    have hJE : (c.len : Int) ≤ c.drift+c.excess ∧ c.drift+c.excess ≤ 3*(ell : Int) := by
      rcases c with ⟨u,v,w,z⟩
      simp [Charge.len,Charge.drift,Charge.excess] at *
      omega
    refine ⟨c, gamma a d+2*((A : Int)-Z-3*(B : Int)-sourceP a d+3*sourceQ a d), hl,ht.1,ht.2,?_,?_,?_,?_⟩
    all_goals unfold sourceX gamma at * <;> omega
  simp only [highLevelNext] at hs
  by_cases h0 : a=0
  · subst a
    simp only [if_pos rfl] at hs
    by_cases h1 : d%2=1
    · simp only [if_pos h1] at hs
      have hgt : ¬d≤0 := by omega
      apply hpack (d+1) 2 2 (by omega) hs
      all_goals simp [gamma,sectorOf,centeredConstant,sourceP,sourceQ,hgt,h1] <;> omega
    · simp only [if_neg h1] at hs
      cases hs
      refine ⟨⟨0,0,0,0⟩,gamma 0 d-14,by simp [Charge.len],?_,?_,?_,?_,?_,?_⟩
      all_goals
        by_cases hd : d≤0 <;>
          simp [gamma,sectorOf,centeredConstant,sourceX,sourceP,sourceQ,h1,hd,Charge.drift,Charge.excess,Charge.len] <;> omega
  · simp only [if_neg h0] at hs
    by_cases h1 : d%2=1 ∧ a≥d+5
    · simp only [if_pos h1] at hs
      have hle : d≤a := by omega
      rw [Nat.min_eq_right hle] at hp
      apply hpack (a-d-5) (d+3) 5 (by simp [Nat.min_eq_right hle]) hs
      all_goals simp [gamma,sectorOf,centeredConstant,sourceP,sourceQ,hle,h1.1] <;> omega
    · simp only [if_neg h1] at hs
      by_cases h2 : d%2=0 ∧ a≥d+3
      · simp only [if_pos h2] at hs
        have hle : d≤a := by omega
        have hodd : d%2≠1 := by omega
        apply hpack (a-d-2) (d+2) 2 (by simp [Nat.min_eq_right hle]) hs
        all_goals simp [gamma,sectorOf,centeredConstant,sourceP,sourceQ,hle,hodd] <;> omega
      · simp only [if_neg h2, if_neg (show a%2≠1 by omega)] at hs
        by_cases h3 : a=d+2
        · simp only [if_pos h3] at hs
          have hle : d≤a := by omega
          have hodd : d%2≠1 := by omega
          apply hpack 0 a 2 (by rw [Nat.min_eq_right hle]; omega) hs
          all_goals simp [gamma,sectorOf,centeredConstant,sourceP,sourceQ,hle,hodd] <;> omega
        · simp only [if_neg h3] at hs
          by_cases h4 : d%2=1
          · simp only [if_pos h4] at hs
            apply hpack (d+4-a) (a-1) 3 (by omega) hs
            all_goals by_cases hle : d≤a <;>
              simp [gamma,sectorOf,centeredConstant,sourceP,sourceQ,hle,h4] <;> omega
          · simp only [if_neg h4] at hs
            rw [←full_bundle] at hs
            apply hpack (d+1-a) (a+1) 0 (by omega) hs
            all_goals by_cases hle : d≤a <;>
              simp [gamma,sectorOf,centeredConstant,sourceP,sourceQ,hle,h4] <;> omega

theorem universal_gap_charge (ell a d b e : Nat) (ha : a%2=0)
    (hp : 2*(min a d+3) ≤ 3^ell)
    (hs : highLevelNext (.D a d) = some (.D b e)) :
    ∃ c : Charge, ∃ t : Int,
      c.len≤ell ∧ -20≤t ∧ t≤16 ∧
      2*((b : Int)-e) = sourceX a d + t + 2*(c.drift-c.excess) := by
  obtain ⟨c,t,hl,ht0,ht1,_,_,_,hg⟩ := universal_charge_package ell a d b e ha hp hs
  exact ⟨c,t,hl,ht0,ht1,hg⟩

/-- The universal physical residual recurrence. It is conditional on
    success, not on the stronger sufficient-budget cone. -/
theorem universal_centered_step (ell a d b e : Nat) (ha : a%2=0)
    (hp : 2*(min a d+3) ≤ 3^ell)
    (hs : highLevelNext (.D a d) = some (.D b e)) :
    ∃ k : Int,
      (if e≤b then
        sourceX b e = sourceX a d - 6*sourceQ b e + k ∧
        -10*(ell : Int)-38 ≤ k ∧ k≤2*(ell : Int)+6
      else
        sourceX b e = -sourceX a d - 6*sourceQ b e + k ∧
        -2*(ell : Int)-20 ≤ k ∧ k≤10*(ell : Int)+18) := by
  obtain ⟨c,t,hl,htlo,hthi,hgap⟩ := universal_gap_charge ell a d b e ha hp hs
  obtain ⟨_,_,_,_,hc0,hc1⟩ := charge_bounds c ell hl
  by_cases hle : e≤b
  · obtain ⟨hg0,hg1⟩ := gamma_left b e hle
    refine ⟨t+2*(c.drift-c.excess)-gamma b e,?_⟩
    simp only [if_pos hle]
    unfold sourceX sourceP sourceQ gamma at *
    simp only [if_pos hle] at *
    omega
  · obtain ⟨hg0,hg1⟩ := gamma_right b e (by omega)
    refine ⟨-t-2*(c.drift-c.excess)-gamma b e,?_⟩
    simp only [if_neg hle]
    unfold sourceX sourceP sourceQ gamma at *
    simp only [if_neg hle] at *
    omega

#print axioms universal_charge_package
#print axioms universal_gap_charge
#print axioms universal_centered_step
end BB6.Agent27UniversalCenteredSource
