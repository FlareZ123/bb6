import UniversalCenteredSource

namespace BB6.Agent27UniversalTerminalSource
open BusyBeaver.M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA
open BB6.Agent49ParitySource
open BB6.Agent49FlatDrainSource
open BB6.Agent27FlatDrainChargeSource
open BB6.Agent27CenteredYPhysicalSource
open BB6.Agent27UniversalCenteredSource

private theorem shield_mono {a b : Nat} (h : a≤b) : shield a≤shield b := by
  have hp : 3^a ≤ 3^b := Nat.pow_le_pow_right (by omega) h
  have ha := shield_closed a
  have hb := shield_closed b
  omega

/-- A parity-aware terminal gate, using the sharper matched-parity shield.
    The sign matters: the right branch starts with a positive offset. -/
theorem terminal_signed_gap (ell a d : Nat) (he : a%2=0)
    (hb : min a d+3 < shield ell) (hf : highLevelNext (.D a d)=none) :
    (a : Int)-d ≤ (ell : Int)+4 ∧ -(ell : Int)+2 ≤ (a : Int)-d := by
  have ha : a≠0 := by
    intro hz
    subst a
    obtain ⟨aa,dd,h⟩ := next_zero_total d
    rw [h] at hf
    contradiction
  constructor
  · by_cases hgood : (a : Int)-d ≤ (ell : Int)+4
    · exact hgood
    exfalso
    have hp : a≥d+ell+5 := by omega
    have hmin : min a d=d := Nat.min_eq_right (by omega)
    rw [hmin] at hb
    by_cases ho : d%2=1
    · have hs : d+3<shield (a-d-5) := Nat.lt_of_lt_of_le hb (shield_mono (by omega))
      obtain ⟨aa,dd,hr⟩ := matching_parity_shield (d+3) (a-d-5) 5 hs (by omega)
      simp only [highLevelNext,if_neg ha,if_pos (show d%2=1 ∧ a≥d+5 from ⟨ho,by omega⟩)] at hf
      rw [hr] at hf
      contradiction
    · have hs : d+2<shield (a-d-2) := by
        have hm := shield_mono (a:=ell) (b:=a-d-2) (by omega)
        omega
      obtain ⟨aa,dd,hr⟩ := matching_parity_shield (d+2) (a-d-2) 2 hs (by omega)
      simp only [highLevelNext,if_neg ha,if_neg (show ¬(d%2=1 ∧ a≥d+5) by omega),
        if_pos (show d%2=0 ∧ a≥d+3 by omega)] at hf
      rw [hr] at hf
      contradiction
  · by_cases hgood : -(ell : Int)+2 ≤ (a : Int)-d
    · exact hgood
    exfalso
    have hp : a+ell-1≤d := by omega
    have hell : 1≤ell := by
      by_cases h0 : ell=0
      · subst ell
        simp [shield] at hb
        have hh : min a d=0 := by omega
        have hd : d=0 := by omega
        omega
      · omega
    have hright : a≤d := by omega
    have h1 : ¬(d%2=1 ∧ a≥d+5) := by omega
    have h2 : ¬(d%2=0 ∧ a≥d+3) := by omega
    have h3 : a%2≠1 := by omega
    have h4 : a≠d+2 := by omega
    rw [Nat.min_eq_left hright] at hb
    simp only [highLevelNext,if_neg ha,if_neg h1,if_neg h2,if_neg h3,if_neg h4] at hf
    by_cases ho : d%2=1
    · simp only [if_pos ho] at hf
      have hm := shield_mono (a:=ell) (b:=d+4-a) (by omega)
      have hs : a-1<shield (d+4-a) := by omega
      obtain ⟨aa,dd,hr⟩ := matching_parity_shield (a-1) (d+4-a) 3 hs (by omega)
      rw [hr] at hf
      contradiction
    · simp only [if_neg ho] at hf
      rw [←full_bundle] at hf
      have hm := shield_mono (a:=ell) (b:=d+1-a) (by omega)
      have hs : a+1<shield (d+1-a) := by omega
      obtain ⟨aa,dd,hr⟩ := matching_parity_shield (a+1) (d+1-a) 0 hs (by omega)
      rw [hr] at hf
      contradiction

private theorem exponential_slack (ell : Nat) (h : 2≤ell) :
    16+8*ell < 4*3^ell+1 := by
  induction ell with
  | zero => omega
  | succ ell ih =>
    by_cases h2 : ell=1
    · subst ell; decide
    · have hi := ih (by omega)
      rw [Nat.pow_succ]
      omega

/-- Any successful predecessor of a halting section lies in the *actual*
    centered terminal strip, with no cone condition and no assumed phase. -/
theorem universal_terminal_pullback (ell a d b e : Nat) (ha : a%2=0)
    (hp : 2*(min a d+3)≤3^ell)
    (hs : highLevelNext (.D a d)=some (.D b e))
    (hf : highLevelNext (.D b e)=none) :
    -4*(ell : Int)-12 ≤ sourceX a d ∧ sourceX a d≤12*(ell : Int)+28 := by
  have hell : 2≤ell := by
    by_cases h0 : ell=0
    · subst ell; simp at hp; omega
    · by_cases h1 : ell=1
      · subst ell; simp at hp; omega
      · omega
  obtain ⟨c,t,hl,htlo,hthi,he,_,_,hg⟩ := universal_charge_package ell a d b e ha hp hs
  have hq : sourceQ a d=(min a d : Nat) := by
    by_cases h : d≤a
    · simp [sourceQ,h,Nat.min_eq_right h]
    · simp [sourceQ,h,Nat.min_eq_left (by omega : a≤d)]
  have hshield := shield_closed ell
  have hslack := exponential_slack ell hell
  have hsmall : min b e+3<shield ell := by omega
  have hpar := next_preserves_even a d b e ha hs
  obtain ⟨hplo,hphi⟩ := terminal_signed_gap ell b e hpar hsmall hf
  obtain ⟨_,_,_,_,hc0,hc1⟩ := charge_bounds c ell hl
  omega

#print axioms terminal_signed_gap
#print axioms universal_terminal_pullback
end BB6.Agent27UniversalTerminalSource
