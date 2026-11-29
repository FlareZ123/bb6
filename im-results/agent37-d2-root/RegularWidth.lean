import DRegular
import Lean.Elab.Tactic.Omega

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
namespace BB6.Agent37RegularWidth
open DRegular

/-- Number of represented suffix bits in the regular source section. -/
def width (s : L) : Nat := 2*s.q+s.b

/-- Scaled, capped amortization credit. Its fixed cutoff absorbs small resets. -/
def potential (s : L) : Nat := 8*width s - min s.b 48 - 368

private theorem zero_potential (a : Nat) : potential ⟨a,0,0⟩ = 0 := by
  simp [potential,width]

private theorem seed_potential (a : Nat) : potential ⟨a,1,5⟩ = 0 := by
  simp [potential,width]

private theorem b_drop (a a' q b : Nat) :
    potential ⟨a',q-1,b⟩ ≤ potential ⟨a,q,b⟩ := by
  simp [potential,width]
  omega

private theorem e_reset (a a' q : Nat) :
    potential ⟨a',1,2*q+5⟩ ≤ potential ⟨a,q,0⟩ + 11 := by
  simp [potential,width]
  omega

private theorem e_two (a a' q : Nat) :
    potential ⟨a',q+1,0⟩ ≤ potential ⟨a,q,2⟩ + 11 := by
  simp [potential,width]
  omega

private theorem e_triple (a a' q b : Nat) (hb : b ≥ 3) :
    potential ⟨a',q+2,b-3⟩ ≤ potential ⟨a,q,b⟩ + 11 := by
  simp [potential,width]
  omega

/-- Each successful regular return increases the scaled potential by at most 11. -/
theorem next_potential (s t : L) (h : next s = some t) :
    potential t ≤ potential s + 11 := by
  by_cases c2 : s.a % 3 = 2
  · by_cases z0 : s.q = 0
    · simp [next,c2,z0] at h
      cases h
      simp [zero_potential]
    · by_cases z1 : s.q = 1
      · simp [next,c2,z0,z1] at h
        cases h
        simp [zero_potential]
      · simp [next,c2,z0,z1] at h
        cases h
        exact Nat.le_trans (b_drop _ _ _ _) (Nat.le_add_right _ _)
  · by_cases c0 : s.a % 3 = 0
    · by_cases z0 : s.q = 0
      · simp [next,c2,c0,z0] at h
        cases h
        simp [zero_potential]
      · by_cases b0 : (s.b+1)%3 = 0
        · simp [next,c2,c0,z0,b0] at h
          cases h
          simp [zero_potential]
        · by_cases b1 : (s.b+1)%3 = 1
          · simp [next,c2,c0,z0,b0,b1] at h
            cases h
            simp [zero_potential]
          · simp [next,c2,c0,z0,b0,b1] at h
            cases h
            simp [seed_potential]
    · by_cases z0 : s.q = 0
      · simp [next,c2,c0,z0] at h
        cases h
        simp [seed_potential]
      · by_cases b0 : s.b = 0
        · simp [next,c2,c0,z0,b0] at h
          cases h
          simpa only [← b0] using e_reset s.a (8*(s.a/3-1)+5) s.q
        · by_cases b1 : s.b = 1
          · simp [next,c2,c0,z0,b0,b1] at h
          · by_cases b2 : s.b = 2
            · simp [next,c2,c0,z0,b0,b1,b2] at h
              cases h
              simpa only [← b2] using e_two s.a (8*(s.a/3-1)+9) s.q
            · simp [next,c2,c0,z0,b0,b1,b2] at h
              cases h
              exact e_triple _ _ _ _ (by omega)

theorem width_le_potential (s : L) :
    8*width s ≤ potential s + 416 := by
  unfold potential
  omega

/-- All regular-model paths have uniformly bounded amortized width slope. -/
theorem run_potential (n : Nat) (s t : L) (h : run n s = some t) :
    potential t ≤ potential s + 11*n := by
  induction n generalizing s with
  | zero =>
    simp [run] at h
    cases h
    simp
  | succ n ih =>
    cases hn : next s with
    | none => simp [run,hn] at h
    | some u =>
      have hu : run n u = some t := by simpa [run,hn] using h
      have hh := ih u hu
      have hs := next_potential s u hn
      omega

theorem run_width (n : Nat) (s t : L) (h : run n s = some t) :
    8*width t ≤ potential s + 11*n + 416 := by
  have h1 := run_potential n s t h
  have h2 := width_le_potential t
  omega

theorem empty_run_width (n a : Nat) (t : L) (h : run n ⟨a,0,0⟩ = some t) :
    8*width t ≤ 11*n + 416 := by
  simpa [zero_potential] using run_width n ⟨a,0,0⟩ t h

/-- These two exact exception-return families do not consume width credit. -/
theorem exceptional_EB_width (a a' p : Nat) :
    potential ⟨a',1,5⟩ ≤ potential ⟨a,p+2,1⟩ := by
  simp [seed_potential]

theorem exceptional_q4_EEA_width (a a' : Nat) :
    potential ⟨a',3,2⟩ ≤ potential ⟨a,4,1⟩ := by
  simp [potential,width]

#print axioms next_potential
#print axioms run_width
#print axioms empty_run_width
#print axioms exceptional_EB_width
#print axioms exceptional_q4_EEA_width
end BB6.Agent37RegularWidth
