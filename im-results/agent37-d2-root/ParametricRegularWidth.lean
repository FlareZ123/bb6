import DRegular
import Lean.Elab.Tactic.Omega

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
namespace BB6.Agent37ParametricWidth
open DRegular

def width (s : L) : Nat := 2*s.q+s.b

def potential (m : Nat) (s : L) : Nat :=
  m * width s - min s.b (6*m) - m*(6*m+6)

private theorem small (m : Nat) (s : L) (h : width s ≤ 6*m+6) : potential m s = 0 := by
  have hh := Nat.mul_le_mul_left m h
  unfold potential
  omega

private theorem zero_potential (m a : Nat) : potential m ⟨a,0,0⟩ = 0 := by
  apply small
  simp [width]

private theorem seed_potential (m a : Nat) (hm : 1 ≤ m) : potential m ⟨a,1,5⟩ = 0 := by
  apply small
  simp [width]
  omega

private theorem b_drop (m a a' q b : Nat) :
    potential m ⟨a',q-1,b⟩ ≤ potential m ⟨a,q,b⟩ := by
  have h : width ⟨a',q-1,b⟩ ≤ width ⟨a,q,b⟩ := by simp [width]; omega
  have hh := Nat.mul_le_mul_left m h
  unfold potential
  dsimp only at *
  omega

private theorem transfer (m : Nat) (s t : L)
    (hw : width t ≤ width s + 1)
    (hb : min s.b (6*m) ≤ min t.b (6*m) + 3) :
    potential m t ≤ potential m s + (m+3) := by
  have h := Nat.mul_le_mul_left m hw
  rw [Nat.mul_add, Nat.mul_one] at h
  unfold potential
  omega

private theorem e_reset (m a a' q : Nat) :
    potential m ⟨a',1,2*q+5⟩ ≤ potential m ⟨a,q,0⟩ + (m+3) := by
  by_cases h : 6*m ≤ 2*q
  · have he : min (2*q+5) (6*m) = 6*m := Nat.min_eq_right (by omega)
    have hw : width ⟨a',1,2*q+5⟩ = width ⟨a,q,0⟩+7 := by simp [width]; omega
    unfold potential
    rw [hw, Nat.mul_add]
    dsimp only
    rw [he, Nat.zero_min]
    omega
  · have hs : width ⟨a',1,2*q+5⟩ ≤ 6*m+6 := by simp [width]; omega
    rw [small m _ hs]
    omega

private theorem e_two (m a a' q : Nat) :
    potential m ⟨a',q+1,0⟩ ≤ potential m ⟨a,q,2⟩ + (m+3) := by
  apply transfer
  · simp [width]; omega
  · dsimp; omega

private theorem e_triple (m a a' q b : Nat) (hb : b ≥ 3) :
    potential m ⟨a',q+2,b-3⟩ ≤ potential m ⟨a,q,b⟩ + (m+3) := by
  apply transfer
  · simp [width]; omega
  · dsimp; omega

/-- For every positive scale m the per-return amortized width slope is 1+3/m. -/
theorem next_potential (m : Nat) (hm : 1 ≤ m) (s t : L) (h : next s = some t) :
    potential m t ≤ potential m s + (m+3) := by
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
        exact Nat.le_trans (b_drop _ _ _ _ _) (Nat.le_add_right _ _)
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
            simp [seed_potential,hm]
    · by_cases z0 : s.q = 0
      · simp [next,c2,c0,z0] at h
        cases h
        simp [seed_potential,hm]
      · by_cases b0 : s.b = 0
        · simp [next,c2,c0,z0,b0] at h
          cases h
          simpa only [← b0] using e_reset m s.a (8*(s.a/3-1)+5) s.q
        · by_cases b1 : s.b = 1
          · simp [next,c2,c0,z0,b0,b1] at h
          · by_cases b2 : s.b = 2
            · simp [next,c2,c0,z0,b0,b1,b2] at h
              cases h
              simpa only [← b2] using e_two m s.a (8*(s.a/3-1)+9) s.q
            · simp [next,c2,c0,z0,b0,b1,b2] at h
              cases h
              exact e_triple _ _ _ _ _ (by omega)

theorem width_le_potential (m : Nat) (s : L) :
    m*width s ≤ potential m s + 6*m + m*(6*m+6) := by
  unfold potential
  omega

/-- A path can also use independently source-certified reentries with width
    at most 6m+6. This abstract path charges one step per such reentry;
    it makes no source claim for the exceptional edge itself. -/
inductive Path (m : Nat) : Nat → L → L → Prop where
  | nil (s : L) : Path m 0 s s
  | regular {n s t u} : next s = some t → Path m n t u → Path m (n+1) s u
  | reentry {n s t u} : width t ≤ 6*m+6 → Path m n t u → Path m (n+1) s u

theorem path_potential (m : Nat) (hm : 1 ≤ m) {n s t} (h : Path m n s t) :
    potential m t ≤ potential m s + (m+3)*n := by
  induction h with
  | nil => simp
  | @regular n s t u hst _ ih =>
    have h1 := next_potential m hm s t hst
    rw [Nat.mul_succ]
    omega
  | @reentry n s t u hst _ ih =>
    have h1 := small m t hst
    rw [Nat.mul_succ]
    omega

theorem run_path (m n : Nat) (s t : L) (h : run n s = some t) : Path m n s t := by
  induction n generalizing s with
  | zero =>
    simp [run] at h
    cases h
    exact Path.nil _
  | succ n ih =>
    cases hn : next s with
    | none => simp [run,hn] at h
    | some u =>
      have hu : run n u = some t := by simpa [run,hn] using h
      exact Path.regular hn (ih u hu)

/-- Width at reentry checkpoints is bounded for *every* positive scale.
    Dividing by m gives W ≤ n+3n/m+6m+12 for an empty start. -/
theorem empty_path_width (m : Nat) (hm : 1 ≤ m) (n a : Nat) (t : L)
    (h : Path m n ⟨a,0,0⟩ t) :
    m*width t ≤ (m+3)*n + 6*m + m*(6*m+6) := by
  have hp := path_potential m hm h
  rw [zero_potential] at hp
  have hw := width_le_potential m t
  omega

theorem empty_run_width (m : Nat) (hm : 1 ≤ m) (n a : Nat) (t : L)
    (h : run n ⟨a,0,0⟩ = some t) :
    m*width t ≤ (m+3)*n + 6*m + m*(6*m+6) :=
  empty_path_width m hm n a t (run_path m n _ _ h)

#print axioms next_potential
#print axioms empty_path_width
#print axioms empty_run_width
end BB6.Agent37ParametricWidth
