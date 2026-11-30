import CarryStream

namespace Agent27.G16

theorem ordinary_ge_two (x : Nat) (e : Signal) (hx : 2 ≤ x) :
    2 ≤ (ordinary x e).1 := by
  cases e with
  | quiet => simpa [ordinary] using hx
  | add n => simp [ordinary]; omega
  | carry c =>
    by_cases h : (x+c-2)%2=0 <;>
      simp [ordinary, h] <;> omega

theorem carry_twice (x c : Nat) (hx : 2 ≤ x) :
    2*(ordinary x (.carry c)).1 =
      x+c+2+5*((x+c)%2) := by
  by_cases h : (x+c-2)%2=0 <;>
    simp [ordinary, h] <;> omega

def residueStep (r : Nat) : Signal → Nat
  | .quiet => r%5
  | .add n => (r+n)%5
  | .carry c => (3*(r+c+2))%5

theorem ordinary_residue (x : Nat) (e : Signal) (hx : 2 ≤ x) :
    (ordinary x e).1 % 5 = residueStep (x%5) e := by
  cases e with
  | quiet => simp [ordinary, residueStep]
  | add n => simp [ordinary, residueStep]
  | carry c =>
    have h := carry_twice x c hx
    simp only [residueStep]
    omega

theorem ordinary_same_residue_order (x y : Nat) (e : Signal)
    (hx : 2 ≤ x) (hxy : x ≤ y) (hr : x%5=y%5) :
    (ordinary x e).1 ≤ (ordinary y e).1 ∧
      (ordinary x e).1%5=(ordinary y e).1%5 := by
  have hy : 2 ≤ y := by omega
  have hm : (ordinary x e).1%5=(ordinary y e).1%5 := by
    rw [ordinary_residue x e hx, ordinary_residue y e hy, hr]
  refine ⟨?_,hm⟩
  cases e with
  | quiet => simpa [ordinary] using hxy
  | add n => simp [ordinary]; omega
  | carry c =>
    have h1 := carry_twice x c hx
    have h2 := carry_twice y c hy
    by_cases he : x=y
    · simp [he]
    · have hg : x+5 ≤ y := by omega
      omega

theorem runOrd_ge_two (x : Nat) (w : List Signal) (hx : 2 ≤ x) :
    2 ≤ (runOrd x w).1 := by
  induction w generalizing x with
  | nil => simpa [runOrd] using hx
  | cons e es ih =>
    simpa [runOrd] using ih (ordinary x e).1 (ordinary_ge_two x e hx)

theorem runOrd_same_residue_order (x y : Nat) (w : List Signal)
    (hx : 2 ≤ x) (hxy : x ≤ y) (hr : x%5=y%5) :
    (runOrd x w).1 ≤ (runOrd y w).1 ∧
      (runOrd x w).1%5=(runOrd y w).1%5 := by
  induction w generalizing x y with
  | nil => exact ⟨hxy,hr⟩
  | cons e es ih =>
    have h := ordinary_same_residue_order x y e hx hxy hr
    simpa [runOrd] using
      ih (ordinary x e).1 (ordinary y e).1 (ordinary_ge_two x e hx) h.1 h.2

def residueRun : Nat → List Signal → Nat
  | r, [] => r
  | r, e::es => residueRun (residueStep r e) es

theorem runOrd_residue (x : Nat) (w : List Signal) (hx : 2 ≤ x) :
    (runOrd x w).1%5 = residueRun (x%5) w := by
  induction w generalizing x with
  | nil => rfl
  | cons e es ih =>
    simp only [runOrd, residueRun]
    rw [ih (ordinary x e).1 (ordinary_ge_two x e hx), ordinary_residue x e hx]

def orbitN (F : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => F (orbitN F x n)

-- No periodic orbit can have two different boundary states in one residue
-- class when the corresponding residue-return map preserves order.
theorem residue_return_fixed (F : Nat → Nat) (x n : Nat)
    (hpres : ∀ y, 2 ≤ y → 2 ≤ F y)
    (hmod : ∀ y z, 2 ≤ y → 2 ≤ z → y%5=z%5 → F y%5=F z%5)
    (hmono : ∀ y z, 2 ≤ y → y≤z → y%5=z%5 → F y≤F z)
    (hx : 2 ≤ x) (hr : F x%5=x%5) (hn : 0<n)
    (hcycle : orbitN F x n=x) : F x=x := by
  have hp : ∀ k, 2 ≤ orbitN F x k ∧ orbitN F x k %5=x%5 := by
    intro k
    induction k with
    | zero => exact ⟨hx,rfl⟩
    | succ k ih =>
      have hh := hmod (orbitN F x k) x ih.1 hx ih.2
      exact ⟨hpres _ ih.1, hh.trans hr⟩
  by_cases hne : F x = x
  · exact hne
  · have hcases : x<F x ∨ F x<x := by omega
    cases n with
    | zero => omega
    | succ n =>
      rcases hcases with hlt | hlt
      · have hUp : ∀ k, F x ≤ orbitN F x (k+1) := by
          intro k
          induction k with
          | zero => exact Nat.le_refl _
          | succ k ih =>
            have hh := hp (k+1)
            have hle : x≤orbitN F x (k+1) := by omega
            exact hmono x _ hx hle hh.2.symm
        have hh := hUp n
        omega
      · have hDown : ∀ k, orbitN F x (k+1) ≤ F x := by
          intro k
          induction k with
          | zero => exact Nat.le_refl _
          | succ k ih =>
            have hh := hp (k+1)
            have hle : orbitN F x (k+1)≤x := by omega
            exact hmono _ x hh.1 hle hh.2
        have hh := hDown n
        omega

theorem period_residue_return_fixed (w : List Signal) (x n : Nat)
    (hx : 2 ≤ x) (hr : (runOrd x w).1%5=x%5) (hn : 0<n)
    (hcycle : orbitN (fun y => (runOrd y w).1) x n=x) :
    (runOrd x w).1=x := by
  apply residue_return_fixed (fun y => (runOrd y w).1) x n
  · intro y hy
    exact runOrd_ge_two y w hy
  · intro y z hy hz hmod
    rw [runOrd_residue y w hy, runOrd_residue z w hz, hmod]
  · intro y z hy hle hmod
    exact (runOrd_same_residue_order y z w hy hle hmod).1
  · exact hx
  · exact hr
  · exact hn
  · exact hcycle

end Agent27.G16

#print axioms Agent27.G16.carry_twice
#print axioms Agent27.G16.ordinary_residue
#print axioms Agent27.G16.runOrd_same_residue_order
#print axioms Agent27.G16.runOrd_residue
#print axioms Agent27.G16.residue_return_fixed
#print axioms Agent27.G16.period_residue_return_fixed
