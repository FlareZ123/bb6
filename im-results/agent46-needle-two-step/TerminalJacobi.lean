import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic

namespace BB6.Agent46NeedleJacobi
def den (m : Nat) : Nat := 2^m+3

theorem den_mod8 (m : Nat) (hm : 3≤m) : den m % 8 = 3 := by
  obtain ⟨k,rfl⟩ : ∃ k : Nat, m=k+3 := ⟨m-3,by omega⟩
  rw [den,pow_add,Nat.add_mod,Nat.mul_mod]
  norm_num

theorem character (n m : Nat) (C : Int) (hm : 3≤m)
    (h : (den m : Int) ∣ (2:Int)^n+C) :
    jacobiSym (-C) (den m) = (-1:Int)^n := by
  have h8 := den_mod8 m hm
  have ho : Odd (den m) := Nat.odd_iff.mpr (by omega)
  have hc : (-C) ≡ (2:Int)^n [ZMOD (den m : Int)] :=
    Int.modEq_iff_dvd.mpr (by simpa using h)
  calc
    jacobiSym (-C) (den m) = jacobiSym ((2:Int)^n) (den m) :=
      jacobiSym.mod_left' hc
    _ = (-1:Int)^n := by
      rw [jacobiSym.pow_left,jacobiSym.at_two ho,ZMod.χ₈_nat_eq_if_mod_eight]
      have h2 : den m % 2 = 1 := by omega
      simp [h8,h2]

/-- Reduces the astronomically large modulus to at most four times the
    magnitude of the affine correction, for either sign of that correction. -/
theorem reduced_character (n m : Nat) (C : Int) (hm : 3≤m)
    (h : (den m : Int) ∣ (2:Int)^n+C) :
    jacobiSym (-C) (den m % (4*C.natAbs)) = (-1:Int)^n := by
  have h8 := den_mod8 m hm
  have ho : Odd (den m) := Nat.odd_iff.mpr (by omega)
  calc
    jacobiSym (-C) (den m % (4*C.natAbs)) = jacobiSym (-C) (den m) := by
      simpa using (jacobiSym.mod_right (-C) ho).symm
    _ = (-1:Int)^n := character n m C hm h

/-- Exact root-specific formulation used by the word-sized C++ filter. -/
theorem terminal_character (n m : Nat) (hm : 3≤m)
    (h : (den m : Int) ∣ (2:Int)^n+5-2*(m:Int)) :
    let u := 2*m-5
    (if u%4=3 then -jacobiSym ((den m : Int) % (u:Int)) u
      else jacobiSym ((den m : Int) % (u:Int)) u) = (-1:Int)^n := by
  dsimp
  let u : Nat := 2*m-5
  have hu : u%2=1 := by dsimp [u]; omega
  have hcast : (u:Int) = 2*(m:Int)-5 := by dsimp [u]; omega
  have h8 := den_mod8 m hm
  have h4 : den m % 4=3 := by omega
  have h2 : den m % 2=1 := by omega
  have hC : (den m:Int) ∣ (2:Int)^n+(-(u:Int)) := by
    rw [hcast]
    convert h using 1 <;> ring
  have hc : jacobiSym (u:Int) (den m) = (-1:Int)^n := by
    simpa using character n m (-(u:Int)) hm hC
  have hqr := jacobiSym.quadratic_reciprocity_if (a:=u) (b:=den m) hu h2
  rw [h4] at hqr
  simp only [and_true] at hqr
  rw [jacobiSym.mod_left (den m : Int) u] at hqr
  exact hqr.trans hc

/-- Directly consumes the exact original-source parent equation and the
    compact affine invariant. No assumptions on the size of the history. -/
theorem affine_parent_character (n L b q w : Nat) (d : Int) (hw : 2≤w)
    (hf : 2*(L:Int)*(b:Int)=(2:Int)^n+d)
    (hp : (b:Int)=(den (w+1):Int)*(q:Int)+3*(2:Int)^w+(w:Int)+3) :
    let C := d+(L:Int)*(5-2*((w+1:Nat):Int))
    jacobiSym (-C) (den (w+1) % (4*C.natAbs)) = (-1:Int)^n := by
  dsimp
  let C := d+(L:Int)*(5-2*((w+1:Nat):Int))
  have he : (2:Int)^n+C = (den (w+1):Int)*((L:Int)*(2*(q:Int)+3)) := by
    calc
      (2:Int)^n+C = 2*(L:Int)*(b:Int)+(L:Int)*(5-2*((w+1:Nat):Int)) := by
        rw [hf]; dsimp [C]; ring
      _ = (den (w+1):Int)*((L:Int)*(2*(q:Int)+3)) := by
        rw [hp]
        simp only [den,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
        ring
  exact reduced_character n (w+1) C (by omega) ⟨_,he⟩

#print axioms den_mod8
#print axioms character
#print axioms reduced_character
#print axioms terminal_character
#print axioms affine_parent_character
end BB6.Agent46NeedleJacobi
