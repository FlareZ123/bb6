import F126FreshBlocks

namespace BB6.Agent26F126HeadArithmetic
open BB6.Agent26F126RightPass BB6.Agent26F126Normalized

/-- The two head modes share one integer coordinate u. The oldest atom is
    always 2*u-5, and the head length is 2*u-4 (A) or 2*u-5 (F). -/
def coordinate (y : Nat) : Nat := (y+5)/2

def tip (u : Nat) (mode : Bool) : Nat :=
  if mode then 2*u-5 else 2*u-4

theorem coordinate_tip (u : Nat) (mode : Bool) (hu : 3≤u) :
    coordinate (tip u mode) = u := by
  cases mode <;> simp [coordinate,tip] <;> omega

/-- The actual reset is a deterministic 3/2 map, not an arbitrary bit
    choice. Its emitted gap is the parity bit of the same coordinate. -/
theorem reset_parameter (u : Nat) (tail : List Bool) (hu : 8≤u) :
    resetOut (2*u-5) tail =
      ones (tip (3*(u/2)) false)++zeros (1+2*(u%2))++true::tail := by
  obtain ⟨_,h⟩ := reset_odd_gap (2*u-5) tail (by omega) (by omega)
  rw [h]
  have hg : (2*u-5-10)%4=1+2*(u%2) := by omega
  have hy : 20+6*((2*u-5-10)/4)=tip (3*(u/2)) false := by
    simp [tip]
    omega
  rw [hg,hy]

/-- On the nonreset branch the oldest A atom contributes 2*u-5 ones.
    Every other contribution is a nonnegative addition D. This isolates
    the exact coordinate update u ↦ u + floor(D/2). -/
theorem direct_parameter (u D : Nat) (hu : 3≤u) :
    coordinate (2*u-5+D)=u+D/2 ∧
    (2*u-5+D)%2=(D+1)%2 := by
  unfold coordinate
  constructor <;> omega

#print axioms reset_parameter
#print axioms direct_parameter
end BB6.Agent26F126HeadArithmetic
