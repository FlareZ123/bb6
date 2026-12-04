import PairedGapExit
set_option autoImplicit false
namespace BB6.Agent43.PairedGapSweep
open Q

/-- Two-cell repair: the exterior suffix is never read or changed. -/
theorem exit_B_00 (v : Variant) (W : List Bool) :
    RightExit v B ([false,false] ++ W) 3 C (x ++ W) := by
  intro R
  rfl

/-- The nonterminal version of the short linear base. -/
theorem exit_B_10100 (v : Variant) (W : List Bool) :
    RightExit v B ([true,false,true,false,false] ++ W) 19 C (jOut ++ W) := by
  intro R
  cases v <;> rfl

theorem exit_B_11 (v : Variant) (W : List Bool) :
    RightExit v B ([true,true] ++ W) 3 B ([true,false] ++ W) := by
  intro R
  rfl

theorem exit_B_100_RA (W : List Bool) :
    RightExit .RA B ([true,false,false] ++ W) 5 A ([true,false,true] ++ W) := by
  intro R
  rfl

theorem exit_B_100_RD (W : List Bool) :
    RightExit .RD B ([true,false,false] ++ W) 5 B ([true,false,true] ++ W) := by
  intro R
  rfl

/-- A protected linear prefix ending at either zero barrier. -/
inductive ProtectedCode where
  | doubleZero
  | shortZero
  | alt (tail : ProtectedCode)
  | cross (tail : ProtectedCode)
deriving Repr

def ProtectedCode.input : ProtectedCode → List Bool
  | .doubleZero => [false,false]
  | .shortZero => [true,false,true,false,false]
  | .alt w => x ++ w.input
  | .cross w => j ++ w.input

def ProtectedCode.output : ProtectedCode → List Bool
  | .doubleZero => x
  | .shortZero => jOut
  | .alt w => x ++ w.output
  | .cross w => jOut ++ w.output

def ProtectedCode.cost : ProtectedCode → Nat
  | .doubleZero => 3
  | .shortZero => 19
  | .alt w => w.cost + 4
  | .cross w => w.cost + 20

/-- Arbitrarily many separators above an arbitrary opaque suffix. -/
theorem ProtectedCode.right_exit (v : Variant) (w : ProtectedCode) (W : List Bool) :
    RightExit v B (w.input ++ W) w.cost C (w.output ++ W) := by
  induction w with
  | doubleZero => exact exit_B_00 v W
  | shortZero => exact exit_B_10100 v W
  | alt w ih =>
    simpa only [ProtectedCode.input, ProtectedCode.output, ProtectedCode.cost,
      List.append_assoc] using exit_B_xC v ih
  | cross w ih =>
    simpa only [ProtectedCode.input, ProtectedCode.output, ProtectedCode.cost,
      List.append_assoc] using exit_B_jC v ih

#print axioms ProtectedCode.right_exit
#print axioms exit_B_11
#print axioms exit_B_100_RA
#print axioms exit_B_100_RD
end BB6.Agent43.PairedGapSweep
