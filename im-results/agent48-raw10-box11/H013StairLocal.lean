import H013DyadicStair

namespace H013Dyadic

/-- Composition's effective jump is a maximum, not the sum of the
individual jump exponents. The signed incoming exponent is the budget. -/
theorem Stair.comp_up_le_iff (f g : Stair) (w : Int) :
    ((f.comp g).up : Int) ≤ w ↔
      (f.up : Int) ≤ w ∧ (g.up : Int) ≤ w-f.slope := by
  by_cases h : f.down ≤ g.up
  · simp [comp, h, slope]
    omega
  · simp [comp, h, slope]
    omega

/-- Chronological list of backward threshold operators. -/
def Stair.route : List Stair → Stair
  | [] => identity
  | f::fs => f.comp (route fs)

/-- Check the jump bound locally, charging signed slope at each step. -/
def Stair.routeFits (w : Int) : List Stair → Prop
  | [] => 0 ≤ w
  | f::fs => (f.up : Int) ≤ w ∧ routeFits (w-f.slope) fs

theorem Stair.route_up_iff (fs : List Stair) (w : Int) :
    ((route fs).up : Int) ≤ w ↔ routeFits w fs := by
  induction fs generalizing w with
  | nil => simp [route, routeFits, identity]
  | cons f fs ih => rw [route, comp_up_le_iff, ih, routeFits]

theorem Stair.route_slope (fs : List Stair) :
    (route fs).slope = (fs.map slope).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [route, slope_comp, ih]

/-- Binary value with the chronological first bit least significant. -/
def binaryValue : List Bool → Int
  | [] => 0
  | b::bs => (if b then 1 else 0)+2*binaryValue bs

/-- In F, first consumes one unit before halving, second only halves.
The boolean denotes second. The final close has threshold 4x-3. -/
def binaryFStep (b : Bool) : Stair := ⟨1,0,0,if b then -1 else 1⟩
def binaryFClose : List Bool → Stair
  | [] => ⟨2,0,0,-3⟩
  | b::bs => (binaryFStep b).comp (binaryFClose bs)

/-- Exact affine signed extension of a whole F binary suffix and close.
In particular its zero threshold is strictly negative. -/
theorem binaryFClose_eq (bs : List Bool) :
    binaryFClose bs =
      ⟨bs.length+2,0,0,-(2:Int)^(bs.length+1)-1-2*binaryValue bs⟩ := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b <;>
      simp [binaryFClose, ih, binaryFStep, Stair.comp, binaryValue,
        Nat.add_assoc, Int.pow_succ] <;> omega

/-- The signed shadow from the mixed prefix is accepted at zero exactly
on this interval; no simulation of the actual enormous main register. -/
theorem binaryFClose_zero_iff (bs : List Bool) (y : Int) :
    (binaryFClose bs).maxInput y = 0 ↔
      -(2:Int)^(bs.length+1)-1-2*binaryValue bs ≤ y ∧
        y < (2:Int)^(bs.length+1)-1-2*binaryValue bs := by
  have H := (binaryFClose bs).eval_le_iff 0 y
  have K := (binaryFClose bs).eval_le_iff 1 y
  rw [binaryFClose_eq] at H K ⊢
  simp [Stair.eval, Int.pow_succ] at H K
  simp only [Int.pow_succ]
  omega

/-- Factor the zero-error test and jump test through an arbitrary
mixed-prefix threshold followed by a pure binary F suffix. -/
theorem prefix_binary_close_tests (p : Stair) (bs : List Bool) (w : Int) :
    ((p.comp (binaryFClose bs)).up : Int) ≤ w ∧
      (p.comp (binaryFClose bs)).maxInput 0 = 0 ↔
    (p.up : Int) ≤ w ∧ (bs.length : Int)+2 ≤ w-p.slope ∧
      -(2:Int)^(bs.length+1)-1-2*binaryValue bs ≤ p.maxInput 0 ∧
      p.maxInput 0 < (2:Int)^(bs.length+1)-1-2*binaryValue bs := by
  rw [Stair.comp_up_le_iff, Stair.maxInput_comp, binaryFClose_zero_iff]
  have H : (binaryFClose bs).up = bs.length+2 := by rw [binaryFClose_eq]
  rw [H]
  simp only [Int.natCast_add, Int.cast_ofNat_Int]
  simp only [and_assoc]


/-- Forward right-adjoint evaluation through chronological thresholds. -/
def Stair.shadow : List Stair → Int → Int
  | [],y => y
  | f::fs,y => shadow fs (f.maxInput y)

theorem Stair.maxInput_identity (y : Int) : identity.maxInput y=y := by
  simp [identity,maxInput]

theorem Stair.route_maxInput (fs : List Stair) (y : Int) :
    (route fs).maxInput y = shadow fs y := by
  induction fs generalizing y with
  | nil => exact maxInput_identity y
  | cons f fs ih => rw [route,maxInput_comp,ih,shadow]

theorem Stair.maxInput_nonpos (f : Stair) (h : 0 < f.eval 1)
    {y : Int} (hy : y≤0) : f.maxInput y≤0 := by
  have H := f.eval_le_iff 1 y
  omega

theorem Stair.shadow_nonpos (fs : List Stair)
    (h : ∀ f ∈ fs, 0 < f.eval 1) {y : Int} (hy : y≤0) :
    shadow fs y≤0 := by
  induction fs generalizing y with
  | nil => exact hy
  | cons f fs ih =>
    exact ih (fun g hg => h g (by simp [hg]))
      (maxInput_nonpos f (h f (by simp)) hy)

theorem Stair.maxInput_pow_add (f : Stair) (w : Nat) (hw : f.up≤w) (y : Int) :
    f.maxInput (2^w+y)=f.maxInput y+2^(w-f.up+f.down) := by
  have he : w=f.up+(w-f.up) := by omega
  have hp : (2:Int)^w=2^f.up*2^(w-f.up) :=
    (congrArg (fun n : Nat => (2:Int)^n) he).trans (Int.pow_add _ _ _)
  have H := f.maxInput_period y (2^(w-f.up))
  rw [← hp] at H
  rw [Int.pow_add,Int.mul_comm (2^(w-f.up)) _,Int.add_comm (2^w) y]
  exact H

theorem Stair.route_shift (fs : List Stair) (w : Nat)
    (hf : routeFits w fs) (y : Int) :
    (route fs).maxInput (2^w+y)=shadow fs y+2^(w-(route fs).up+(route fs).down) := by
  rw [maxInput_pow_add _ _ (by have H := (route_up_iff fs w).2 hf; omega),
    route_maxInput]

#print axioms Stair.route_maxInput
#print axioms Stair.shadow_nonpos
#print axioms Stair.route_shift

#print axioms Stair.comp_up_le_iff
#print axioms Stair.route_up_iff
#print axioms binaryFClose_eq
#print axioms binaryFClose_zero_iff
#print axioms prefix_binary_close_tests

end H013Dyadic
