import Std

namespace H013Dyadic

/-- A monotone integer staircase with dyadic jump and plateau widths. -/
structure Stair where
  up : Nat
  down : Nat
  shift : Int
  offset : Int
  deriving DecidableEq, Repr

def Stair.eval (f : Stair) (x : Int) : Int :=
  2^f.up*((x+f.shift)/2^f.down)+f.offset

def Stair.identity : Stair := ⟨0,0,0,0⟩

theorem Stair.eval_identity (x : Int) : identity.eval x=x := by
  simp [identity,eval]

private theorem pow_pos (n : Nat) : 0 < (2:Int)^n := Int.pow_pos (by decide : (0:Int)<2)

/-- Exact composition; no growth in the number of arithmetic operations. -/
def Stair.comp (f g : Stair) : Stair :=
  if f.down ≤ g.up then
    ⟨f.up+g.up-f.down,g.down,g.shift,
      2^f.up*((g.offset+f.shift)/2^f.down)+f.offset⟩
  else
    ⟨f.up,g.down+f.down-g.up,
      g.shift+2^g.down*((g.offset+f.shift)/2^g.up),f.offset⟩

private theorem floor_shift (x k p : Int) (hp : 0<p) :
    (x+p*k)/p=x/p+k := by
  rw [Int.mul_comm p k,Int.add_comm x _,Int.mul_add_ediv_right _ _ (by omega)]
  omega

private theorem floor_cancel_left (x c p q : Int) (hp : 0<p) (_hq : 0<q) :
    (p*x+c)/(p*q)=(x+c/p)/q := by
  rw [Int.ediv_mul_of_nonneg (Int.le_of_lt hp),Int.mul_comm p x,Int.mul_add_ediv_right _ _ (by omega)]

theorem Stair.eval_comp (f g : Stair) (x : Int) :
    (f.comp g).eval x=f.eval (g.eval x) := by
  by_cases h : f.down≤g.up
  · have he : g.up=f.down+(g.up-f.down) := by omega
    have hu : f.up+g.up-f.down=f.up+(g.up-f.down) := by omega
    have hp : (2:Int)^g.up=2^f.down*2^(g.up-f.down) := by
      exact (congrArg (fun n : Nat => (2:Int)^n) he).trans (Int.pow_add _ _ _)
    simp only [comp,if_pos h,eval,hu,Int.pow_add,hp]
    rw [show 2^f.down*2^(g.up-f.down)*((x+g.shift)/2^g.down)+g.offset+f.shift =
      (g.offset+f.shift)+2^f.down*(2^(g.up-f.down)*((x+g.shift)/2^g.down)) by
        rw [Int.mul_assoc]; omega]
    rw [floor_shift _ _ _ (pow_pos _),Int.mul_add,← Int.mul_assoc]
    omega
  · have he : f.down=g.up+(f.down-g.up) := by omega
    have hd : g.down+f.down-g.up=g.down+(f.down-g.up) := by omega
    have hp : (2:Int)^f.down=2^g.up*2^(f.down-g.up) := by
      exact (congrArg (fun n : Nat => (2:Int)^n) he).trans (Int.pow_add _ _ _)
    simp only [comp,if_neg h,eval,hd,Int.pow_add,hp]
    rw [show 2^g.up*((x+g.shift)/2^g.down)+g.offset+f.shift =
      2^g.up*((x+g.shift)/2^g.down)+(g.offset+f.shift) by omega]
    rw [floor_cancel_left _ _ _ _ (pow_pos _) (pow_pos _)]
    rw [Int.ediv_mul_of_nonneg (Int.le_of_lt (pow_pos g.down))]
    rw [show x+(g.shift+2^g.down*((g.offset+f.shift)/2^g.up))=
      (x+g.shift)+2^g.down*((g.offset+f.shift)/2^g.up) by omega]
    rw [floor_shift _ _ _ (pow_pos _)]

/-- Greatest input satisfying the threshold, valid over all integers. -/
def Stair.maxInput (f : Stair) (available : Int) : Int :=
  2^f.down*((available-f.offset)/2^f.up+1)-1-f.shift

theorem Stair.eval_le_iff (f : Stair) (x available : Int) :
    f.eval x≤available ↔ x≤f.maxInput available := by
  unfold eval maxInput
  have hp := pow_pos f.up
  have hq := pow_pos f.down
  rw [show 2^f.up*((x+f.shift)/2^f.down)+f.offset≤available ↔
      ((x+f.shift)/2^f.down)*2^f.up≤available-f.offset by rw [Int.mul_comm]; omega]
  rw [← Int.le_ediv_iff_mul_le hp,Int.ediv_le_iff_le_mul hq]
  rw [Int.mul_add,Int.mul_comm ((available-f.offset)/2^f.up) _,Int.mul_one]
  omega

/-- At input values separated by one plateau, thresholds increase by
one jump. This also applies to the complete recovery program. -/
theorem Stair.eval_period (f : Stair) (x k : Int) :
    f.eval (x+2^f.down*k)=f.eval x+2^f.up*k := by
  unfold eval
  rw [show x+2^f.down*k+f.shift=x+f.shift+2^f.down*k by omega,
    floor_shift _ _ _ (pow_pos _),Int.mul_add]
  omega

theorem Stair.maxInput_period (f : Stair) (x k : Int) :
    f.maxInput (x+2^f.up*k)=f.maxInput x+2^f.down*k := by
  unfold maxInput
  rw [show x+2^f.up*k-f.offset=x-f.offset+2^f.up*k by omega,
    floor_shift _ _ _ (pow_pos _)]
  rw [show (x-f.offset)/2^f.up+k+1=(x-f.offset)/2^f.up+1+k by omega,
    Int.mul_add]
  omega

#print axioms Stair.eval_comp
#print axioms Stair.eval_le_iff
#print axioms Stair.eval_period
#print axioms Stair.maxInput_period

/-- Signed exponent of the dyadic scale; independent of offsets. -/
def Stair.slope (f : Stair) : Int := (f.up:Int)-(f.down:Int)

theorem Stair.slope_identity : identity.slope=0 := rfl

theorem Stair.slope_comp (f g : Stair) :
    (f.comp g).slope=f.slope+g.slope := by
  by_cases h : f.down≤g.up
  · simp [comp,h,slope]
    omega
  · simp [comp,h,slope]
    omega

/-- At every sufficiently high power-of-two input the maximal credit
is exactly a power of two plus one route-dependent additive constant. -/
theorem Stair.maxInput_pow (f : Stair) (w : Nat) (hw : f.up≤w) :
    f.maxInput (2^w)=f.maxInput 0+2^(w-f.up+f.down) := by
  have he : w=f.up+(w-f.up) := by omega
  have hp : (2:Int)^w=2^f.up*2^(w-f.up) :=
    (congrArg (fun n : Nat => (2:Int)^n) he).trans (Int.pow_add _ _ _)
  have H := f.maxInput_period 0 (2^(w-f.up))
  rw [Int.zero_add,← hp] at H
  rw [Int.pow_add,Int.mul_comm (2^(w-f.up)) _]
  exact H

theorem Stair.maxInput_zero_iff (f : Stair) :
    f.maxInput 0=0 ↔ f.eval 0≤0 ∧ 0<f.eval 1 := by
  rw [eval_le_iff]
  have H := f.eval_le_iff 1 0
  omega

/-- When no plateau survives, the threshold is affine on all integers. -/
theorem Stair.eval_affine (f : Stair) (h : f.down=0) (x : Int) :
    f.eval x=2^f.up*x+f.eval 0 := by
  simp [eval,h,Int.mul_add,Int.add_assoc]

/-- At the zero-plateau boundary a single positive target test is
equivalent to zero additive error, provided target one is positive. -/
theorem Stair.affine_zero_error_iff (f : Stair) (hd : f.down=0)
    (hp : 0<f.eval 1) :
    f.maxInput 0=0 ↔ f.eval 1≤2^f.up := by
  rw [maxInput_zero_iff]
  have H := f.eval_affine hd 1
  simp only [Int.mul_one] at H
  omega

#print axioms Stair.slope_comp
#print axioms Stair.maxInput_pow
#print axioms Stair.maxInput_zero_iff
#print axioms Stair.affine_zero_error_iff

/-- The right adjoint of composition reverses the order. -/
theorem Stair.maxInput_comp (f g : Stair) (x : Int) :
    (f.comp g).maxInput x=g.maxInput (f.maxInput x) := by
  apply Int.le_antisymm
  · rw [← g.eval_le_iff,← f.eval_le_iff,← eval_comp,eval_le_iff]
    omega
  · rw [← (f.comp g).eval_le_iff,eval_comp,f.eval_le_iff,g.eval_le_iff]
    omega

#print axioms Stair.maxInput_comp

end H013Dyadic
