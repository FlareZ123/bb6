import Std

namespace G16BoundedPeriods

/-- Signed value of the 2-adic weighted masses u-2 of a finite prefix
    followed by the constant grouped carry mass M. -/
def weight : List Nat → Nat → Int
  | [], M => 2 - (M : Int)
  | u::us, M => (u : Int) - 2 + 2 * weight us M

def parityValue : List Bool → Nat
  | [] => 0
  | e::es => (if e then 1 else 0) + 2 * parityValue es

/-- Finite exact grouped arithmetic path; the source parity is implicit in
    the doubled equation (the two constants differ by the odd number 5). -/
inductive Path : Int → List Nat → List Bool → Int → Prop
  | nil (x : Int) : Path x [] [] x
  | cons {x y z : Int} {u : Nat} {us : List Nat} {e : Bool} {es : List Bool}
      (h : 2*y = x+(u:Int)-2+5*(if e then 1 else 0))
      (ht : Path y us es z) : Path x (u::us) (e::es) z

theorem weight_trailing_constant (p : List Nat) (M : Nat) :
    weight (p ++ [M]) M = weight p M := by
  induction p with
  | nil => simp [weight]; omega
  | cons u us ih => simp [weight,ih]

/-- If the finite path ends at the lower constant-tail fixed point, the
    complete parity word is exactly the nonnegative integer -(x+W)/5. -/
theorem path_weight {x z : Int} {p : List Nat} {es : List Bool}
    (h : Path x p es z) (M : Nat) (hz : z=(M:Int)-2) :
    x+weight p M+5*(parityValue es : Int)=0 := by
  induction h with
  | nil x => simp [weight,parityValue]; omega
  | @cons x y z u us e es he ht ih =>
    have hh := ih hz
    cases e <;> simp [weight,parityValue] at * <;> omega

/-- Conversely the remaining nonnegative binary parity code halves exactly
    at each phase, with the low bit forced by the parity of x+u. -/
theorem code_step (x y W E : Int) (u : Nat) (e : Bool)
    (h : 2*y=x+(u:Int)-2+5*(if e then 1 else 0))
    (hc : x+(u:Int)-2+2*W+5*E=0) :
    (if e then 1 else 0)=E%2 ∧ y+W+5*(E/2)=0 := by
  cases e <;> simp at * <;> omega

theorem parityValue_zero (es : List Bool) (h : parityValue es=0) :
    ∀ e∈es, e=false := by
  induction es with
  | nil => simp
  | cons e es ih =>
    cases e <;> simp [parityValue] at h
    · intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|hz
      · rfl
      · exact ih (by omega) _ hz

/-- For a final overshoot at least 2M-5 the signed weighted mass has a
    simple lower-bound certificate depending on the earlier excess over 5. -/
def excess : List Nat → Int → Int
  | [], d => d
  | u::us, d => (u:Int)-5+2*excess us d

theorem overshoot_weight (pre : List Nat) (last M : Nat) :
    weight (pre++[last]) M = -3 + excess pre ((last:Int)+5-2*(M:Int)) := by
  induction pre with
  | nil => simp [weight,excess]; omega
  | cons u us ih => simp [weight,excess,ih]; omega

theorem excess_nonneg (pre : List Nat) (d : Int) (hd : 0≤d)
    (hm : ∀u∈pre, 5≤u) : 0≤excess pre d := by
  induction pre with
  | nil => simpa [excess] using hd
  | cons u us ih =>
    have hu := hm u (by simp)
    have ht := ih (fun v hv => hm v (by simp [hv]))
    simp [excess]
    omega

theorem excess_pos (u : Nat) (us : List Nat) (d : Int) (hd : 0≤d)
    (hu : 6≤u) (hm : ∀v∈us, 5≤v) : 1≤excess (u::us) d := by
  have ht := excess_nonneg us d hd hm
  simp [excess]
  omega

theorem overshoot_code_zero (pre : List Nat) (last M E : Nat)
    (hlast : 2*(M:Int)-5≤(last:Int)) (hm : ∀u∈pre,5≤u)
    (hc : weight (pre++[last]) M = -5*(E:Int)) : E=0 := by
  have h := overshoot_weight pre last M
  have h0 := excess_nonneg pre ((last:Int)+5-2*(M:Int)) (by omega) hm
  omega

/-- If the next virgin level passes every carry from the start, its first
    output must have mass at least 5 in a safe cascade. -/
theorem first_safe_even (u : Nat) (y : Int)
    (h : 2*y=(u:Int)-2) (hm : 5≤(u:Int)-y) : 8≤u := by omega

/-- The only possible grouped prefixes with a final overshoot that can be
    followed by another safe all-pass virgin response. The assumption on
    later masses follows from the original ordinary GoodSignal invariant:
    a mass-5 carry can occur only at the first active emission. -/
theorem overshoot_shape (pre : List Nat) (last M : Nat)
    (hlast : 2*(M:Int)-5≤(last:Int))
    (hfirst : ∀u us, pre=u::us → 8≤u ∧ ∀v∈us,6≤v)
    (hw : weight (pre++[last]) M=0) :
    (pre=[] ∧ (last:Int)=2*(M:Int)-2) ∨
    (pre=[8] ∧ (last:Int)=2*(M:Int)-5) := by
  have h := overshoot_weight pre last M
  rw [hw] at h
  cases pre with
  | nil => left; simp [excess] at h; exact ⟨rfl,by omega⟩
  | cons u us =>
    have hf := hfirst u us rfl
    cases us with
    | nil =>
      right
      simp [excess] at h
      have hu : u=8 := by omega
      exact ⟨by simp [hu],by omega⟩
    | cons v vs =>
      have hv := hf.2 v (by simp)
      have hvs : ∀w∈vs,5≤w := fun w hw => by
        have hh := hf.2 w (by simp [hw]); omega
      have hp := excess_pos v vs ((last:Int)+5-2*(M:Int)) (by omega) hv hvs
      simp only [excess] at h hp
      omega

/-- The exceptional two prefixes emit exactly constant M, or 5 followed
    by constant M, under their forced all-even response. -/
theorem exceptional_one (M : Nat) (_hM : 6≤M) :
    2*((M:Int)-2)=(2*(M:Int)-2)-2 ∧
    (2*(M:Int)-2)-((M:Int)-2)=(M:Int) := by omega

theorem exceptional_two (M : Nat) (_hM : 6≤M) :
    2*(3:Int)=8-2 ∧ (8:Int)-3=5 ∧
    2*((M:Int)-2)=3+(2*(M:Int)-5)-2 ∧
    3+(2*(M:Int)-5)-((M:Int)-2)=(M:Int) := by omega

/-- Pure constant input followed by a safe all-pass response requires
    M=2 mod 5. The first-overshoot exceptional shape is impossible. -/
theorem constant_first_exception (M n : Nat) (hM : 6≤M)
    (hmod : M%5=2) (hn : 1≤n)
    (h : (n:Int)*(M:Int)-((M:Int)-2)=2*(M:Int)-2) : False := by
  have hm : 7≤M := by omega
  by_cases hn2 : n≤2
  · have hh : n=1 ∨ n=2 := by omega
    rcases hh with rfl|rfl <;> simp at h <;> omega
  · have hmul : 3*M≤n*M := Nat.mul_le_mul_right M (by omega)
    have hmul' : (3:Int)*(M:Int)≤(n:Int)*(M:Int) := by exact_mod_cast hmul
    omega

/-- The second exceptional shape would require the first group to have
    mass 8. If at least two inputs were consumed, conservation and the
    all-pass tail state cap rule this out. If exactly one was consumed,
    the first doubled equation forces M=14, contradicting M=2 mod 5. -/
theorem constant_second_exception (M n : Nat) (y : Int)
    (hM : 6≤M) (hmod : M%5=2) (hn : 1≤n)
    (hy : y≤(M:Int)-2) (h : (n:Int)*(M:Int)-y=8)
    (hstep : n=1 → 2*y=(M:Int)-2) : False := by
  have hm : 7≤M := by omega
  by_cases h1 : n=1
  · have hh := hstep h1
    subst n
    simp at h
    omega
  · have hmul : 2*M≤n*M := Nat.mul_le_mul_right M (by omega)
    have hmul' : (2:Int)*(M:Int)≤(n:Int)*(M:Int) := by exact_mod_cast hmul
    omega

/-- For input 5 followed by constant M, the all-pass code requires
    M=1 mod 5; neither exceptional output shape can occur. -/
theorem five_first_exception (M n : Nat) (hM : 6≤M)
    (hmod : M%5=1) (hn : 1≤n)
    (h : 5+(n:Int)*(M:Int)-((M:Int)-2)=2*(M:Int)-2) : False := by
  by_cases hsmall : M=6
  · subst M; change 5+(n:Int)*6-(6-2)=2*6-2 at h; omega
  · have hm : 11≤M := by omega
    by_cases hn2 : n≤2
    · have hh : n=1 ∨ n=2 := by omega
      rcases hh with rfl|rfl <;> simp at h <;> omega
    · have hmul : 3*M≤n*M := Nat.mul_le_mul_right M (by omega)
      have hmul' : (3:Int)*(M:Int)≤(n:Int)*(M:Int) := by exact_mod_cast hmul
      omega

theorem five_second_exception (M n : Nat) (y : Int)
    (hM : 6≤M) (hmod : M%5=1) (hn : 1≤n)
    (hy : y≤(M:Int)-2) (h : 5+(n:Int)*(M:Int)-y=8)
    (hstep : n=1 → 2*y=(M:Int)+2) : False := by
  by_cases h1 : n=1
  · have hh := hstep h1
    subst n
    simp at h
    omega
  · have hmul : 2*M≤n*M := Nat.mul_le_mul_right M (by omega)
    have hmul' : (2:Int)*(M:Int)≤(n:Int)*(M:Int) := by exact_mod_cast hmul
    omega

#print axioms path_weight
#print axioms code_step
#print axioms parityValue_zero
#print axioms overshoot_code_zero
#print axioms overshoot_shape
#print axioms first_safe_even
#print axioms constant_first_exception
#print axioms constant_second_exception
#print axioms five_first_exception
#print axioms five_second_exception

end G16BoundedPeriods
