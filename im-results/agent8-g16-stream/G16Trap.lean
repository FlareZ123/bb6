import Std

namespace G16Trap

/-- One odd active input after a block of passive bumps has equation
    2*next = current + d, where d = bumps + carry + 9. -/
inductive OddRun : List Nat → Nat → Nat → Prop where
  | nil (a : Nat) : OddRun [] a a
  | cons {d : Nat} {ds : List Nat} {a c b : Nat}
      (h : 2*c = a+d) (tail : OddRun ds c b) : OddRun (d::ds) a b

def weight : List Nat → Nat
  | [] => 0
  | d::ds => d+2*weight ds

theorem run_iff (ds : List Nat) (a b : Nat) :
    OddRun ds a b ↔ a+weight ds = 2^ds.length*b := by
  induction ds generalizing a b with
  | nil =>
    constructor
    · intro h; cases h; simp [weight]
    · intro h
      have hab : a=b := by simpa [weight] using h
      subst b; exact OddRun.nil a
  | cons d ds ih =>
    have hp : 2^(d::ds).length*b = 2*(2^ds.length*b) := by
      simp only [List.length_cons,Nat.pow_succ]
      rw [Nat.mul_comm (2^ds.length) 2,Nat.mul_assoc]
    rw [weight,hp]
    constructor
    · intro h
      cases h with
      | cons h₁ h₂ =>
        have h₃ := (ih _ _).mp h₂
        omega
    · intro h
      have he : 2*((a+d)/2) = a+d := by omega
      have htail : (a+d)/2+weight ds = 2^ds.length*b := by omega
      exact OddRun.cons he ((ih _ _).mpr htail)

theorem fixed_iff (ds : List Nat) (a : Nat) :
    OddRun ds a a ↔ weight ds = (2^ds.length-1)*a := by
  rw [run_iff]
  have hpos : 0 < 2^ds.length := Nat.pow_pos (by decide)
  have hpow : 2^ds.length = (2^ds.length-1)+1 := by omega
  have hm : 2^ds.length*a = (2^ds.length-1)*a + a := by
    calc
      2^ds.length*a = ((2^ds.length-1)+1)*a := congrArg (fun x : Nat => x*a) hpow
      _ = _ := by simp only [Nat.add_mul,Nat.one_mul]
  omega

theorem trap_iff_dvd (ds : List Nat) :
    (∃ a, OddRun ds a a) ↔ (2^ds.length-1) ∣ weight ds := by
  constructor
  · intro ⟨a,h⟩
    exact ⟨a,(fixed_iff ds a).mp h⟩
  · intro ⟨a,h⟩
    exact ⟨a,(fixed_iff ds a).mpr h⟩

theorem fixed_unique (ds : List Nat) (hn : ds ≠ []) (a b : Nat)
    (ha : OddRun ds a a) (hb : OddRun ds b b) : a=b := by
  have h₁ := (fixed_iff ds a).mp ha
  have h₂ := (fixed_iff ds b).mp hb
  have hpos : 0 < 2^ds.length-1 := by
    cases ds with
    | nil => contradiction
    | cons d ds =>
      simp only [List.length_cons,Nat.pow_succ]
      have hh : 0 < 2^ds.length := Nat.pow_pos (by decide)
      omega
  exact Nat.eq_of_mul_eq_mul_left hpos (h₁.symm.trans h₂)

/-- Exact all-odd period map is strictly order preserving on its domain. -/
theorem monotone (ds : List Nat) {a b c d : Nat}
    (h₁ : OddRun ds a b) (h₂ : OddRun ds c d) (h : a<c) : b<d := by
  have ha := (run_iff ds a b).mp h₁
  have hb := (run_iff ds c d).mp h₂
  by_cases hbd : b<d
  · exact hbd
  · have hle : d≤b := by omega
    have hm := Nat.mul_le_mul_left (2^ds.length) hle
    omega

#print axioms run_iff
#print axioms trap_iff_dvd
#print axioms fixed_unique
#print axioms monotone
end G16Trap

namespace G16Trap

/-- An all-odd infinite orbit of a nonempty repeating word must start at its fixed point. -/
theorem infinite_fixed (ds : List Nat) (hn : ds ≠ []) (x : Nat → Nat)
    (h : ∀ n, OddRun ds (x n) (x (n+1))) : OddRun ds (x 0) (x 0) := by
  have hd : 2 ≤ 2^ds.length := by
    cases ds with
    | nil => contradiction
    | cons d ds =>
      simp only [List.length_cons,Nat.pow_succ]
      have hh : 0 < 2^ds.length := Nat.pow_pos (by decide)
      omega
  have recurrence (n : Nat) := (run_iff ds _ _).mp (h n)
  have bound (n : Nat) : x n ≤ max (x 0) (weight ds) := by
    induction n with
    | zero => exact Nat.le_max_left ..
    | succ n ih =>
      have hm := Nat.mul_le_mul_right (x (n+1)) hd
      have hw := Nat.le_max_right (x 0) (weight ds)
      have hr := recurrence n
      omega
  by_cases he : x 0 = x 1
  · exact he.symm ▸ h 0
  · by_cases hl : x 0 < x 1
    · have inc (n : Nat) : x n < x (n+1) := by
        induction n with
        | zero => exact hl
        | succ n ih => exact monotone ds (h n) (h (n+1)) ih
      have lb (n : Nat) : n ≤ x n := by
        induction n with
        | zero => omega
        | succ n ih => have hi := inc n; omega
      have hb := bound (max (x 0) (weight ds)+1)
      have hh := lb (max (x 0) (weight ds)+1)
      omega
    · have dec (n : Nat) : x (n+1) < x n := by
        induction n with
        | zero => change x 1 < x 0; omega
        | succ n ih => exact monotone ds (h (n+1)) (h n) ih
      have lb (n : Nat) : n+x n ≤ x 0 := by
        induction n with
        | zero => omega
        | succ n ih => have hi := dec n; omega
      have hh := lb (x 0+1)
      omega

#print axioms infinite_fixed
end G16Trap

namespace G16Trap

/-- The signed distance from the rational fixed point, scaled by D-1,
    contracts by exactly D during every all-odd period. -/
theorem distance_contract (ds : List Nat) {a b : Nat} (h : OddRun ds a b) :
    (2^ds.length : Int) * ((2^ds.length - 1 : Int) * (b : Int) - (weight ds : Int)) =
      (2^ds.length - 1 : Int) * (a : Int) - (weight ds : Int) := by
  have hnat := (run_iff ds a b).mp h
  have hint : (a : Int) + (weight ds : Int) = (2^ds.length : Int) * (b : Int) := by
    exact_mod_cast hnat
  calc
    (2^ds.length : Int) * ((2^ds.length - 1 : Int) * (b : Int) - (weight ds : Int)) =
        ((2^ds.length : Int)-1) * ((2^ds.length : Int) * (b : Int)) - (2^ds.length : Int)*(weight ds : Int) := by
          rw [Int.mul_sub, Int.mul_left_comm (2^ds.length : Int)]
    _ = _ := by rw [← hint, Int.mul_add, Int.sub_mul, Int.one_mul, Int.sub_mul, Int.one_mul]; omega

/-- A finite all-odd trajectory of m periods forces a single power-of-two
    divisor of its initial signed fixed-point distance. -/
theorem finite_distance (ds : List Nat) (x : Nat → Nat) (m : Nat)
    (h : ∀ n, n < m → OddRun ds (x n) (x (n+1))) :
    (2^(ds.length*m) : Int) * ((2^ds.length-1 : Int)*(x m : Int)-(weight ds : Int)) =
      (2^ds.length-1 : Int)*(x 0 : Int)-(weight ds : Int) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := ih (fun n hn => h n (by omega))
    have h2 := distance_contract ds (h m (by omega))
    rw [Nat.mul_succ, Int.pow_add, Int.mul_assoc, h2, h1]

#print axioms distance_contract
#print axioms finite_distance
end G16Trap
