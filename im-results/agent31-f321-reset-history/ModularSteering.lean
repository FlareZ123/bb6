import TerminalRay

open BB6.Agent2F321PeriodicGrowth
open BB6.Agent2F321TerminalRay

namespace BB6.Agent31F321ModularSteering

/-- A positive power of two is congruent to one modulo every positive odd modulus. -/
theorem coprime_two_of_odd {m : Nat} (hodd : m % 2 = 1) : Nat.Coprime m 2 := by
  unfold Nat.Coprime
  have hmpos : 0 < m := by omega
  have hpos : 0 < Nat.gcd m 2 := Nat.gcd_pos_of_pos_left 2 hmpos
  have hle : Nat.gcd m 2 ≤ 2 :=
    Nat.le_of_dvd (by decide : 0 < 2) (Nat.gcd_dvd_right m 2)
  have hne : Nat.gcd m 2 ≠ 2 := by
    intro hg
    have hdiv : 2 ∣ m := by
      rw [← hg]
      exact Nat.gcd_dvd_left m 2
    have hzero : m % 2 = 0 := Nat.mod_eq_zero_of_dvd hdiv
    omega
  omega

theorem dvd_pow_sub_one {m a n : Nat} (h : m ∣ a - 1) : m ∣ a ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hmul : m ∣ a ^ n * (a - 1) := by
        rcases h with ⟨q, hq⟩
        refine ⟨a ^ n * q, ?_⟩
        calc
          a ^ n * (a - 1) = a ^ n * (m * q) := by rw [hq]
          _ = m * (a ^ n * q) := by ac_rfl
      have hsum : a ^ (n + 1) - 1 = a ^ n * (a - 1) + (a ^ n - 1) := by
        rw [Nat.pow_succ, Nat.mul_sub_left_distrib]
        omega
      rw [hsum]
      exact Nat.dvd_add hmul ih

theorem period_from_duplicate {m i j : Nat} (hmpos : 0 < m)
    (hodd : m % 2 = 1) (hij : i < j)
    (hmod : 2 ^ i % m = 2 ^ j % m) :
    ∃ q : Nat, 2 ^ (j - i) = m * q + 1 := by
  let r := 2 ^ i % m
  have hrle : r ≤ 2 ^ i := by
    dsimp [r]
    exact Nat.mod_le _ _
  have hdivi : m ∣ 2 ^ i - r := by
    refine ⟨2 ^ i / m, ?_⟩
    have hrep : 2 ^ i / m * m + r = 2 ^ i := by
      simpa [r] using Nat.div_add_mod' (2 ^ i) m
    omega
  have hrj : r = 2 ^ j % m := by
    dsimp [r]
    exact hmod
  have hdivj : m ∣ 2 ^ j - r := by
    refine ⟨2 ^ j / m, ?_⟩
    have hrep : 2 ^ j / m * m + r = 2 ^ j := by
      rw [hrj]
      exact Nat.div_add_mod' (2 ^ j) m
    omega
  have hpowle : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 2 > 0) hij
  have hsuble : 2 ^ i - r ≤ 2 ^ j - r := Nat.sub_le_sub_right hpowle r
  have hdiff : m ∣ 2 ^ j - 2 ^ i := by
    have h := Nat.dvd_sub hdivj hdivi
    have heq : (2 ^ j - r) - (2 ^ i - r) = 2 ^ j - 2 ^ i := by omega
    rw [heq] at h
    exact h
  have hpow : 2 ^ j = 2 ^ i * 2 ^ (j - i) := by
    calc
      2 ^ j = 2 ^ (j - i) * 2 ^ i := (Nat.pow_sub_mul_pow 2 hij).symm
      _ = 2 ^ i * 2 ^ (j - i) := Nat.mul_comm _ _
  have hfactor : 2 ^ j - 2 ^ i = 2 ^ i * (2 ^ (j - i) - 1) := by
    rw [hpow, Nat.mul_sub_left_distrib]
    simp
  have hmul : m ∣ 2 ^ i * (2 ^ (j - i) - 1) := by
    rw [← hfactor]
    exact hdiff
  have hcop : Nat.Coprime m (2 ^ i) := (coprime_two_of_odd hodd).pow_right i
  have hdiv : m ∣ 2 ^ (j - i) - 1 := hcop.dvd_of_dvd_mul_left hmul
  rcases hdiv with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  omega

/-- Finite pigeonhole on the first m+1 powers, followed by cancellation of 2^i. -/
theorem odd_power_period (m : Nat) (hmpos : 0 < m) (hodd : m % 2 = 1) :
    ∃ r : Nat, 0 < r ∧ ∃ q : Nat, 2 ^ r = m * q + 1 := by
  by_contra h
  let xs := (List.range (m + 1)).map (fun i => 2 ^ i % m)
  have hno : ∀ i j : Nat, i < j → 2 ^ i % m ≠ 2 ^ j % m := by
    intro i j hij heq
    obtain ⟨q, hq⟩ := period_from_duplicate hmpos hodd hij heq
    exact h ⟨j - i, by omega, q, hq⟩
  have hnodup : xs.Nodup := by
    rw [List.nodup_iff_eq_of_getElem_eq]
    intro i j hi hj heq
    have hi' : i < m + 1 := by simpa [xs] using hi
    have hj' : j < m + 1 := by simpa [xs] using hj
    have hval : 2 ^ i % m = 2 ^ j % m := by simpa [xs] using heq
    by_contra hne
    have hlt : i < j ∨ j < i := by omega
    rcases hlt with hlt | hlt
    · exact (hno i j hlt hval).elim
    · exact (hno j i hlt hval.symm).elim
  have hsub : xs ⊆ List.range m := by
    intro a ha
    rcases List.mem_map.mp ha with ⟨i, hi, rfl⟩
    simp only [List.mem_range]
    exact Nat.mod_lt _ hmpos
  have hle : xs.length ≤ (List.range m).length :=
    hnodup.length_le_of_subset hsub
  have hlen : xs.length = m + 1 := by simp [xs]
  simp at hle
  omega


abbrev Pair := Int × Int

/-- Integer congruence expressed by an explicit quotient witness. -/
def ZCong (m : Nat) (a b : Int) : Prop :=
  ∃ q : Int, a - b = (m : Int) * q

def Cong (M m : Nat) (p q : Pair) : Prop :=
  ZCong M p.1 q.1 ∧ ZCong m p.2 q.2

theorem zCong_refl (m : Nat) (a : Int) : ZCong m a a := by
  exact ⟨0, by simp [ZCong]⟩

theorem zCong_trans {m : Nat} {a b c : Int}
    (hab : ZCong m a b) (hbc : ZCong m b c) : ZCong m a c := by
  rcases hab with ⟨q, hq⟩
  rcases hbc with ⟨r, hr⟩
  refine ⟨q + r, ?_⟩
  calc
    a - c = (a - b) + (b - c) := by omega
    _ = (m : Int) * q + (m : Int) * r := by rw [hq, hr]
    _ = (m : Int) * (q + r) := by rw [Int.mul_add]

theorem zCong_add {m : Nat} {a b c d : Int}
    (hab : ZCong m a b) (hcd : ZCong m c d) :
    ZCong m (a + c) (b + d) := by
  rcases hab with ⟨q, hq⟩
  rcases hcd with ⟨r, hr⟩
  refine ⟨q + r, ?_⟩
  calc
    (a + c) - (b + d) = (a - b) + (c - d) := by omega
    _ = (m : Int) * q + (m : Int) * r := by rw [hq, hr]
    _ = (m : Int) * (q + r) := by rw [Int.mul_add]

theorem zCong_add_const {m : Nat} {a b c : Int}
    (hab : ZCong m a b) : ZCong m (a + c) (b + c) := by
  rcases hab with ⟨q, hq⟩
  exact ⟨q, by rw [hq]; omega⟩

theorem zCong_scale {m : Nat} {a b c : Int}
    (hab : ZCong m a b) : ZCong m (c * a) (c * b) := by
  rcases hab with ⟨q, hq⟩
  refine ⟨c * q, ?_⟩
  calc
    c * a - c * b = c * (a - b) := by rw [Int.mul_sub]
    _ = c * ((m : Int) * q) := by rw [hq]
    _ = (m : Int) * (c * q) := by ac_rfl

theorem zCong_sub {m : Nat} {a b c d : Int}
    (hab : ZCong m a b) (hcd : ZCong m c d) :
    ZCong m (a - c) (b - d) := by
  rcases hab with ⟨q, hq⟩
  rcases hcd with ⟨r, hr⟩
  refine ⟨q - r, ?_⟩
  calc
    (a - c) - (b - d) = (a - b) - (c - d) := by omega
    _ = (m : Int) * q - (m : Int) * r := by rw [hq, hr]
    _ = (m : Int) * (q - r) := by rw [Int.mul_sub]

theorem zCong_cast {M m : Nat} (hmM : m ∣ M) {a b : Int}
    (hab : ZCong M a b) : ZCong m a b := by
  rcases hmM with ⟨d, hd⟩
  rcases hab with ⟨q, hq⟩
  refine ⟨(d : Int) * q, ?_⟩
  calc
    a - b = (M : Int) * q := hq
    _ = (m : Int) * ((d : Int) * q) := by
      rw [show (M : Int) = (m : Int) * (d : Int) by exact_mod_cast hd]
      ac_rfl

theorem cong_refl (M m : Nat) (p : Pair) : Cong M m p p :=
  ⟨zCong_refl M p.1, zCong_refl m p.2⟩

theorem cong_trans {M m : Nat} {p q r : Pair}
    (hpq : Cong M m p q) (hqr : Cong M m q r) : Cong M m p r :=
  ⟨zCong_trans hpq.1 hqr.1, zCong_trans hpq.2 hqr.2⟩

def hMap (p : Pair) : Pair := (p.1 + 1, 2 * p.2)
def fMap (p : Pair) : Pair := (p.1 + 6, 4 * p.2 - 3 * p.1 + 6)
def stepMap (z : HF) (p : Pair) : Pair := stepXY z p.1 p.2

theorem stepMap_preserves {M m : Nat} (hmM : m ∣ M) (z : HF)
    {p q : Pair} (hpq : Cong M m p q) :
    Cong M m (stepMap z p) (stepMap z q) := by
  cases z with
  | high =>
      exact ⟨zCong_add_const hpq.1 1, zCong_scale 2 hpq.2⟩
  | far =>
      have hx : ZCong m p.1 q.1 := zCong_cast hmM hpq.1
      have hv4 : ZCong m (4 * p.2) (4 * q.2) := zCong_scale 4 hpq.2
      have hx3 : ZCong m (3 * p.1) (3 * q.1) := zCong_scale 3 hx
      have hvsub : ZCong m (4 * p.2 - 3 * p.1) (4 * q.2 - 3 * q.1) :=
        zCong_sub hv4 hx3
      exact ⟨zCong_add_const hpq.1 6, zCong_add_const hvsub 6⟩

def runPair (w : List HF) (p : Pair) : Pair := runXY w p.1 p.2

theorem runPair_append (u w : List HF) (p : Pair) :
    runPair (u ++ w) p = runPair w (runPair u p) := by
  induction u with
  | nil => rfl
  | cons z u ih =>
      change runPair (u ++ w) (stepMap z p) =
        runPair w (runPair u (stepMap z p))
      exact ih

theorem runPair_preserves {M m : Nat} (hmM : m ∣ M) :
    ∀ (w : List HF) (p q : Pair), Cong M m p q →
      Cong M m (runPair w p) (runPair w q) := by
  intro w
  induction w with
  | nil =>
      intro p q hpq
      simpa [runPair, runXY] using hpq
  | cons z w ih =>
      intro p q hpq
      change Cong M m (runPair w (stepMap z p)) (runPair w (stepMap z q))
      exact ih (stepMap z p) (stepMap z q) (stepMap_preserves hmM z hpq)

def CongRun (M m : Nat) (w : List HF) (f : Pair → Pair) : Prop :=
  ∀ p, Cong M m (runPair w p) (f p)

theorem congrun_append {M m : Nat} (hmM : m ∣ M)
    {u w : List HF} {f g : Pair → Pair}
    (hu : CongRun M m u f) (hw : CongRun M m w g) :
    CongRun M m (u ++ w) (fun p => g (f p)) := by
  intro p
  rw [runPair_append]
  exact cong_trans (runPair_preserves hmM w p (f p) (hu p)) (hw (f p))

def repeatWord (w : List HF) : Nat → List HF
  | 0 => []
  | n + 1 => repeatWord w n ++ w

def iterMap (f : Pair → Pair) : Nat → Pair → Pair
  | 0 => id
  | n + 1 => fun p => f (iterMap f n p)

theorem congrun_repeat {M m : Nat} (hmM : m ∣ M)
    {w : List HF} {f : Pair → Pair}
    (hw : CongRun M m w f) :
    ∀ n, CongRun M m (repeatWord w n) (iterMap f n) := by
  intro n
  induction n with
  | zero =>
      intro p
      simpa [repeatWord, iterMap, runPair, runXY] using cong_refl M m p
  | succ n ih =>
      simpa [repeatWord, iterMap] using congrun_append hmM ih hw

theorem congrun_high {M m : Nat} : CongRun M m [.high] hMap := by
  intro p
  cases p with
  | mk x v =>
      change Cong M m (runPair [.high] (x, v)) (hMap (x, v))
      have heq : runPair [.high] (x, v) = hMap (x, v) := by rfl
      rw [heq]
      exact cong_refl M m (hMap (x, v))

theorem congrun_far {M m : Nat} : CongRun M m [.far] fMap := by
  intro p
  cases p with
  | mk x v =>
      change Cong M m (runPair [.far] (x, v)) (fMap (x, v))
      have heq : runPair [.far] (x, v) = fMap (x, v) := by rfl
      rw [heq]
      exact cong_refl M m (fMap (x, v))

theorem iter_h_formula (n : Nat) (p : Pair) :
    iterMap hMap n p = (p.1 + (n : Int), (2 : Int) ^ n * p.2) := by
  induction n with
  | zero =>
      cases p with
      | mk x v => simp [iterMap, hMap]
  | succ n ih =>
      cases p with
      | mk x v =>
          simp only [iterMap, ih, hMap]
          constructor
          · simp only [Int.natCast_succ]
            omega
          · rw [Int.pow_succ]
            ac_rfl

theorem iter_g_formula (n : Nat) (p : Pair) :
    iterMap (fun p => (p.1 + 4, p.2 - 3 * p.1 + 12)) n p =
      (p.1 + 4 * (n : Int),
        p.2 + 3 * (n : Int) * (-p.1 - 2 * (n : Int) + 6)) := by
  induction n with
  | zero =>
      cases p with
      | mk x v => simp [iterMap]
  | succ n ih =>
      cases p with
      | mk x v =>
          simp only [iterMap, ih]
          constructor
          · simp only [Int.natCast_succ]
            omega
          · simp only [Int.natCast_succ, Int.mul_add, Int.mul_sub, Int.add_mul, Int.sub_mul]
            omega

theorem iter_t_formula (n : Nat) (p : Pair) :
    iterMap (fun p => (p.1, p.2 - 3 * p.1 + 30)) n p =
      (p.1, p.2 + (n : Int) * (-3 * p.1 + 30)) := by
  induction n with
  | zero =>
      cases p with
      | mk x v => simp [iterMap]
  | succ n ih =>
      cases p with
      | mk x v =>
          simp only [iterMap, ih, Int.natCast_succ, Int.add_mul]
          constructor
          · rfl
          · omega

end BB6.Agent31F321ModularSteering

#print axioms BB6.Agent31F321ModularSteering.odd_power_period
