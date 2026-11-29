import TerminalRay

open BB6.Agent2F321Periodic
open BB6.Agent2F321TerminalRay

namespace BB6.Agent31F321ModularSteering

/-- A positive power of two is congruent to one modulo every positive odd modulus. -/
theorem coprime_two_of_odd {m : Nat} (hodd : m % 2 = 1) : Nat.Coprime m 2 := by
  unfold Nat.Coprime
  have hmpos : 0 < m := by
    have hmne : m ≠ 0 := by
      intro h0
      simp [h0] at hodd
    omega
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

theorem dvd_pow_sub_one {m a : Nat} (h : m ∣ a - 1) (n : Nat) : m ∣ a ^ n - 1 := by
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
        cases a with
        | zero =>
            cases n with
            | zero => simp
            | succ n => simp
        | succ a =>
            have hA1 : 1 ≤ (Nat.succ a) ^ n := by
              have hA : 0 < (Nat.succ a) ^ n := Nat.pow_pos (by omega)
              omega
            simp only [Nat.pow_succ, Nat.succ_sub_one, Nat.mul_succ]
            have hAeq : (Nat.succ a) ^ n - 1 + 1 = (Nat.succ a) ^ n :=
              Nat.sub_add_cancel hA1
            have hcancel :
                (Nat.succ a) ^ n * a +
                    ((Nat.succ a) ^ n - 1) + 1 =
                  (Nat.succ a) ^ n * a + (Nat.succ a) ^ n := by
              calc
                _ = (Nat.succ a) ^ n * a +
                    ((Nat.succ a) ^ n - 1 + 1) := by omega
                _ = _ := by rw [hAeq]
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
    rw [Nat.mul_comm (2 ^ i / m) m] at hrep
    omega
  have hrj : r = 2 ^ j % m := by
    dsimp [r]
    exact hmod
  have hdivj : m ∣ 2 ^ j - r := by
    refine ⟨2 ^ j / m, ?_⟩
    have hrep : 2 ^ j / m * m + r = 2 ^ j := by
      rw [hrj]
      exact Nat.div_add_mod' (2 ^ j) m
    rw [Nat.mul_comm (2 ^ j / m) m] at hrep
    omega
  have hpowle : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt hij)
  have hsuble : 2 ^ i - r ≤ 2 ^ j - r := Nat.sub_le_sub_right hpowle r
  have hdiff : m ∣ 2 ^ j - 2 ^ i := by
    have h := Nat.dvd_sub hdivj hdivi
    have heq : (2 ^ j - r) - (2 ^ i - r) = 2 ^ j - 2 ^ i := by omega
    rw [heq] at h
    exact h
  have hpow : 2 ^ j = 2 ^ i * 2 ^ (j - i) := by
    calc
      2 ^ j = 2 ^ (j - i) * 2 ^ i := (Nat.pow_sub_mul_pow 2 (Nat.le_of_lt hij)).symm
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
  have hpos : 0 < 2 ^ (j - i) := Nat.pow_pos (by decide : 0 < 2)
  calc
    2 ^ (j - i) = (2 ^ (j - i) - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ (j - i))).symm
    _ = m * q + 1 := by rw [hq]

/-- Finite pigeonhole on the first m+1 powers, followed by cancellation of 2^i. -/
theorem odd_power_period (m : Nat) (hmpos : 0 < m) (hodd : m % 2 = 1) :
    ∃ r : Nat, 0 < r ∧ ∃ q : Nat, 2 ^ r = m * q + 1 := by
  apply Classical.byContradiction
  intro h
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
    by_cases hij : i < j
    · exact False.elim (hno i j hij hval)
    by_cases hji : j < i
    · exact False.elim (hno j i hji hval.symm)
    omega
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


abbrev HF := BB6.Agent2F321Periodic.HF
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

theorem zCong_add_const {m : Nat} {a b : Int}
    (hab : ZCong m a b) (c : Int) : ZCong m (a + c) (b + c) := by
  rcases hab with ⟨q, hq⟩
  exact ⟨q, by omega⟩

theorem zCong_scale {m : Nat} {a b : Int}
    (c : Int) (hab : ZCong m a b) : ZCong m (c * a) (c * b) := by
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

def runPair : List HF → Pair → Pair
  | [], p => p
  | z :: w, p => runPair w (stepMap z p)

theorem runPair_append (u w : List HF) (p : Pair) :
    runPair (u ++ w) p = runPair w (runPair u p) := by
  induction u generalizing p with
  | nil => rfl
  | cons z u ih =>
      simpa [runPair] using ih (stepMap z p)

theorem runPair_preserves {M m : Nat} (hmM : m ∣ M) :
    ∀ (w : List HF) (p q : Pair), Cong M m p q →
      Cong M m (runPair w p) (runPair w q) := by
  intro w
  induction w with
  | nil =>
      intro p q hpq
      simpa [runPair] using hpq
  | cons z w ih =>
      intro p q hpq
      simpa only [runPair] using ih (stepMap z p) (stepMap z q) (stepMap_preserves hmM z hpq)

def CongRun (M m : Nat) (w : List HF) (f : Pair → Pair) : Prop :=
  ∀ p, Cong M m (runPair w p) (f p)

theorem congrun_append {M m : Nat} (hmM : m ∣ M)
    {u w : List HF} {f g : Pair → Pair}
    (hu : CongRun M m u f) (hw : CongRun M m w g) :
    CongRun M m (u ++ w) (fun p => g (f p)) := by
  intro p
  rw [runPair_append]
  exact cong_trans (runPair_preserves hmM w (runPair u p) (f p) (hu p)) (hw (f p))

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

theorem congrun_high {M m : Nat} : CongRun M m [BB6.Agent2F321Periodic.HF.high] hMap := by
  intro p
  cases p with
  | mk x v =>
      change Cong M m (runPair [BB6.Agent2F321Periodic.HF.high] (x, v)) (hMap (x, v))
      have heq : runPair [BB6.Agent2F321Periodic.HF.high] (x, v) = hMap (x, v) := by rfl
      rw [heq]
      exact cong_refl M m (hMap (x, v))

theorem congrun_far {M m : Nat} : CongRun M m [BB6.Agent2F321Periodic.HF.far] fMap := by
  intro p
  cases p with
  | mk x v =>
      change Cong M m (runPair [BB6.Agent2F321Periodic.HF.far] (x, v)) (fMap (x, v))
      have heq : runPair [BB6.Agent2F321Periodic.HF.far] (x, v) = fMap (x, v) := by rfl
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
          apply Prod.ext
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
          apply Prod.ext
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
          apply Prod.ext
          · rfl
          · omega


def hInvMap (u : Int) (p : Pair) : Pair := (p.1 - 1, u * p.2)
def gMap (p : Pair) : Pair := (p.1 + 4, p.2 - 3 * p.1 + 12)
def gInvMap (p : Pair) : Pair := (p.1 - 4, p.2 + 3 * p.1 - 24)
def tMap (p : Pair) : Pair := (p.1, p.2 - 3 * p.1 + 30)
def tInv2Map (p : Pair) : Pair := (p.1, p.2 + 6 * p.1 - 60)
def uMap (p : Pair) : Pair := (p.1, p.2 + 6)

theorem dvd_pow_shift {m r M : Nat} (hr : 0 < r) (hM : 0 < M)
    (hbase : m ∣ 2 ^ r - 1) :
    m ∣ 2 ^ (M * r - 1) - 2 ^ (r - 1) := by
  have hMdecomp : M = (M - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ M)).symm
  have hexp : M * r - 1 = r * (M - 1) + (r - 1) := by
    calc
      M * r - 1 = ((M - 1) + 1) * r - 1 :=
        congrArg (fun n : Nat => n * r - 1) hMdecomp
      _ = (M - 1) * r + r - 1 := by rw [Nat.add_mul]; simp
      _ = (M - 1) * r + (r - 1) := by omega
      _ = r * (M - 1) + (r - 1) := by rw [Nat.mul_comm (M - 1) r]
  obtain ⟨q, hq⟩ := dvd_pow_sub_one hbase (M - 1)
  refine ⟨q * 2 ^ (r - 1), ?_⟩
  calc
    2 ^ (M * r - 1) - 2 ^ (r - 1)
        = 2 ^ (r * (M - 1) + (r - 1)) - 2 ^ (r - 1) := by rw [hexp]
    _ = 2 ^ (r * (M - 1)) * 2 ^ (r - 1) - 2 ^ (r - 1) := by rw [Nat.pow_add]
    _ = (2 ^ r) ^ (M - 1) * 2 ^ (r - 1) - 2 ^ (r - 1) := by rw [Nat.pow_mul]
    _ = ((2 ^ r) ^ (M - 1) - 1) * 2 ^ (r - 1) := by
      calc
        (2 ^ r) ^ (M - 1) * 2 ^ (r - 1) - 2 ^ (r - 1)
            = (2 ^ r) ^ (M - 1) * 2 ^ (r - 1) -
                1 * 2 ^ (r - 1) := by simp
        _ = ((2 ^ r) ^ (M - 1) - 1) * 2 ^ (r - 1) := by
              rw [← Nat.mul_sub_right_distrib]
    _ = (m * q) * 2 ^ (r - 1) := by rw [hq]
    _ = m * (q * 2 ^ (r - 1)) := by ac_rfl

theorem hcoef_from_period {m r q : Nat} (hr : 0 < r)
    (hq : 2 ^ r = m * q + 1) :
    ZCong m (2 * (2 : Int) ^ (r - 1)) 1 := by
  have hsub : r - 1 + 1 = r := Nat.sub_add_cancel (by omega : 1 ≤ r)
  have hNat : 2 * 2 ^ (r - 1) = 2 ^ r := by
    calc
      2 * 2 ^ (r - 1) = 2 ^ (r - 1) * 2 := Nat.mul_comm _ _
      _ = 2 ^ (r - 1 + 1) := (Nat.pow_succ 2 (r - 1)).symm
      _ = 2 ^ r := by rw [hsub]
  have hInt : (2 : Int) * (2 : Int) ^ (r - 1) = (2 : Int) ^ r := by
    exact_mod_cast hNat
  have hbase : 2 ^ r - 1 = m * q := by simpa [hq]
  have hbaseInt : (2 : Int) ^ r - 1 = (m : Int) * (q : Int) := by
    have hnat : 2 ^ r = m * q + 1 := by omega
    have hpowInt : (2 : Int) ^ r = (m : Int) * (q : Int) + 1 := by
      exact_mod_cast hnat
    calc
      (2 : Int) ^ r - 1 = ((m : Int) * (q : Int) + 1) - 1 := by rw [hpowInt]
      _ = (m : Int) * (q : Int) := by omega
  refine ⟨(q : Int), ?_⟩
  rw [hInt]
  exact hbaseInt

theorem hcoef_square {m : Nat} {u : Int}
    (hcoef : ZCong m (2 * u) 1) : ZCong m (4 * u * u) 1 := by
  have h1 : ZCong m ((2 * u) * (2 * u)) (2 * u) := by
    simpa using zCong_scale (2 * u) hcoef
  have h2 := zCong_trans h1 hcoef
  simpa [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using h2

theorem iter_h_to_inv {M m r : Nat} (hM : 0 < M) (hr : 0 < r)
    (hbase : m ∣ 2 ^ r - 1) (p : Pair) :
    Cong M m (iterMap hMap (M * r - 1) p)
      (hInvMap ((2 : Int) ^ (r - 1)) p) := by
  rw [iter_h_formula]
  rcases p with ⟨x, v⟩
  refine ⟨?_, ?_⟩
  · refine ⟨(r : Int), ?_⟩
    have hLpos : 0 < M * r := Nat.mul_pos hM hr
    have hL : ((M * r - 1 : Nat) : Int) + 1 = (M : Int) * (r : Int) := by
      norm_cast
      omega
    simp [hInvMap]
    omega
  · have hcoeffNat := dvd_pow_shift hr hM hbase
    rcases hcoeffNat with ⟨q, hq⟩
    have hexple : r - 1 ≤ M * r - 1 := by
      have hle : r ≤ M * r := by
        calc
          r = 1 * r := by simp
          _ ≤ M * r := Nat.mul_le_mul_right r (by omega : 1 ≤ M)
      exact Nat.sub_le_sub_right hle 1
    have hpowle : 2 ^ (r - 1) ≤ 2 ^ (M * r - 1) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) hexple
    have hqNat : 2 ^ (M * r - 1) = 2 ^ (r - 1) + m * q := by omega
    have hqInt : (2 : Int) ^ (M * r - 1) =
        (2 : Int) ^ (r - 1) + (m : Int) * (q : Int) := by
      exact_mod_cast hqNat
    refine ⟨(q : Int) * v, ?_⟩
    calc
      (2 : Int) ^ (M * r - 1) * v - (2 : Int) ^ (r - 1) * v
          = ((2 : Int) ^ (M * r - 1) - (2 : Int) ^ (r - 1)) * v := by
              rw [Int.sub_mul]
      _ = (m : Int) * ((q : Int) * v) := by
          have hdiff : (2 : Int) ^ (M * r - 1) - (2 : Int) ^ (r - 1) =
              (m : Int) * (q : Int) := by
            rw [hqInt]
            omega
          rw [hdiff]
          ac_rfl

theorem g_word_congr {M m : Nat} (u : Int)
    (hcoef2 : ZCong m (4 * u * u) 1) (p : Pair) :
    Cong M m (fMap (hInvMap u (hInvMap u p))) (gMap p) := by
  rcases p with ⟨x, v⟩
  have hmul : ZCong m (4 * u * u * v) v := by
    simpa [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using
      zCong_scale v hcoef2
  have hsum := zCong_add_const hmul (-3 * x + 12)
  have heq : fMap (hInvMap u (hInvMap u (x, v))) =
      (x + 4, 4 * u * u * v - 3 * x + 12) := by
    apply Prod.ext
    · simp [fMap, hInvMap]
      omega
    · simp [fMap, hInvMap, Int.mul_sub, Int.sub_sub, Int.mul_assoc]
      omega
  rw [heq]
  refine ⟨zCong_refl M (x + 4), ?_⟩
  dsimp [gMap]
  change ZCong m (4 * u * u * v - 3 * x + 12) (v - 3 * x + 12)
  simpa [Int.neg_mul, Int.sub_eq_add_neg, Int.add_assoc, Int.add_comm, Int.add_left_comm] using hsum

theorem iter_g_pred_congr {M m N : Nat} (hNM : N = M * m)
    (hNpos : 0 < N) (p : Pair) :
    Cong M m (iterMap gMap (N - 1) p) (gInvMap p) := by
  have hformula :
      iterMap gMap (N - 1) p =
        (p.1 + 4 * ((N - 1 : Nat) : Int),
          p.2 + 3 * ((N - 1 : Nat) : Int) *
            (-p.1 - 2 * ((N - 1 : Nat) : Int) + 6)) := by
    change iterMap (fun p : Pair => (p.1 + 4, p.2 - 3 * p.1 + 12))
        (N - 1) p =
          (p.1 + 4 * ((N - 1 : Nat) : Int),
            p.2 + 3 * ((N - 1 : Nat) : Int) *
              (-p.1 - 2 * ((N - 1 : Nat) : Int) + 6))
    exact iter_g_formula (N - 1) p
  rw [hformula]
  rcases p with ⟨x, v⟩
  have hNsub : ((N - 1 : Nat) : Int) = (N : Int) - 1 := by
    have hNsub' : ((N - 1 : Nat) : Int) + 1 = (N : Int) := by
      norm_cast
      omega
    omega
  have hNcast : (N : Int) = (M : Int) * (m : Int) := by
    exact_mod_cast hNM
  refine ⟨?_, ?_⟩
  · refine ⟨4 * (m : Int), ?_⟩
    rw [hNsub]
    calc
      (x + 4 * ((N : Int) - 1)) - (x - 4) = 4 * (N : Int) := by omega
      _ = (M : Int) * (4 * (m : Int)) := by
        rw [hNcast]
        ac_rfl
  · refine ⟨3 * (M : Int) * (-x - 2 * (N : Int) + 10), ?_⟩
    rw [hNsub]
    have hdiff :
        (v + 3 * ((N : Int) - 1) * (-x - 2 * ((N : Int) - 1) + 6)) -
          (v + 3 * x - 24) =
        3 * (N : Int) * (-x - 2 * (N : Int) + 10) := by
      simp only [Int.mul_add, Int.mul_sub, Int.add_mul, Int.sub_mul]
      omega
    calc
      (v + 3 * ((N : Int) - 1) * (-x - 2 * ((N : Int) - 1) + 6)) -
          (v + 3 * x - 24)
          = 3 * (N : Int) * (-x - 2 * (N : Int) + 10) := hdiff
      _ = (m : Int) * (3 * (M : Int) * (-x - 2 * (N : Int) + 10)) := by
          rw [hNcast]
          ac_rfl

theorem t_word_congr {M m : Nat} (u : Int)
    (hcoef : ZCong m (2 * u) 1) (p : Pair) :
    Cong M m (hMap (gMap (hInvMap u (gInvMap p)))) (tMap p) := by
  rcases p with ⟨x, v⟩
  let A : Int := v + 3 * x - 24
  let c : Int := -6 * x + 54
  have hmul : ZCong m (2 * u * A) A := by
    simpa [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using zCong_scale A hcoef
  have hsum := zCong_add_const hmul c
  have heq : hMap (gMap (hInvMap u (gInvMap (x, v)))) =
      (x, 2 * u * A + c) := by
    apply Prod.ext
    · simp [hMap, gMap, hInvMap, gInvMap]
      omega
    · simp [A, c, hMap, gMap, hInvMap, gInvMap,
        Int.mul_assoc, Int.mul_sub, Int.mul_add]
      omega
  have htarget : tMap (x, v) = (x, A + c) := by
    simp [A, c, tMap]
    omega
  rw [heq, htarget]
  exact ⟨zCong_refl M x, by simpa [A, c, Int.add_assoc] using hsum⟩

theorem iter_t_pred2_congr {M m : Nat} (hmpos : 0 < m) (p : Pair) :
    Cong M m (iterMap tMap (2 * m - 2) p) (tInv2Map p) := by
  have hformula :
      iterMap tMap (2 * m - 2) p =
        (p.1, p.2 + ((2 * m - 2 : Nat) : Int) * (-3 * p.1 + 30)) := by
    change iterMap (fun p : Pair => (p.1, p.2 - 3 * p.1 + 30))
      (2 * m - 2) p =
        (p.1, p.2 + ((2 * m - 2 : Nat) : Int) * (-3 * p.1 + 30))
    exact iter_t_formula (2 * m - 2) p
  rw [hformula]
  rcases p with ⟨x, v⟩
  have h2m : 2 ≤ 2 * m := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hmpos)
  have hsub : 2 * m - 2 + 2 = 2 * m := Nat.sub_add_cancel h2m
  have hcast : ((2 * m - 2 : Nat) : Int) = 2 * (m : Int) - 2 := by
    have hcast' : ((2 * m - 2 : Nat) : Int) + 2 = (2 * m : Nat) := by
      exact_mod_cast hsub
    omega
  refine ⟨zCong_refl M x, ?_⟩
  refine ⟨2 * (-3 * x + 30), ?_⟩
  rw [hcast]
  change (v + (2 * (m : Int) - 2) * (-3 * x + 30)) -
      (v + 6 * x - 60) = (m : Int) * (2 * (-3 * x + 30))
  have hA : 6 * x - 60 = -2 * (-3 * x + 30) := by omega
  calc
    (v + (2 * (m : Int) - 2) * (-3 * x + 30)) -
        (v + 6 * x - 60)
        = (2 * (m : Int) - 2) * (-3 * x + 30) - (6 * x - 60) := by omega
    _ = (2 * (m : Int) - 2) * (-3 * x + 30) + 2 * (-3 * x + 30) := by
          rw [hA]
          omega
    _ = (2 * (m : Int)) * (-3 * x + 30) := by
          rw [← Int.add_mul]
          congr 1
          omega
    _ = (m : Int) * (2 * (-3 * x + 30)) := by ac_rfl

theorem u_word_congr {M m : Nat} (u : Int)
    (hcoef : ZCong m (2 * u) 1) (p : Pair) :
    Cong M m (hMap (tMap (hInvMap u (tInv2Map p)))) (uMap p) := by
  rcases p with ⟨x, v⟩
  let A : Int := v + 6 * x - 60
  let c : Int := -6 * x + 66
  have hmul : ZCong m (2 * u * A) A := by
    simpa [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using zCong_scale A hcoef
  have hsum := zCong_add_const hmul c
  have heq : hMap (tMap (hInvMap u (tInv2Map (x, v)))) =
      (x, 2 * u * A + c) := by
    apply Prod.ext
    · simp [hMap, tMap, hInvMap, tInv2Map]
    · simp [A, c, hMap, tMap, hInvMap, tInv2Map,
        Int.mul_assoc, Int.mul_sub, Int.mul_add]
      omega
  have htarget : uMap (x, v) = (x, A + c) := by
    simp [A, c, uMap]
    omega
  rw [heq, htarget]
  exact ⟨zCong_refl M x, by simpa [A, c, Int.add_assoc] using hsum⟩

/-- A single positive H/F word realizes the pure vertical shift by six
uniformly on the entire mixed quotient. -/
theorem positive_vertical_shift_uniform (k m : Nat) (hodd : m % 2 = 1) :
    ∃ w : List HF, CongRun (2 ^ k * m) m w uMap := by
  have hmpos : 0 < m := by
    have hmne : m ≠ 0 := by
      intro h0
      simp [h0] at hodd
    omega
  let M : Nat := 2 ^ k * m
  have hMpos : 0 < M := by
    dsimp [M]
    exact Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) hmpos
  have hmM : m ∣ M := by
    refine ⟨2 ^ k, ?_⟩
    dsimp [M]
    ac_rfl
  obtain ⟨r, hrpos, q, hq⟩ := odd_power_period m hmpos hodd
  have hbase : m ∣ 2 ^ r - 1 := by
    refine ⟨q, ?_⟩
    simpa [hq]
  let L : Nat := M * r
  let N : Nat := M * m
  have hNpos : 0 < N := by dsimp [N]; exact Nat.mul_pos hMpos hmpos
  let u : Int := (2 : Int) ^ (r - 1)
  let wordH : List HF := repeatWord [BB6.Agent2F321Periodic.HF.high] (L - 1)
  let wordG : List HF := wordH ++ wordH ++ [BB6.Agent2F321Periodic.HF.far]
  let wordGinv : List HF := repeatWord wordG (N - 1)
  let wordT : List HF := wordGinv ++ wordH ++ wordG ++ [BB6.Agent2F321Periodic.HF.high]
  let wordTinv2 : List HF := repeatWord wordT (2 * m - 2)
  let wordU : List HF := wordTinv2 ++ wordH ++ wordT ++ [BB6.Agent2F321Periodic.HF.high]
  have hcoef : ZCong m (2 * u) 1 := by
    dsimp [u]
    exact hcoef_from_period hrpos hq
  have hcoef2 : ZCong m (4 * u * u) 1 := hcoef_square hcoef
  have hWordH : CongRun M m wordH (hInvMap u) := by
    have hrep := congrun_repeat hmM congrun_high (L - 1)
    intro p
    have h1 : Cong M m (runPair wordH p) (iterMap hMap (L - 1) p) := by
      simpa [wordH, L] using hrep p
    exact cong_trans h1 (iter_h_to_inv hMpos hrpos hbase p)
  have hWordG : CongRun M m wordG gMap := by
    have hHH := congrun_append hmM hWordH hWordH
    have hHHF := congrun_append hmM hHH congrun_far
    intro p
    have h1 : Cong M m (runPair wordG p)
        (fMap (hInvMap u (hInvMap u p))) := by
      simpa [wordG] using hHHF p
    exact cong_trans h1 (g_word_congr u hcoef2 p)
  have hWordGinv : CongRun M m wordGinv gInvMap := by
    have hrep := congrun_repeat hmM hWordG (N - 1)
    intro p
    have h1 : Cong M m (runPair wordGinv p) (iterMap gMap (N - 1) p) := by
      simpa [wordGinv, N] using hrep p
    exact cong_trans h1 (iter_g_pred_congr (M := M) (m := m) (N := N) rfl hNpos p)
  have hWordT : CongRun M m wordT tMap := by
    have h1 := congrun_append hmM hWordGinv hWordH
    have h2 := congrun_append hmM h1 hWordG
    have h3 := congrun_append hmM h2 congrun_high
    intro p
    have h4 : Cong M m (runPair wordT p)
        (hMap (gMap (hInvMap u (gInvMap p))) ) := by
      simpa [wordT] using h3 p
    exact cong_trans h4 (t_word_congr u hcoef p)
  have hWordTinv2 : CongRun M m wordTinv2 tInv2Map := by
    have hrep := congrun_repeat hmM hWordT (2 * m - 2)
    intro p
    have h1 : Cong M m (runPair wordTinv2 p)
        (iterMap tMap (2 * m - 2) p) := by
      simpa [wordTinv2] using hrep p
    exact cong_trans h1 (iter_t_pred2_congr hmpos p)
  have hWordU : CongRun M m wordU uMap := by
    have h1 := congrun_append hmM hWordTinv2 hWordH
    have h2 := congrun_append hmM h1 hWordT
    have h3 := congrun_append hmM h2 congrun_high
    intro p
    have h4 : Cong M m (runPair wordU p)
        (hMap (tMap (hInvMap u (tInv2Map p)))) := by
      simpa [wordU] using h3 p
    exact cong_trans h4 (u_word_congr u hcoef p)
  exact ⟨wordU, hWordU⟩

/-- Pointwise specialization of the uniform positive vertical shift. -/
theorem positive_vertical_shift (k m : Nat) (hodd : m % 2 = 1)
    (x v : Int) :
    ∃ w : List HF,
      Cong (2 ^ k * m) m (runPair w (x, v)) (x, v + 6) := by
  obtain ⟨w, hw⟩ := positive_vertical_shift_uniform k m hodd
  exact ⟨w, hw (x, v)⟩


/-- A single positive H/F word realizes any nonnegative multiple of six
as a uniform vertical translation on the mixed quotient. -/
theorem positive_vertical_shift_multiple_uniform (k m t : Nat)
    (hodd : m % 2 = 1) :
    ∃ w : List HF,
      CongRun (2 ^ k * m) m w
        (fun p => (p.1, p.2 + 6 * (t : Int))) := by
  induction t with
  | zero =>
      refine ⟨[], ?_⟩
      intro p
      rcases p with ⟨x, v⟩
      simp [runPair, Int.mul_zero]
      exact ⟨zCong_refl (2 ^ k * m) x, zCong_refl m v⟩
  | succ t ih =>
      obtain ⟨w, hw⟩ := ih
      obtain ⟨z, hz⟩ := positive_vertical_shift_uniform k m hodd
      have hmM : m ∣ 2 ^ k * m := by
        exact ⟨2 ^ k, Nat.mul_comm _ _⟩
      refine ⟨w ++ z, ?_⟩
      have hcomp := congrun_append hmM hw hz
      simpa [uMap, Int.natCast_succ, Int.mul_add, Int.add_assoc] using hcomp

/-- Pointwise specialization of the uniform multiple-shift theorem. -/
theorem positive_vertical_shift_multiple (k m t : Nat)
    (hodd : m % 2 = 1) (x v : Int) :
    ∃ w : List HF,
      Cong (2 ^ k * m) m (runPair w (x, v))
        (x, v + 6 * (t : Int)) := by
  obtain ⟨w, hw⟩ := positive_vertical_shift_multiple_uniform k m t hodd
  exact ⟨w, hw (x, v)⟩

end BB6.Agent31F321ModularSteering

#print axioms BB6.Agent31F321ModularSteering.odd_power_period
#print axioms BB6.Agent31F321ModularSteering.positive_vertical_shift_uniform
#print axioms BB6.Agent31F321ModularSteering.positive_vertical_shift_multiple_uniform
#print axioms BB6.Agent31F321ModularSteering.positive_vertical_shift
