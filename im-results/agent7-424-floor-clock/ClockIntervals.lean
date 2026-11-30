import FloorClock

/-! Exact indexing by disjoint terminal intervals, independently of the
number of raw machine steps. This also records the arithmetic inverse
of the floor recurrence. -/
set_option maxHeartbeats 0
namespace BB6.Agent7FloorClock

def orbit (z : Nat) : Nat → Nat
  | 0 => z
  | n+1 => orbit (znext z) n

def spent (z : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => w z + spent (znext z) n

def cut (z n : Nat) : Nat := spent z n + e (orbit z n)

theorem cut_zero (z : Nat) : cut z 0 = e z := rfl

theorem cut_succ (z n : Nat) : cut z (n+1) = w z + cut (znext z) n := by
  simp [cut,spent,orbit,Nat.add_assoc]

theorem cut_growth (z n : Nat) : cut z n < cut z (n+1) := by
  induction n generalizing z with
  | zero =>
    rw [cut_zero,cut_succ,cut_zero]
    simp only [w,e]
    omega
  | succ n ih =>
    rw [cut_succ,cut_succ]
    exact Nat.add_lt_add_left (ih (znext z)) _

theorem cut_ge (z n : Nat) : e z ≤ cut z n := by
  induction n with
  | zero => simp [cut_zero]
  | succ n ih => exact Nat.le_trans ih (Nat.le_of_lt (cut_growth z n))

theorem cut_unbounded (z n : Nat) : n ≤ cut z n := by
  induction n with
  | zero => omega
  | succ n ih => have h := cut_growth z n; omega

theorem znext_ge (z : Nat) (h : 6 ≤ z) : z+3 ≤ znext z := by
  simp only [znext]
  omega

theorem znext_inverse (z y : Nat) :
    znext z = y ↔ y%3 ≠ 2 ∧ z = (2*y+2)/3 := by
  simp only [znext]
  omega

theorem znext_injective (z y : Nat) (h : znext z = znext y) : z=y := by
  simp only [znext] at h
  omega

theorem endpoint_at (n fuel z B : Nat) (hz : 6 ≤ z)
    (hf : B ≤ fuel) (lo : cut z n ≤ B) (hi : B < cut z (n+1)) :
    endpoint fuel z B = terminal (orbit z n) (B-spent z n) := by
  induction n generalizing fuel z B with
  | zero =>
    rw [cut_succ,cut_zero] at hi
    have h : ¬ w z+e (znext z) ≤ B := by omega
    cases fuel <;> simp [endpoint,orbit,spent,h]
  | succ n ih =>
    rw [cut_succ] at lo hi
    have h0 := cut_ge (znext z) n
    have h : w z+e (znext z) ≤ B := by omega
    have h1 : 2 ≤ w z := by simp only [w,e]; omega
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hz' : 6 ≤ znext z := by have h' := znext_ge z hz; omega
      have hf' : B-w z ≤ fuel := by omega
      have lo' : cut (znext z) n ≤ B-w z := by omega
      have hi' : B-w z < cut (znext z) (n+1) := by omega
      rw [endpoint,if_pos h,ih fuel (znext z) (B-w z) hz' hf' lo' hi']
      simp only [orbit,spent]
      congr 1
      omega

theorem firstReturn_at (n d : Nat)
    (lo : cut 6 n ≤ d) (hi : d < cut 6 (n+1)) :
    firstReturn d = terminal (orbit 6 n) (d-spent 6 n) :=
  endpoint_at n d 6 d (by decide) (Nat.le_refl _) lo hi

theorem root_fourth : firstReturn 16170 = .a 2 0 (3*orbit 6 6456-15) := by
  decide

#print axioms cut_growth
#print axioms znext_inverse
#print axioms firstReturn_at
#print axioms root_fourth
end BB6.Agent7FloorClock
