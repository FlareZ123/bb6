import Lean

namespace BB6.Agent27RootTreeBudgetArithmetic

theorem pow3_le_pow2 (k : Nat) : 3^k ≤ 2^(2*k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have he : 2*(k+1)=2*k+2 := by omega
    rw [Nat.pow_succ,he,Nat.pow_add]
    change 3^k*3 ≤ 2^(2*k)*4
    omega

theorem log_budget (x y k : Nat) (hy : 20<y) (hpow : y<3^k)
    (hx : 4*k≤x) : 2*(y.log2+1)≤x := by
  have hp := pow3_le_pow2 k
  have hl : y.log2<2*k := (Nat.log2_lt (by omega : y≠0)).mpr (by omega)
  omega

theorem pow3_growth (k : Nat) : 1000*(k+13)+1000 ≤ 3^(k+12) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have he : k+1+12=k+12+1 := by omega
    rw [he,Nat.pow_succ]
    omega

theorem pow3_room (k : Nat) (hk : 13≤k) : 1000*k+1000≤3^k := by
  have h := pow3_growth (k-13)
  have he : k-13+12+1=k := by omega
  have he' : k-13+13=k := by omega
  rw [he'] at h
  rw [←he,Nat.pow_succ]
  omega

theorem mass_upper (k u v x y : Nat) (hk : 13≤k)
    (hm : u+v<3^k) (hx : x≤max u v+3)
    (hy : y≤3*min u v+4*(k+1)+20) : x+y<3^(k+2) := by
  have hroom := pow3_room k hk
  rw [Nat.pow_add]
  change x+y<3^k*9
  rcases Nat.le_total u v with h|h
  · rw [Nat.max_eq_right h] at hx
    rw [Nat.min_eq_left h] at hy
    omega
  · rw [Nat.max_eq_left h] at hx
    rw [Nat.min_eq_right h] at hy
    omega

theorem min_room (k u v : Nat) (hk : 13≤k) (hm : u+v<3^k) :
    min u v+3<3^(k+1) := by
  have h := pow3_room k hk
  have hm' := Nat.min_le_left u v
  rw [Nat.pow_succ]
  omega

theorem terminal_room (n a d : Nat) (hn : 13≤n) (hMass : 2000*n+1994≤a+d)
    (h1 : a≤d+n+13) (h2 : d≤a+n+13) :
    20<d ∧ 4*(n+7)≤a := by omega

theorem penultimate_room (n x y : Nat) (hn : 13≤n) (hy : 1000*n+1001≤y)
    (hc : y≤16*x+24) : 20<y ∧ 4*(n+5)≤x := by omega

end BB6.Agent27RootTreeBudgetArithmetic
