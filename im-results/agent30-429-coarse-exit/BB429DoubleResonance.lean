import Lean

namespace BB429.DoubleResonance

/-- Low-order digit first.  Leading zero padding is allowed. -/
def value : List Bool → Int
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 4 * value bs

def weight (r : Nat) : Int := if r % 2 = 0 then 1 else 2

def count (r : Nat) : List Bool → Int
  | [] => 0
  | b :: bs => (if b then weight r else 0) + count (r+1) bs

def firstCost (r : Nat) : Int := 36 * (r : Int) + (if r % 2 = 0 then 20 else 46)

def secondCost (r : Nat) : Int := 18 * (r : Int) + (if r % 2 = 0 then 21 else 45)

def base (r : Nat) : Int := 36 * (r : Int) - (if r % 2 = 0 then 0 else 6)

def firstSum (r : Nat) : List Bool → Int
  | [] => 0
  | b :: bs => (if b then firstCost r + 12 * count (r+1) bs else 0) + 4 * firstSum (r+1) bs

def secondSum (r : Nat) : List Bool → Int
  | [] => 0
  | b :: bs => (if b then secondCost r - 12 * count (r+1) bs else 0) + 4 * secondSum (r+1) bs

/-- First half: error and excess, processing high-order digits first.
    true is a complemented digit (the F,F block). -/
def firstFold (r : Nat) (ds : List Bool) (y E : Int) : Int × Int :=
  match ds with
  | [] => (y,E)
  | b :: bs =>
      let (v,e) := firstFold (r+1) bs y E
      (v + (if b then 18 else if r % 2 = 0 then 30 else 42),
       4*e + (if b then 6*(v + (if r % 2 = 0 then 1 else -19)) else 0))

/-- Second half: coordinate errors, processing high-order digits first.
    true is a non-F,F block. -/
def secondFold (r : Nat) (ds : List Bool) (z x : Int) : Int × Int :=
  match ds with
  | [] => (z,x)
  | b :: bs =>
      let (v,e) := secondFold (r+1) bs z x
      (v + 18 + (if b then 12*weight r else 0),
       4*e + (if b then -2*v + (if r % 2 = 0 then 6 else 54) else 0))

private theorem base_succ (r : Nat) :
    base (r+1) = base r + (if r % 2 = 0 then 30 else 42) := by
  unfold base
  split <;> split <;> omega

private theorem base_cost (r : Nat) :
    -base (r+1) + (if r % 2 = 0 then (1:Int) else -19) = -9 - firstCost r := by
  rw [base_succ]
  unfold base firstCost
  split <;> simp_all <;> omega

private theorem weight_diff (r : Nat) :
    (if r % 2 = 0 then (30:Int) else 42) - 18 = 12*weight r := by
  unfold weight
  split <;> simp

/-- Exact first-resonance error, independent of the padding length. -/
theorem firstFold_exact (r : Nat) (ds : List Bool) (G : Int) :
    firstFold r ds (G - base (r+ds.length)) 0 =
      (G - base r - 12*count r ds, 6*((G-9)*value ds - firstSum r ds)) := by
  induction ds generalizing r with
  | nil => simp [firstFold, count, value, firstSum]
  | cons b bs ih =>
    simp only [firstFold, List.length_cons]
    rw [show r+(bs.length+1) = r+1+bs.length by omega, ih]
    simp only [count, firstSum, value]
    have hb := base_succ r
    have hc := base_cost r
    have hw := weight_diff r
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> simp_all <;> grind +ring

/-- Exact second-resonance errors, independent of the padding length. -/
theorem secondFold_exact (r : Nat) (ds : List Bool) (G : Int) :
    secondFold r ds (G - 18*((r+ds.length : Nat):Int)) 0 =
      (G - 18*(r:Int) + 12*count r ds, -2*G*value ds + 2*secondSum r ds) := by
  induction ds generalizing r with
  | nil => simp [secondFold, count, value, secondSum]
  | cons b bs ih =>
    simp only [secondFold, List.length_cons]
    rw [show r+(bs.length+1) = r+1+bs.length by omega, ih]
    simp only [count, secondSum, value, secondCost]
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
      (try split) <;> simp_all <;> push_cast <;> grind +ring

/-- Midpoint quantities for the first resonance d = 18(1+12C). -/
theorem first_midpoint (ds : List Bool) (m c a Y : Int)
    (hc : c = 1 + 12*value ds)
    (ha : 3*a = (firstFold 0 ds (72*m+54*c+9-base ds.length) 0).1 + 45 +
      2*(firstFold 0 ds (72*m+54*c+9-base ds.length) 0).2)
    (hY : Y = (firstFold 0 ds (72*m+54*c+9-base ds.length) 0).1 + 33) :
    3*a = 72*c*m+54*c*c+54-12*(count 0 ds+firstSum 0 ds) ∧
    Y = 72*m+54*c+42-12*count 0 ds := by
  have h := firstFold_exact 0 ds (72*m+54*c+9)
  simp only [Nat.zero_add] at h
  rw [h] at ha hY
  simp [base] at ha hY
  constructor <;> grind +ring

/-- Eliminate the midpoint coefficient using the second Cantor resonance. -/
theorem double_resonance (C B : List Bool) (m c a Y : Int)
    (hc : c = 1+12*value C)
    (ha : 3*a = 72*c*m+54*c*c+54-12*(count 0 C+firstSum 0 C))
    (hY : Y = 72*m+54*c+42-12*count 0 C)
    (hB : a = 18+54*value B)
    (delta : Int)
    (hd : 6*delta = 2*(secondFold 0 B (Y+36*m+27-18*(B.length:Int)) 0).1 -
      3*(secondFold 0 B (Y+36*m+27-18*(B.length:Int)) 0).2-18) :
    27*value B = 12*c*m+9*c*c-2*(count 0 C+firstSum 0 C) ∧
    delta = (3*value B+1)*(36*m+18*c+23-4*count 0 C)+4*count 0 B-3-secondSum 0 B := by
  have h := secondFold_exact 0 B (Y+36*m+27)
  simp only [Nat.zero_add, Int.ofNat_zero, Int.mul_zero, Int.sub_zero] at h
  rw [h] at hd
  constructor <;> grind +ring

/-- Scale-free equation: the first and second words determine the third error. -/
theorem eliminate_scale (c m N Q B M P delta : Int)
    (hB : 27*B = 12*c*m+9*c*c-2*Q)
    (hd : delta = (3*B+1)*(36*m+18*c+23-4*N)+4*M-3-P) :
    c*(delta-72) = (3*B+1)*(81*B-9*c*c+6*Q+c*(23-4*N+4*M)) - 75*c - c*(P+12*M*B) := by
  rw [hd]
  have h := congrArg (fun v : Int => 3*v*(3*B+1)) hB
  grind +ring

private theorem value_mod_four (ds : List Bool) : value ds % 4 = if ds.headD false then 1 else 0 := by
  cases ds with
  | nil => simp [value]
  | cons b bs => cases b <;> simp [value] <;> omega

private theorem second_sum_mod_two (r : Nat) (ds : List Bool) :
    secondSum r ds % 2 = if ds.headD false then 1 else 0 := by
  cases ds with
  | nil => simp [secondSum]
  | cons b bs => cases b <;> simp [secondSum, secondCost] <;> (try split) <;> omega

/-- At the true-phase second-resonance endpoint the next deviation is
    a multiple of eight, rather than the initial 2 mod 4 deviation. -/
theorem second_deviation_mod_eight (bs : List Bool) (m c N delta : Int)
    (hc : c % 2 = 1)
    (hd : delta = (3*value (true::bs)+1)*(36*m+18*c+23-4*N)+
      4*count 0 (true::bs)-3-secondSum 0 (true::bs)) : delta % 8 = 0 := by
  have hv := value_mod_four bs
  have hp := second_sum_mod_two 1 bs
  simp [value, count, weight, secondSum, secondCost] at hd
  have hpar : (36*m+18*c+23-4*N)%2 = 1 := by omega
  have hm : (value bs)%2 = (secondSum 1 bs)%2 := by split at hv <;> split at hp <;> simp_all <;> omega
  have he : (3*value (true::bs)+1)%8 = (4+4*value bs)%8 := by simp [value]; omega
  have hq : (4+12*value bs)*(36*m+18*c+23-4*N)%8 = (4+4*value bs)%8 := by
    have h := Int.mul_emod (4+12*value bs) (36*m+18*c+23-4*N) 8
    have hh : (4+12*value bs)%8 = 0 ∨ (4+12*value bs)%8 = 4 := by omega
    rcases hh with hz | hz <;> rw [h,hz] <;> (try simp) <;> omega
  have hq' : ((4+12*value bs)*(36*m+18*c+23-4*N))%8 = (4+4*value bs)%8 := hq
  grind +ring

#print axioms firstFold_exact
#print axioms secondFold_exact
#print axioms first_midpoint
#print axioms double_resonance
#print axioms eliminate_scale
#print axioms second_deviation_mod_eight

end BB429.DoubleResonance
