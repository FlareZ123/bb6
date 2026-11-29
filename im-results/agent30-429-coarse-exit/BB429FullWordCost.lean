import BB429OffsetThreeComplement

namespace BB429.DoubleResonance
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def fullIndexCost (r : Nat) : Int := 12*(r:Int)-6*((r%2:Nat):Int)

private theorem fullIndexCost_step (r : Nat) :
    firstCost r=4*fullIndexCost (r+1)-fullIndexCost r-4*weight r := by
  unfold firstCost fullIndexCost weight
  split <;> omega

/-- Telescoping cost of an all-one digit block, with arbitrary starting parity. -/
theorem full_firstSum (r n : Nat) :
    firstSum r (List.replicate n true)=fullIndexCost (r+n)*(4:Int)^n-
      fullIndexCost r-4*count r (List.replicate n true) := by
  induction n generalizing r with
  | zero => simp [firstSum,count]
  | succ n ih =>
    simp only [List.replicate_succ, firstSum, count, ite_true]
    rw [ih (r+1), Int.pow_succ]
    rw [show r+1+n=r+(n+1) by omega]
    have h := fullIndexCost_step r
    grind +ring

private theorem weight01 (r : Nat) : 1≤weight r ∧ weight r≤2 := by
  unfold weight; split <;> decide

/-- Number of missing weighted digits, independent of arbitrary high zero padding. -/
theorem full_count_gap (r n : Nat) (ds : List Bool) (hv : value ds<(4:Int)^n) :
    0≤count r (List.replicate n true)-count r ds ∧
    count r (List.replicate n true)-count r ds≤2*value (missingDigits n ds) := by
  induction n generalizing r ds with
  | zero =>
    have hc := count_of_value_lt_power ds r 0 hv
    simp [count,missingDigits,value]
    omega
  | succ n ih =>
    have hwt := weight01 r
    have hpow : 0<(4:Int)^n := Int.pow_pos (by decide)
    cases ds with
    | nil =>
      have hh := ih (r+1) [] (by simp [value]; omega)
      have hm := (value_range (missingDigits n [])).1
      simp [List.replicate_succ,count,missingDigits,value] at hh ⊢
      omega
    | cons b bs =>
      have ht : value bs<(4:Int)^n := by rw [Int.pow_succ] at hv; cases b <;> simp [value] at hv <;> omega
      have hh := ih (r+1) bs ht
      have hm := (value_range (missingDigits n bs)).1
      cases b <;> simp [List.replicate_succ,count,missingDigits,value] <;> omega

/-- Missing digit cost remains polynomial in the missing value, rather than
    exponential in the highest position of the original word. -/
theorem full_firstSum_gap (r n k : Nat) (ds : List Bool)
    (hv : value ds<(4:Int)^n) (hr : r+n≤k+1) :
    0≤firstSum r (List.replicate n true)-firstSum r ds ∧
    firstSum r (List.replicate n true)-firstSum r ds≤
      (60*(k:Int)+70+6*(n:Int))*value (missingDigits n ds) := by
  induction n generalizing r ds with
  | zero =>
    have hs := firstSum_significant_bound ds r 0 k hv (by omega)
    have hv0 := (value_range ds).1
    simp at hv
    simp [firstSum,missingDigits,value]
    have hz : value ds=0 := by omega
    rw [hz] at hs
    omega
  | succ n ih =>
    have hp : 0<(4:Int)^n := Int.pow_pos (by decide)
    have hrep : value (List.replicate n true)<(4:Int)^n := by
      simpa using (value_range (List.replicate n true)).2
    have hcount := count_of_value_lt_power (List.replicate n true) (r+1) n hrep
    have hlocal : 0≤firstCost r+12*count (r+1) (List.replicate n true) ∧
      firstCost r+12*count (r+1) (List.replicate n true)≤60*(k:Int)+70 := by
      unfold firstCost; split <;> omega
    cases ds with
    | nil =>
      have hh := ih (r+1) [] (by simp [value]; omega) (by omega)
      have hm := (value_range (missingDigits n [])).1
      simp [List.replicate_succ,firstSum,missingDigits,value] at hh ⊢
      constructor <;> grind +ring
    | cons b bs =>
      have ht : value bs<(4:Int)^n := by rw [Int.pow_succ] at hv; cases b <;> simp [value] at hv <;> omega
      have hh := ih (r+1) bs ht (by omega)
      have hc := full_count_gap (r+1) n bs ht
      have hm := (value_range (missingDigits n bs)).1
      cases b <;> simp [List.replicate_succ,firstSum,missingDigits,value] <;> constructor <;> grind +ring

/-- Full first-word coefficient with exact positive deficit R. -/
theorem firstQ_full_deficit (C : List Bool) (k : Nat) (hv : value C<(4:Int)^(k+1)) :
    let A : Int := 4^k
    let M := value (missingDigits (k+1) C)
    let R := (48*(k:Int)+24*weight k)*A-(count 0 C+firstSum 0 C)
    0≤R ∧ R≤6*((k:Int)+1)+(66*(k:Int)+78)*M := by
  dsimp only
  have hfull := full_firstSum 0 (k+1)
  have hindex : fullIndexCost (k+1)*4=48*(k:Int)+24*weight k := by
    unfold fullIndexCost weight; split <;> omega
  rw [Int.pow_succ] at hfull
  simp only [Nat.zero_add,show fullIndexCost 0=0 by decide] at hfull
  have hfull' : firstSum 0 (List.replicate (k+1) true)=
      (48*(k:Int)+24*weight k)*4^k-4*count 0 (List.replicate (k+1) true) := by
    calc
      _ = fullIndexCost (k+1)*(4^k*4)-0-4*count 0 (List.replicate (k+1) true) := hfull
      _ = _ := by rw [show fullIndexCost (k+1)*(4^k*4)= (fullIndexCost (k+1)*4)*4^k by grind +ring,hindex]; omega
  have hcnt := full_count_gap 0 (k+1) C hv
  have hsum := full_firstSum_gap 0 (k+1) k C hv (by omega)
  have hrep : value (List.replicate (k+1) true)<(4:Int)^(k+1) := by simpa using (value_range (List.replicate (k+1) true)).2
  have hbound := count_of_value_lt_power (List.replicate (k+1) true) 0 (k+1) hrep
  constructor <;> grind +ring

#print axioms full_firstSum
#print axioms full_count_gap
#print axioms full_firstSum_gap
#print axioms firstQ_full_deficit
end BB429.DoubleResonance
