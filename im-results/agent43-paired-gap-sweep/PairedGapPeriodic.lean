import PairedGapDrift
set_option autoImplicit false
namespace BB6.Agent43.PairedGapSweep
open Q

/-- Counted version of Scan, retaining exact primitive time. -/
def ScanN (v : Variant) (q : Q) (U P : List Bool) (n : Nat) (p : Q) (Z : List Bool) : Prop :=
  ∀ R : List Bool, run v n (rc q U (P ++ R)) = some (rc p Z R)

theorem ScanN.cat (v : Variant) {q p t : Q} {U P Z S V : List Bool} {n m : Nat}
    (h₁ : ScanN v q U P n p Z) (h₂ : ScanN v p Z S m t V) :
    ScanN v q U (P ++ S) (n+m) t V := by
  intro R
  simpa only [List.append_assoc] using chain v (h₁ (S ++ R)) (h₂ R)

theorem sepCost_shift (gs : List Nat) (b c : Nat) :
    sepCost gs (b+c) = sepCost gs b+4*c := by
  induction gs with
  | nil => simp [sepCost]; omega
  | cons g gs ih => simp only [sepCost, ih]; omega

theorem nscan_A0 (v : Variant) (U : List Bool) :
    ScanN v A U [false] 1 B (true::U) := by intro R; rfl

theorem nscan_A1 (v : Variant) (U : List Bool) :
    ScanN v A U [true] 1 C (false::U) := by intro R; rfl

theorem nscan_C0 (v : Variant) (U : List Bool) :
    ScanN v C U [false] 1 A (true::U) := by intro R; rfl

theorem nscan_B0 (v : Variant) (a : Nat) (gs : List Nat) (b : Nat) :
    ScanN v B (gapWord a gs (b+1)) [false] (4*(a+1)+sepCost gs b)
      C (sepWord (a+3) gs b) :=
  sep_right_exit v gs (a+1) b

theorem nscan_C1 (v : Variant) (a : Nat) (gs : List Nat) (b : Nat) :
    ScanN v C (sepWord a gs (b+1)) [true] (4*a+sepCost gs b+2)
      A (gapWord (a+2) gs b) :=
  exit_C_from_BC v (sep_right_exit v gs a b)

theorem nscan_X_A (v : Variant) (a : Nat) (gs : List Nat) (b : Nat) :
    ScanN v A (gapWord a gs b) x 4 B (gapWord (a+1) gs b) := by
  intro R
  rfl

theorem nscan_X_B (v : Variant) (a : Nat) (gs : List Nat) (b : Nat) :
    ScanN v B (gapWord a gs (b+2)) x (8*a+22+2*sepCost gs b)
      A (gapWord (a+5) gs b) := by
  have h := ScanN.cat v (nscan_B0 v a gs (b+1)) (nscan_C1 v (a+3) gs b)
  rw [sepCost_shift gs b 1] at h
  rw [show 4*(a+1)+(sepCost gs b+4*1)+(4*(a+3)+sepCost gs b+2)=
    8*a+22+2*sepCost gs b by omega] at h
  exact h

theorem nscan_J_A (v : Variant) (a : Nat) (gs : List Nat) (b : Nat) :
    ScanN v A (gapWord (a+2) gs (b+2)) jCont (8*a+65+2*sepCost gs b)
      A (gapWord 6 (a::gs) b) := by
  have h1 := nscan_A0 v (gapWord (a+2) gs (b+2))
  change ScanN v A (gapWord (a+2) gs (b+2)) [false] 1
    B (gapWord 0 (a::gs) (b+2)) at h1
  have h2 := nscan_B0 v 0 (a::gs) (b+1)
  have h3 := nscan_C1 v 3 (a::gs) b
  have h4 := nscan_A1 v (gapWord 5 (a::gs) b)
  have h5 := nscan_C0 v (false :: gapWord 5 (a::gs) b)
  have h := ScanN.cat v (ScanN.cat v (ScanN.cat v (ScanN.cat v h1 h2) h3) h4) h5
  simp only [sepCost, sepCost_shift gs b 1] at h
  rw [show 1+(4*(0+1)+(20+4*a+(sepCost gs b+4*1)))+
      (4*3+(20+4*a+sepCost gs b)+2)+1+1=8*a+65+2*sepCost gs b by omega] at h
  exact h

theorem nscan_J_B (v : Variant) (a : Nat) (gs : List Nat) (b : Nat) :
    ScanN v B (gapWord a gs (b+2)) jCont (8*a+29+2*sepCost gs b)
      B (gapWord 0 ((a+4)::gs) b) := by
  have h1 := nscan_B0 v a gs (b+1)
  have h2 := nscan_C0 v (sepWord (a+3) gs (b+1))
  have h3 := nscan_A1 v (gapWord (a+3) gs (b+1))
  change ScanN v A (gapWord (a+3) gs (b+1)) [true] 1 C (sepWord (a+4) gs (b+1)) at h3
  have h4 := nscan_C1 v (a+4) gs b
  have h5 := nscan_A0 v (gapWord (a+6) gs b)
  change ScanN v A (gapWord (a+6) gs b) [false] 1 B (gapWord 0 ((a+4)::gs) b) at h5
  have h := ScanN.cat v (ScanN.cat v (ScanN.cat v (ScanN.cat v h1 h2) h3) h4) h5
  simp only [sepCost_shift gs b 1] at h
  rw [show 4*(a+1)+(sepCost gs b+4*1)+1+1+
    (4*(a+4)+sepCost gs b+2)+1=8*a+29+2*sepCost gs b by omega] at h
  exact h

def periodicState (isA : Bool) : Q := if isA then A else B
def periodicHead (isA : Bool) : Nat := if isA then 5 else 7
def periodicPair (isA : Bool) : List Nat := if isA then [11,3] else [3,11]
abbrev periodInput : List Bool := (jCont ++ x) ++ (jCont ++ x)

/-- A pair of J-X continuations restores both state and first gap. It
    inserts two gaps and consumes six terminal X's. -/
theorem nscan_period (v : Variant) (isA : Bool) (gs : List Nat) (b : Nat) :
    ScanN v (periodicState isA) (gapWord (periodicHead isA) gs (b+6)) periodInput
      (504+6*sepCost gs b) (periodicState isA)
      (gapWord (periodicHead isA) (periodicPair isA ++ gs) b) := by
  cases isA with
  | true =>
    have h1 := nscan_J_A v 3 gs (b+4)
    have h2 := nscan_X_A v 6 (3::gs) (b+4)
    have h3 := nscan_J_B v 7 (3::gs) (b+2)
    have h4 := nscan_X_B v 0 (11::3::gs) b
    have h := ScanN.cat v (ScanN.cat v h1 h2) (ScanN.cat v h3 h4)
    simp only [sepCost,sepCost_shift gs b 4,sepCost_shift gs b 2] at h
    change ScanN v A (gapWord 5 gs (b+6)) periodInput (504+6*sepCost gs b) A
      (gapWord 5 (11::3::gs) b)
    rw [show (8*3+65+2*(sepCost gs b+4*4))+4+
      ((8*7+29+2*(20+4*3+(sepCost gs b+4*2)))+
      (8*0+22+2*(20+4*11+(20+4*3+sepCost gs b))))=
      504+6*sepCost gs b by omega] at h
    exact h
  | false =>
    have h1 := nscan_J_B v 7 gs (b+4)
    have h2 := nscan_X_B v 0 (11::gs) (b+2)
    have h3 := nscan_J_A v 3 (11::gs) b
    have h4 := nscan_X_A v 6 (3::11::gs) b
    have h := ScanN.cat v (ScanN.cat v h1 h2) (ScanN.cat v h3 h4)
    simp only [sepCost,sepCost_shift gs b 4,sepCost_shift gs b 2] at h
    change ScanN v B (gapWord 7 gs (b+6)) periodInput (504+6*sepCost gs b) B
      (gapWord 7 (3::11::gs) b)
    rw [show (8*7+29+2*(sepCost gs b+4*4))+
      (8*0+22+2*(20+4*11+(sepCost gs b+4*2)))+
      ((8*3+65+2*(20+4*11+sepCost gs b))+4)=
      504+6*sepCost gs b by omega] at h
    exact h

def repeatPeriod : Nat → List Bool
  | 0 => []
  | k+1 => repeatPeriod k ++ periodInput

def periodGaps (isA : Bool) : Nat → List Nat
  | 0 => []
  | k+1 => periodicPair isA ++ periodGaps isA k

def periodTri : Nat → Nat
  | 0 => 0
  | k+1 => periodTri k + k

theorem sepCost_periodGaps (isA : Bool) (k : Nat) (gs : List Nat) (b : Nat) :
    sepCost (periodGaps isA k ++ gs) b = sepCost gs b+96*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases isA <;> simp only [periodGaps,periodicPair,Bool.false_eq_true,ite_false,ite_true,
      List.append_assoc,List.cons_append,List.nil_append,sepCost] <;> omega

/-- Arbitrarily many periodic crossings, exact primitive count and
    exact preserved old interior list. The sufficient reserve is 6k. -/
theorem nscan_periodic (v : Variant) (isA : Bool) (k : Nat) (gs : List Nat) (b : Nat) :
    ScanN v (periodicState isA) (gapWord (periodicHead isA) gs (b+6*k))
      (repeatPeriod k) (k*(504+6*sepCost gs b)+720*periodTri k)
      (periodicState isA) (gapWord (periodicHead isA) (periodGaps isA k ++ gs) b) := by
  induction k generalizing b with
  | zero => intro R; simp [periodTri,periodGaps,repeatPeriod,iter]
  | succ k ih =>
    have h1 := ih (b+6)
    have h2 := nscan_period v isA (periodGaps isA k ++ gs) b
    have h := ScanN.cat v h1 h2
    rw [show b+6+6*k=b+6*(k+1) by omega] at h
    simp only [sepCost_shift gs b 6,sepCost_periodGaps] at h
    change ScanN v (periodicState isA) (gapWord (periodicHead isA) gs (b+6*(k+1)))
      (repeatPeriod k ++ periodInput)
      ((k+1)*(504+6*sepCost gs b)+720*(periodTri k+k))
      (periodicState isA)
      (gapWord (periodicHead isA) ((periodicPair isA ++ periodGaps isA k) ++ gs) b)
    rw [List.append_assoc]
    rw [show k*(504+6*(sepCost gs b+4*6))+720*periodTri k+
      (504+6*(sepCost gs b+96*k))=
      (k+1)*(504+6*sepCost gs b)+720*(periodTri k+k) by
        rw [show 504+6*(sepCost gs b+4*6)=504+6*sepCost gs b+144 by omega,
          Nat.mul_add, Nat.add_mul, Nat.one_mul,
          Nat.mul_add 720 (periodTri k) k]
        rw [Nat.mul_comm k 144]
        omega] at h
    exact h

#print axioms nscan_period
#print axioms nscan_periodic
end BB6.Agent43.PairedGapSweep
