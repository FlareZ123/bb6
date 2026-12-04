import PairedGapPeriodic
import PairedGapReserve
set_option autoImplicit false
namespace BB6.Agent43.PairedGapSweep
open Q

def gapWeight : List Nat → Nat
  | [] => 0
  | g::gs => 20+4*g+gapWeight gs

theorem sepCost_append (gs hs : List Nat) (b : Nat) :
    sepCost (gs++hs) b = gapWeight gs+sepCost hs b := by
  induction gs with
  | nil => simp [gapWeight]
  | cons g gs ih => simp only [List.cons_append,sepCost,gapWeight,ih,Nat.add_assoc]

/-- A long-reserve block has cost affine in the preserved middle list's
    sepCost at its final tail. Its new interior is prepended verbatim. -/
structure AffinePlan where
  isA : Bool
  first : Nat
  inserted : List Nat
  need : Nat
  coeff : Nat
  bias : Nat
deriving Repr

def AffinePlan.realizes (v : Variant) (isA : Bool) (a : Nat) (W : List Bool)
    (p : AffinePlan) : Prop :=
  ∀ gs b, ScanN v (periodicState isA) (gapWord a gs (b+p.need)) W
    (p.coeff*sepCost gs b+p.bias) (periodicState p.isA)
    (gapWord p.first (p.inserted++gs) b)

def AffinePlan.comp (p q : AffinePlan) : AffinePlan :=
  ⟨q.isA,q.first,q.inserted++p.inserted,p.need+q.need,p.coeff+q.coeff,
    p.bias+q.bias+p.coeff*(4*q.need)+q.coeff*gapWeight p.inserted⟩

theorem AffinePlan.realizes_comp (v : Variant) {s : Bool} {a : Nat}
    {U V : List Bool} {p q : AffinePlan}
    (hp : p.realizes v s a U) (hq : q.realizes v p.isA p.first V) :
    (p.comp q).realizes v s a (U++V) := by
  intro gs b
  have h1 := hp gs (b+q.need)
  have h2 := hq (p.inserted++gs) b
  have h := ScanN.cat v h1 h2
  rw [sepCost_shift,sepCost_append,Nat.add_assoc] at h
  change ScanN v (periodicState s) (gapWord a gs (b+(p.need+q.need))) (U++V)
    ((p.coeff+q.coeff)*sepCost gs b+
      (p.bias+q.bias+p.coeff*(4*q.need)+q.coeff*gapWeight p.inserted))
    (periodicState q.isA) (gapWord q.first ((q.inserted++p.inserted)++gs) b)
  rw [show b+(p.need+q.need)=b+(q.need+p.need) by omega,List.append_assoc]
  rw [show p.coeff*(sepCost gs b+4*q.need)+p.bias+
    (q.coeff*(gapWeight p.inserted+sepCost gs b)+q.bias) =
    (p.coeff+q.coeff)*sepCost gs b+
      (p.bias+q.bias+p.coeff*(4*q.need)+q.coeff*gapWeight p.inserted) by
        simp only [Nat.mul_add,Nat.add_mul]
        ac_rfl] at h
  exact h

def tokenPlan (s : Bool) (a : Nat) (t : WrapToken) : AffinePlan :=
  match s,t with
  | true,.alt => ⟨false,a+1,[],0,0,4⟩
  | false,.alt => ⟨true,a+5,[],2,2,8*a+22⟩
  | true,.cross => ⟨true,6,[a-2],2,2,8*(a-2)+65⟩
  | false,.cross => ⟨false,0,[a+4],2,2,8*a+29⟩

theorem tokenPlan_correct (v : Variant) (s : Bool) (a : Nat) (t : WrapToken)
    (ha : s=true → 2 ≤ a) : (tokenPlan s a t).realizes v s a t.right := by
  intro gs b
  cases s with
  | true =>
    cases t with
    | alt =>
      simpa only [tokenPlan,WrapToken.right,periodicState,Bool.false_eq_true,ite_true,ite_false,List.nil_append,Nat.add_zero,Nat.zero_mul,Nat.zero_add] using nscan_X_A v a gs b
    | cross =>
      have h := nscan_J_A v (a-2) gs b
      rw [show a-2+2=a by have := ha rfl; omega] at h
      simpa only [tokenPlan,WrapToken.right,periodicState,ite_true,List.singleton_append,Nat.add_comm] using h
  | false =>
    cases t with
    | alt =>
      simpa only [tokenPlan,WrapToken.right,periodicState,Bool.false_eq_true,ite_true,ite_false,List.nil_append,Nat.add_comm] using nscan_X_B v a gs b
    | cross =>
      simpa only [tokenPlan,WrapToken.right,periodicState,Bool.false_eq_true,ite_false,List.singleton_append,Nat.add_comm] using nscan_J_B v a gs b

theorem tokenPlan_good (s : Bool) (a : Nat) (t : WrapToken) :
    (tokenPlan s a t).isA=true → 2 ≤ (tokenPlan s a t).first := by
  cases s <;> cases t <;> simp [tokenPlan]

def tokenWord : List WrapToken → List Bool
  | [] => []
  | t::ts => t.right++tokenWord ts

def compileAffine (s : Bool) (a : Nat) : List WrapToken → AffinePlan
  | [] => ⟨s,a,[],0,0,0⟩
  | t::ts =>
      let p := tokenPlan s a t
      p.comp (compileAffine p.isA p.first ts)

theorem compileAffine_correct (v : Variant) (ts : List WrapToken) (s : Bool) (a : Nat)
    (ha : s=true → 2 ≤ a) : (compileAffine s a ts).realizes v s a (tokenWord ts) := by
  induction ts generalizing s a with
  | nil =>
    intro gs b R
    simp [compileAffine,tokenWord,iter]
  | cons t ts ih =>
    exact AffinePlan.realizes_comp v (tokenPlan_correct v s a t ha)
      (ih _ _ (tokenPlan_good s a t))

def repeatInput (W : List Bool) : Nat → List Bool
  | 0 => []
  | k+1 => repeatInput W k++W

def repeatInterior (gs : List Nat) : Nat → List Nat
  | 0 => []
  | k+1 => gs++repeatInterior gs k

theorem gapWeight_append (gs hs : List Nat) :
    gapWeight (gs++hs) = gapWeight gs+gapWeight hs := by
  induction gs with
  | nil => simp [gapWeight]
  | cons g gs ih => simp only [gapWeight,List.cons_append,ih,Nat.add_assoc]

theorem gapWeight_repeat (gs : List Nat) (k : Nat) :
    gapWeight (repeatInterior gs k) = k*gapWeight gs := by
  induction k with
  | zero => simp [repeatInterior,gapWeight]
  | succ k ih =>
    simp only [repeatInterior,gapWeight_append,ih,Nat.succ_mul]
    omega

/-- A stable compiled long block can be applied an arbitrary number of
    times. Only its final reserve and affine plan are needed, not any
    materialized repetitions or interior tape cells. -/
theorem AffinePlan.repeat (v : Variant) (p : AffinePlan) (W : List Bool)
    (hp : p.realizes v p.isA p.first W) (k : Nat) (gs : List Nat) (b : Nat) :
    ScanN v (periodicState p.isA) (gapWord p.first gs (b+k*p.need))
      (repeatInput W k)
      (k*(p.coeff*sepCost gs b+p.bias) +
        p.coeff*(4*p.need+gapWeight p.inserted)*periodTri k)
      (periodicState p.isA) (gapWord p.first (repeatInterior p.inserted k++gs) b) := by
  induction k generalizing b with
  | zero => intro R; simp [periodTri,repeatInput,repeatInterior,iter]
  | succ k ih =>
    have h1 := ih (b+p.need)
    have h2 := hp (repeatInterior p.inserted k++gs) b
    have h := ScanN.cat v h1 h2
    rw [sepCost_shift,sepCost_append,gapWeight_repeat] at h
    rw [show b+p.need+k*p.need=b+(k+1)*p.need by rw [Nat.add_mul,Nat.one_mul]; omega] at h
    change ScanN v (periodicState p.isA) (gapWord p.first gs (b+(k+1)*p.need))
      (repeatInput W k++W)
      ((k+1)*(p.coeff*sepCost gs b+p.bias)+
        p.coeff*(4*p.need+gapWeight p.inserted)*(periodTri k+k))
      (periodicState p.isA)
      (gapWord p.first ((p.inserted++repeatInterior p.inserted k)++gs) b)
    rw [List.append_assoc]
    rw [show k*(p.coeff*(sepCost gs b+4*p.need)+p.bias)+
      p.coeff*(4*p.need+gapWeight p.inserted)*periodTri k+
      (p.coeff*(k*gapWeight p.inserted+sepCost gs b)+p.bias)=
      (k+1)*(p.coeff*sepCost gs b+p.bias)+
      p.coeff*(4*p.need+gapWeight p.inserted)*(periodTri k+k) by
        simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul]
        ac_rfl] at h
    exact h

theorem compiled_stable_repeat (v : Variant) (ts : List WrapToken) (s : Bool) (a : Nat)
    (ha : s=true → 2 ≤ a)
    (hs : (compileAffine s a ts).isA=s)
    (hf : (compileAffine s a ts).first=a)
    (k : Nat) (gs : List Nat) (b : Nat) :
    let p := compileAffine s a ts
    ScanN v (periodicState s) (gapWord a gs (b+k*p.need))
      (repeatInput (tokenWord ts) k)
      (k*(p.coeff*sepCost gs b+p.bias)+
        p.coeff*(4*p.need+gapWeight p.inserted)*periodTri k)
      (periodicState s) (gapWord a (repeatInterior p.inserted k++gs) b) := by
  have h := compileAffine_correct v ts s a ha
  have h' : (compileAffine s a ts).realizes v (compileAffine s a ts).isA
      (compileAffine s a ts).first (tokenWord ts) := by
    rwa [hs,hf]
  have hr := AffinePlan.repeat v _ _ h' k gs b
  rw [hs,hf] at hr
  exact hr

#print axioms compileAffine_correct
#print axioms AffinePlan.repeat
#print axioms compiled_stable_repeat
end BB6.Agent43.PairedGapSweep
