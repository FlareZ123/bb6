import PairedGapStable
set_option autoImplicit false
namespace BB6.Agent43.PairedGapSweep
open Q

def WrapToken.leftSteps : WrapToken → Nat
  | .alt => 2
  | .cross => 5

def wrapLeftSteps : List WrapToken → Nat
  | [] => 0
  | t::ts => t.leftSteps+wrapLeftSteps ts

theorem wrap_launch_one (v : Variant) (t : WrapToken) (W R : List Bool) :
    run v t.leftSteps (lc B (t.left++W) R) =
      some (lc B W (t.right++R)) := by
  cases t <;> rfl

/-- All initial left wrapper moves are counted and expose the exact
    right continuation in inner-to-outer order. -/
theorem wrap_launch_all (v : Variant) (ts : List WrapToken) (W R : List Bool) :
    run v (wrapLeftSteps ts) (lc B (wrapWord W ts) R) =
      some (lc B W (tokenWord ts++R)) := by
  induction ts generalizing W R with
  | nil => rfl
  | cons t ts ih =>
    have h1 := ih (t.left++W) R
    have h2 := wrap_launch_one v t W (tokenWord ts++R)
    have h := chain v h1 h2
    simpa only [wrapWord,wrapLeftSteps,tokenWord,List.append_assoc,
      Nat.add_comm (wrapLeftSteps ts) t.leftSteps] using h

/-- Exact composition of the whole left launch, its inner exit and
    a single counted right-continuation certificate. -/
theorem wrap_complete (v : Variant) (ts : List WrapToken) (W U Z : List Bool)
    (n m : Nat) (p q : Q)
    (h : RightExit v B W n p U)
    (hs : ScanN v p U (tokenWord ts) m q Z) :
    RightExit v B (wrapWord W ts) (wrapLeftSteps ts+n+m) q Z := by
  intro R
  exact chain v (chain v (wrap_launch_all v ts W R) (h (tokenWord ts++R))) (hs R)

theorem tokenWord_append (ts us : List WrapToken) :
    tokenWord (ts++us) = tokenWord ts++tokenWord us := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [tokenWord,List.cons_append,ih,List.append_assoc]

theorem wrapLeftSteps_append (ts us : List WrapToken) :
    wrapLeftSteps (ts++us) = wrapLeftSteps ts+wrapLeftSteps us := by
  induction ts with
  | nil => simp [wrapLeftSteps]
  | cons t ts ih =>
    simp only [wrapLeftSteps,List.cons_append,ih,Nat.add_assoc]

def repeatTokens (ts : List WrapToken) : Nat → List WrapToken
  | 0 => []
  | k+1 => repeatTokens ts k++ts

theorem tokenWord_repeat (ts : List WrapToken) (k : Nat) :
    tokenWord (repeatTokens ts k) = repeatInput (tokenWord ts) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [repeatTokens,repeatInput,tokenWord_append,ih]

theorem wrapLeftSteps_repeat (ts : List WrapToken) (k : Nat) :
    wrapLeftSteps (repeatTokens ts k) = k*wrapLeftSteps ts := by
  induction k with
  | zero => simp [repeatTokens,wrapLeftSteps]
  | succ k ih =>
    simp only [repeatTokens,wrapLeftSteps_append,ih,Nat.succ_mul]

/-- A stable crossing motif is now a complete ordinary-time RightExit
    compressor, not just a right-scan accelerator. -/
theorem wrap_stable_repeat (v : Variant) (ts : List WrapToken) (s : Bool) (a : Nat)
    (ha : s=true → 2 ≤ a)
    (hs : (compileAffine s a ts).isA=s)
    (hf : (compileAffine s a ts).first=a)
    (k : Nat) (gs : List Nat) (b n : Nat) (W : List Bool)
    (h : RightExit v B W n (periodicState s)
      (gapWord a gs (b+k*(compileAffine s a ts).need))) :
    let p := compileAffine s a ts
    RightExit v B (wrapWord W (repeatTokens ts k))
      (k*wrapLeftSteps ts+n+
        (k*(p.coeff*sepCost gs b+p.bias)+
          p.coeff*(4*p.need+gapWeight p.inserted)*periodTri k))
      (periodicState s) (gapWord a (repeatInterior p.inserted k++gs) b) := by
  have hh := compiled_stable_repeat v ts s a ha hs hf k gs b
  rw [← tokenWord_repeat] at hh
  have hr := wrap_complete v (repeatTokens ts k) W _ _ n _ _ _ h hh
  rw [wrapLeftSteps_repeat] at hr
  exact hr

/-- Full exit for a crossing-containing motif with arbitrary initial
    head: use one doubled warm-up followed by k doubled repetitions. -/
theorem wrap_doubled_warmup (v : Variant) (ts : List WrapToken) (s : Bool) (a : Nat)
    (hc : WrapToken.cross ∈ ts) (ha : s=true → 2 ≤ a)
    (k : Nat) (gs : List Nat) (b n : Nat) (W : List Bool)
    (h : let p := compileAffine s a (ts++ts)
         let q := compileAffine s p.first (ts++ts)
         RightExit v B W n (periodicState s) (gapWord a gs (b+k*q.need+p.need))) :
    let p := compileAffine s a (ts++ts)
    let q := compileAffine s p.first (ts++ts)
    RightExit v B (wrapWord W ((ts++ts)++repeatTokens (ts++ts) k))
      (wrapLeftSteps (ts++ts)+k*wrapLeftSteps (ts++ts)+n+
        (p.coeff*sepCost gs (b+k*q.need)+p.bias+
          (k*(q.coeff*sepCost (p.inserted++gs) b+q.bias)+
           q.coeff*(4*q.need+gapWeight q.inserted)*periodTri k)))
      (periodicState s) (gapWord p.first (repeatInterior q.inserted k++(p.inserted++gs)) b) := by
  have hh := doubled_warmup v ts s a hc ha k gs b
  rw [← tokenWord_repeat,← tokenWord_append] at hh
  have hr := wrap_complete v ((ts++ts)++repeatTokens (ts++ts) k) W _ _ n _ _ _ h hh
  rw [wrapLeftSteps_append,wrapLeftSteps_repeat] at hr
  exact hr

def carryPairBias (s : Bool) : Nat := if s then 36 else 28

theorem carry_pair (c : Carry) :
    c.next.next = ⟨c.isA,c.m+4,c.cost+8*c.m+carryPairBias c.isA⟩ := by
  rcases c with ⟨s,m,n⟩
  cases s <;> simp only [Carry.next,carryPairBias,Bool.false_eq_true,ite_true,ite_false]
    <;> congr 1 <;> omega

/-- Closed even-index carry, with no recursive unfolding in the index. -/
theorem carry_even_closed (v : Variant) (k : Nat) :
    carry v (2*k) =
      ⟨(carry v 0).isA,(carry v 0).m+4*k,
        (carry v 0).cost+k*(8*(carry v 0).m+carryPairBias (carry v 0).isA)+
          32*periodTri k⟩ := by
  induction k with
  | zero => cases v <;> rfl
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega,carry,carry,ih,carry_pair]
    simp only [periodTri]
    congr 1
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add 32 (periodTri k) k]
    omega

/-- Odd-index carry is one explicit next operation on the closed even
    formula; this is also constant-size arithmetic in k. -/
theorem carry_odd_closed (v : Variant) (k : Nat) :
    carry v (2*k+1) =
      (⟨(carry v 0).isA,(carry v 0).m+4*k,
        (carry v 0).cost+k*(8*(carry v 0).m+carryPairBias (carry v 0).isA)+
          32*periodTri k⟩ : Carry).next := by
  rw [carry,carry_even_closed]

theorem periodTri_twice (k : Nat) : 2*periodTri k+k=k*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [periodTri]
    rw [Nat.add_mul,Nat.mul_add k k 1,Nat.mul_one,Nat.one_mul]
    omega

#print axioms wrap_complete
#print axioms wrap_stable_repeat
#print axioms wrap_doubled_warmup
#print axioms carry_even_closed
#print axioms carry_odd_closed
#print axioms periodTri_twice
end BB6.Agent43.PairedGapSweep
