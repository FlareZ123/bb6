import PairedGapAffine
set_option autoImplicit false
namespace BB6.Agent43.PairedGapSweep
open Q

def afterPhase (s : Bool) : List WrapToken → Bool
  | [] => s
  | .alt::ts => afterPhase (!s) ts
  | .cross::ts => afterPhase s ts

theorem afterPhase_not (s : Bool) (ts : List WrapToken) :
    afterPhase (!s) ts = !(afterPhase s ts) := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
    cases t with
    | alt => exact ih (!s)
    | cross => exact ih s

theorem afterPhase_append (s : Bool) (ts us : List WrapToken) :
    afterPhase s (ts++us) = afterPhase (afterPhase s ts) us := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih => cases t <;> simp only [List.cons_append,afterPhase,ih]

theorem afterPhase_twice (s : Bool) (ts : List WrapToken) :
    afterPhase s (ts++ts) = s := by
  rw [afterPhase_append]
  cases s with
  | true =>
    cases h : afterPhase true ts with
    | true => exact h
    | false =>
      have hn := afterPhase_not true ts
      rw [h] at hn
      exact hn
  | false =>
    cases h : afterPhase false ts with
    | false => exact h
    | true =>
      have hn := afterPhase_not false ts
      rw [h] at hn
      exact hn

theorem compileAffine_phase (s : Bool) (a : Nat) (ts : List WrapToken) :
    (compileAffine s a ts).isA = afterPhase s ts := by
  induction ts generalizing s a with
  | nil => rfl
  | cons t ts ih =>
    cases t <;> cases s <;> simp only [compileAffine,AffinePlan.comp,tokenPlan,ih,afterPhase] <;> rfl

/-- Every motif containing a crossing forgets its initial first-gap
    length after one pass. Its phase still follows alternation parity. -/
theorem compileAffine_head_forgets (s : Bool) (a b : Nat) (ts : List WrapToken)
    (hc : WrapToken.cross ∈ ts) :
    (compileAffine s a ts).first = (compileAffine s b ts).first := by
  induction ts generalizing s a b with
  | nil => simp at hc
  | cons t ts ih =>
    cases t with
    | cross => cases s <;> rfl
    | alt =>
      have h : WrapToken.cross ∈ ts := by simpa using hc
      cases s with
      | true => exact ih false (a+1) (b+1) h
      | false => exact ih true (a+5) (b+5) h

theorem compileAffine_good (s : Bool) (a : Nat) (ts : List WrapToken)
    (ha : s=true → 2 ≤ a) :
    (compileAffine s a ts).isA=true → 2 ≤ (compileAffine s a ts).first := by
  induction ts generalizing s a with
  | nil => exact ha
  | cons t ts ih =>
    exact ih _ _ (tokenPlan_good s a t)

theorem doubled_phase (s : Bool) (a : Nat) (ts : List WrapToken) :
    (compileAffine s a (ts++ts)).isA=s := by
  rw [compileAffine_phase,afterPhase_twice]

theorem doubled_head_stable (s : Bool) (a : Nat) (ts : List WrapToken)
    (hc : WrapToken.cross ∈ ts) :
    (compileAffine s (compileAffine s a (ts++ts)).first (ts++ts)).first =
      (compileAffine s a (ts++ts)).first := by
  exact compileAffine_head_forgets s _ _ (ts++ts) (List.mem_append_left _ hc)

/-- One doubled motif is a sufficient warm-up. All further doubled
    repetitions are stable for any crossing-containing motif, without
    a heuristic test or materialized copies of the motif. -/
theorem doubled_warmup (v : Variant) (ts : List WrapToken) (s : Bool) (a : Nat)
    (hc : WrapToken.cross ∈ ts) (ha : s=true → 2 ≤ a)
    (k : Nat) (gs : List Nat) (b : Nat) :
    let p := compileAffine s a (ts++ts)
    let q := compileAffine s p.first (ts++ts)
    ScanN v (periodicState s) (gapWord a gs (b+k*q.need+p.need))
      (tokenWord (ts++ts)++repeatInput (tokenWord (ts++ts)) k)
      (p.coeff*sepCost gs (b+k*q.need)+p.bias+
        (k*(q.coeff*sepCost (p.inserted++gs) b+q.bias)+
        q.coeff*(4*q.need+gapWeight q.inserted)*periodTri k))
      (periodicState s) (gapWord p.first (repeatInterior q.inserted k++(p.inserted++gs)) b) := by
  let p := compileAffine s a (ts++ts)
  let q := compileAffine s p.first (ts++ts)
  have hp : p.isA=s := doubled_phase s a ts
  have hgood : s=true → 2 ≤ p.first := by
    have h := compileAffine_good s a (ts++ts) ha
    rwa [hp] at h
  have h1 := compileAffine_correct v (ts++ts) s a ha gs (b+k*q.need)
  change ScanN v (periodicState s) (gapWord a gs (b+k*q.need+p.need))
    (tokenWord (ts++ts)) (p.coeff*sepCost gs (b+k*q.need)+p.bias)
    (periodicState p.isA) (gapWord p.first (p.inserted++gs) (b+k*q.need)) at h1
  rw [hp] at h1
  have h2 := compiled_stable_repeat v (ts++ts) s p.first hgood
    (doubled_phase s p.first ts) (doubled_head_stable s a ts hc)
    k (p.inserted++gs) b
  exact ScanN.cat v h1 h2

#print axioms compileAffine_head_forgets
#print axioms doubled_warmup
end BB6.Agent43.PairedGapSweep
