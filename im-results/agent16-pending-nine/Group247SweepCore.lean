/- Clock extension for the pinned group-247 source, appended inside its namespace. -/
open BB6.Agent16.Group247Envelope
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def clockWeight : VarExpr → Nat
  | .const k => k+1
  | .varPlus _ k => k+1
private def clockWeights : List (Nat × VarExpr) → Nat
  | [] => 0
  | (c,e)::ts => c*clockWeight e + clockWeights ts
private theorem clockEvalVar {X : Nat} (vs : List Nat) (hv : ∀ i, getAt vs i ≤ X)
    (e : VarExpr) : evalVar vs e ≤ clockWeight e * (X+1) := by
  cases e with
  | const k =>
    simp only [evalVar, clockWeight,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega
  | varPlus i k =>
    simp only [evalVar, clockWeight,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    have := hv i
    omega
private theorem clockEvalTerms {X : Nat} (vs : List Nat) (hv : ∀ i, getAt vs i ≤ X)
    (ts : List (Nat × VarExpr)) : evalTerms vs ts ≤ clockWeights ts * (X+1) := by
  induction ts with
  | nil => simp [evalTerms,clockWeights]
  | cons p ps ih =>
    obtain ⟨c,e⟩ := p
    simp only [evalTerms,clockWeights,Nat.add_mul,Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left c (clockEvalVar vs hv e)) ih
private theorem clockZip {h : Nat} (hh : 3 ≤ h) (vs : List Nat) (shifts : List (Nat × Nat))
    (hv : ∀ i, getAt vs i ≤ tower h) (hs : shifts.all (fun p => decide (p.1 ≤ 3)) = true) :
    ∀ i, getAt (List.zipWith (fun v p => v+p.1-p.2) vs shifts) i ≤ tower (h+2) := by
  induction vs generalizing shifts with
  | nil => intro i; simp [List.zipWith,getAt]
  | cons v vs ih =>
    cases shifts with
    | nil => intro i; simp [List.zipWith,getAt]
    | cons p ps =>
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hs
      intro i
      cases i with
      | zero =>
        simp only [List.zipWith,getAt]
        exact tower_shift hh (hv 0) hs.1
      | succ i =>
        simp only [List.zipWith,getAt]
        exact ih ps (fun j => hv (j+1)) hs.2 i

private def ClockState
    (h : Nat) (w0 : List SymItem) (e cq : Nat) (cvars lbs : List Nat) : Prop :=
  ∃ q : Nat, ∃ vars : List Nat, ∃ n : Nat,
    runSim n U0 = .next (UU 0 (R11_C0 q ++ .b :: den vars w0)) ∧
    1000 ≤ q ∧ q % p3 e = cq ∧
    vars.length = cvars.length ∧
    lbs.length = cvars.length ∧
    (∀ i, i < cvars.length → getAt vars i % p3 e = getAt cvars i ∧ getAt lbs i ≤ getAt vars i) ∧
    q ≤ tower h ∧ (∀ i, getAt vars i ≤ tower h) ∧ n ≤ tower h

private theorem clockJ_bound {h : Nat} (vars : List Nat) (ts : List (Nat × VarExpr))
    (hv : ∀ i, getAt vars i ≤ tower h) (hw : clockWeights ts ≤ 16262) :
    evalTerms vars ts ≤ 16262*(tower h+1) :=
  Nat.le_trans (clockEvalTerms vars hv ts) (Nat.mul_le_mul_right _ hw)
