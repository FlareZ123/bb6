import H013BinaryClose

namespace H013Separator

/-- Count FIRST digits in chronological order as little-endian binary.
Every other token is a zero. This potential is deliberately independent
of the actual arithmetic capacity. -/
def firstWeight : List ExtendedToken → Nat
  | [] => 0
  | t::ts => (if t=.first then 1 else 0)+2*firstWeight ts

theorem firstWeight_lt (ts : List ExtendedToken) : firstWeight ts < 2^ts.length := by
  induction ts with
  | nil => decide
  | cons t ts ih =>
    simp only [firstWeight,List.length_cons,Nat.pow_succ]
    split <;> omega

theorem firstWeight_append (ts us : List ExtendedToken) :
    firstWeight (ts++us)=firstWeight ts+2^ts.length*firstWeight us := by
  induction ts with
  | nil => simp [firstWeight]
  | cons t ts ih =>
    simp only [List.cons_append,firstWeight,List.length_cons,Nat.pow_succ,ih]
    rw [Nat.mul_add]
    rw [Nat.mul_comm (2^ts.length) 2,Nat.mul_assoc]
    omega

def RecoveryView.localLength : RecoveryView → Nat
  | .stable _ _ => 0
  | .dormant v => v.localNet.tokens.length

/-- The effective pending word includes temporarily stored dormant tokens. -/
def RecoveryView.workLength (v : RecoveryView) (ts : List ExtendedToken) : Nat :=
  v.localLength+ts.length

/-- Treat the temporarily stored low digits as zeros. Their actual values
need not be known: activation changes the triggering FIRST to SECOND,
which dominates every possible reinserted lower digit. -/
def RecoveryView.workPotential (v : RecoveryView) (ts : List ExtendedToken) : Nat :=
  2^v.localLength*firstWeight ts

theorem RecoveryView.workPotential_lt (v : RecoveryView) (ts : List ExtendedToken) :
    v.workPotential ts < 2^(v.workLength ts) := by
  unfold RecoveryView.workPotential RecoveryView.workLength
  rw [Nat.pow_add]
  exact Nat.mul_lt_mul_of_pos_left (firstWeight_lt ts) (Nat.two_pow_pos _)

/-- A single natural-valued ranking, with length as the primary digit,
first-token potential second, and ordinary pending length third. -/
def RecoveryView.workFuel (v : RecoveryView) (ts : List ExtendedToken) : Nat :=
  (2^(v.workLength ts)+v.workPotential ts)*(v.workLength ts+1)+ts.length

theorem RecoveryView.workFuel_lt (v : RecoveryView) (ts : List ExtendedToken) :
    v.workFuel ts < 2^(v.workLength ts+1)*(v.workLength ts+1) := by
  have hp := v.workPotential_lt ts
  have hl : ts.length≤v.workLength ts := by unfold RecoveryView.workLength; omega
  have H := Nat.mul_le_mul_right (v.workLength ts+1)
    (show 2^(v.workLength ts)+v.workPotential ts+1≤2^(v.workLength ts)*2 by omega)
  simp only [Nat.add_mul,Nat.one_mul] at H
  unfold RecoveryView.workFuel
  rw [Nat.pow_succ]
  simp only [Nat.add_mul] 
  omega

private theorem fuel_length_drop {v u : RecoveryView} {ts us : List ExtendedToken}
    (h : u.workLength us<v.workLength ts) : u.workFuel us<v.workFuel ts := by
  have H := u.workFuel_lt us
  have hp : 2^(u.workLength us+1)≤2^(v.workLength ts) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hm := Nat.mul_le_mul hp (show u.workLength us+1≤v.workLength ts+1 by omega)
  have hl : 2^(v.workLength ts)*(v.workLength ts+1)≤v.workFuel ts := by
    unfold RecoveryView.workFuel
    have H := Nat.mul_le_mul_right (v.workLength ts+1)
      (Nat.le_add_right (2^v.workLength ts) (v.workPotential ts))
    omega
  omega

private theorem fuel_potential_drop {v u : RecoveryView} {ts us : List ExtendedToken}
    (hl : u.workLength us=v.workLength ts)
    (hp : u.workPotential us<v.workPotential ts) : u.workFuel us<v.workFuel ts := by
  have H := Nat.mul_le_mul_right (v.workLength ts+1)
    (show 2^(v.workLength ts)+u.workPotential us+1≤
      2^(v.workLength ts)+v.workPotential ts by omega)
  simp only [Nat.add_mul,Nat.one_mul] at H
  have hn : us.length≤u.workLength us := by unfold RecoveryView.workLength; omega
  unfold RecoveryView.workFuel
  rw [hl]
  simp only [Nat.add_mul]
  omega

private theorem fuel_pending_drop {v u : RecoveryView} {ts us : List ExtendedToken}
    (hl : u.workLength us=v.workLength ts)
    (hp : u.workPotential us≤v.workPotential ts)
    (hn : us.length<ts.length) : u.workFuel us<v.workFuel ts := by
  have H := Nat.mul_le_mul_right (v.workLength ts+1)
    (Nat.add_le_add_left hp (2^(v.workLength ts)))
  unfold RecoveryView.workFuel
  rw [hl]
  omega

private theorem push_length (v : NetView) (t : ExtendedToken) :
    (v.push t).tokens.length=v.tokens.length+1 := by
  cases t <;> simp [NetView.push]

private theorem fNext_length (v : NetView) (t : ExtendedToken) :
    (v.fNext t).tokens.length=v.tokens.length+1 := by
  by_cases h : t=.first
  · subst t
    simp [NetView.fNext,push_length,NetView.advance]
  · simp [NetView.fNext,h,push_length]

/-- Every successful recovery step strictly decreases the ranking,
including nested activation, which may enlarge the pending list. -/
theorem recoveryViewStep_fuel {v u : RecoveryView} {ts us : List ExtendedToken}
    (h : recoveryViewStep v ts=some (u,us)) : u.workFuel us<v.workFuel ts := by
  cases ts with
  | nil => simp [recoveryViewStep] at h
  | cons t ts =>
    cases v with
    | stable q v =>
      cases q with
      | c0 =>
        by_cases hf : 1<v.size
        · simp [recoveryViewStep,hf] at h
          obtain ⟨rfl,rfl⟩ := h
          apply fuel_length_drop
          simp [RecoveryView.workLength,RecoveryView.localLength]
        · simp [recoveryViewStep,hf] at h
      | f =>
        by_cases hf : t=.first ∧ v.size≤1
        · simp [recoveryViewStep,hf] at h
        · simp [recoveryViewStep,hf] at h
          obtain ⟨rfl,rfl⟩ := h
          apply fuel_length_drop
          simp [RecoveryView.workLength,RecoveryView.localLength]
      | e =>
        simp [recoveryViewStep] at h
        obtain ⟨rfl,rfl⟩ := h
        apply fuel_length_drop
        cases t <;> simp [eView,initialDormant,RecoveryView.workLength,RecoveryView.localLength]
      | f2 =>
        cases t <;> simp [recoveryViewStep] at h
        all_goals obtain ⟨rfl,rfl⟩ := h
        all_goals apply fuel_length_drop
        all_goals simp [initialDormant,RecoveryView.workLength,RecoveryView.localLength]
    | dormant v =>
      by_cases hf : t=.first ∧ v.localNet.size≤1
      · by_cases hg : v.d.demand<v.tailNet.size
        · simp [recoveryViewStep,hf,hg] at h
          obtain ⟨rfl,rfl⟩ := h
          obtain ⟨rfl,_⟩ := hf
          apply fuel_potential_drop
          · simp [RecoveryView.workLength,RecoveryView.localLength]
          · simp only [RecoveryView.workPotential,RecoveryView.localLength,Nat.pow_zero,Nat.one_mul]
            rw [firstWeight_append,List.length_reverse]
            simp only [firstWeight,show ExtendedToken.second≠.first from by decide,if_false,if_true,Nat.zero_add]
            have H := firstWeight_lt v.localNet.tokens.reverse
            rw [List.length_reverse] at H
            rw [Nat.mul_add]
            omega
        · simp [recoveryViewStep,hf,hg] at h
      · simp [recoveryViewStep,hf] at h
        obtain ⟨rfl,rfl⟩ := h
        apply fuel_pending_drop
        · simp [RecoveryView.workLength,RecoveryView.localLength,fNext_length]; omega
        · simp only [RecoveryView.workPotential,RecoveryView.localLength,fNext_length,Nat.pow_succ,firstWeight]
          rw [Nat.mul_add]
          rw [Nat.mul_assoc]
          omega
        · simp

#print axioms recoveryViewStep_fuel
end H013Separator
