import H013NumericTail

namespace H013Separator

/-- Integer denominator and numerator of the inverse nominal radix
scale, without cancellation. All phase arithmetic can thus be checked
over natural numbers, even when the counter and doubler signs mix. -/
def phaseDen : List ExtendedToken → Nat
  | [] => 1
  | .counter n::ts | .sealed n::ts => 2^n*phaseDen ts
  | _::ts => phaseDen ts

def phaseScale : List ExtendedToken → Nat
  | [] => 1
  | .first::ts | .second::ts => 2*phaseScale ts
  | _::ts => phaseScale ts

/-- Weighted phase, expressed with denominator phaseDen. A SECOND
at position i has weight equal to the inverse scale of the prefix
before i; counters/seals contribute no digit. -/
def phaseNumerator : List ExtendedToken → Nat
  | [] => 0
  | .first::ts => 2*phaseNumerator ts
  | .second::ts => phaseDen ts+2*phaseNumerator ts
  | _::ts => phaseNumerator ts

theorem phaseDen_pos (ts : List ExtendedToken) : 0<phaseDen ts := by
  induction ts with
  | nil => decide
  | cons t ts ih => cases t <;> simp [phaseDen,ih,Nat.two_pow_pos,Nat.mul_pos]

theorem phaseScale_pos (ts : List ExtendedToken) : 0<phaseScale ts := by
  induction ts with
  | nil => decide
  | cons t ts ih => cases t <;> simp [phaseScale,ih,Nat.mul_pos]

theorem phaseDen_append (ts us : List ExtendedToken) :
    phaseDen (ts++us)=phaseDen ts*phaseDen us := by
  induction ts with
  | nil => simp [phaseDen]
  | cons t ts ih => cases t <;> simp [phaseDen,ih,Nat.mul_assoc]

theorem phaseScale_append (ts us : List ExtendedToken) :
    phaseScale (ts++us)=phaseScale ts*phaseScale us := by
  induction ts with
  | nil => simp [phaseScale]
  | cons t ts ih => cases t <;> simp [phaseScale,ih,Nat.mul_assoc]

theorem phaseNumerator_append (ts us : List ExtendedToken) :
    phaseNumerator (ts++us)=
      phaseNumerator ts*phaseDen us+phaseScale ts*phaseNumerator us := by
  induction ts with
  | nil => simp [phaseNumerator,phaseScale]
  | cons t ts ih =>
    cases t <;> simp [phaseNumerator,phaseScale,phaseDen_append,ih,Nat.mul_add,Nat.add_mul,Nat.mul_assoc]
    ac_rfl

theorem fRecoverySignature_phaseDen (ts : List ExtendedToken) (s : Nat) :
    phaseDen (fRecoverySignature ts s)=phaseDen ts := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
    cases t <;> simp [fRecoverySignature,phaseDen,ih]
    all_goals split <;> simp [phaseDen,ih]

theorem fRecoverySignature_phaseScale (ts : List ExtendedToken) (s : Nat) :
    phaseScale (fRecoverySignature ts s)=phaseScale ts := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
    cases t <;> simp [fRecoverySignature,phaseScale,ih]
    all_goals split <;> simp [phaseScale,ih]

/-- Exact mixed-radix conservation for arbitrary F service: starting
carry plus input weighted phase equals scaled ending carry plus the
output weighted phase. In particular this accounts for counter widths
without a worst-case bound. It holds even at zero formal carry, before
any source-level safety hypothesis is imposed. -/
theorem fRecovery_phase (ts : List ExtendedToken) (s : Nat) :
    s*phaseDen ts+phaseNumerator ts=
      phaseScale ts*fRecoverySize ts s+phaseNumerator (fRecoverySignature ts s) := by
  induction ts generalizing s with
  | nil => simp [phaseDen,phaseScale,phaseNumerator,fRecoverySize,fRecoverySignature]
  | cons t ts ih =>
    cases t with
    | counter n =>
      simpa [fRecoverySize,fRecoverySignature,phaseDen,phaseScale,phaseNumerator,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using ih (2^n*s)
    | sealed n =>
      simpa [fRecoverySize,fRecoverySignature,phaseDen,phaseScale,phaseNumerator,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using ih (2^n*s)
    | pass => exact ih s
    | first =>
      have H := congrArg (fun x : Nat => 2*x) (ih (s/2))
      simp only [Nat.mul_add,← Nat.mul_assoc] at H
      by_cases hp : s%2=0
      · have he : s=2*(s/2) := by omega
        simp only [fRecoverySize,fRecoverySignature,hp,ite_true,phaseDen,phaseScale,phaseNumerator]
        have hprod := congrArg (fun x : Nat => x*phaseDen ts) he
        omega
      · have he : s=2*(s/2)+1 := by omega
        simp only [fRecoverySize,fRecoverySignature,hp,ite_false,phaseDen,phaseScale,phaseNumerator,fRecoverySignature_phaseDen]
        have hprod := congrArg (fun x : Nat => x*phaseDen ts) he
        simp only [Nat.add_mul,Nat.one_mul] at hprod
        omega
    | second =>
      have H := congrArg (fun x : Nat => 2*x) (ih ((s+1)/2))
      simp only [Nat.mul_add,← Nat.mul_assoc] at H
      by_cases hp : s%2=0
      · have he : s=2*((s+1)/2) := by omega
        simp only [fRecoverySize,fRecoverySignature,hp,ite_true,phaseDen,phaseScale,phaseNumerator,fRecoverySignature_phaseDen]
        have hprod := congrArg (fun x : Nat => x*phaseDen ts) he
        omega
      · have he : s+1=2*((s+1)/2) := by omega
        simp only [fRecoverySize,fRecoverySignature,hp,ite_false,phaseDen,phaseScale,phaseNumerator]
        have hprod := congrArg (fun x : Nat => x*phaseDen ts) he
        simp only [Nat.add_mul,Nat.one_mul] at hprod
        omega

#print axioms fRecovery_phase
end H013Separator
