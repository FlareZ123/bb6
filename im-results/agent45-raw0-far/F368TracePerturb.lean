import F368TraceChecker
namespace F368
namespace TraceChecker
open NestedFatal (word)
open ValuationHazard (InnerPath)

theorem numerator_eq (p : Bool) (P : Nat) (hp : polyPhase P = p) :
    numerator p P = polyNumerator P := by
  simp [numerator,polyNumerator,hp]

theorem quotient_perturb (p : Bool) (P Q k H : Nat)
    (h : mulX Q = numerator p P) :
    mulX (Q ^^^ mulXPow k (H <<< (if p then 0 else 1))) =
      numerator p (P ^^^ mulXPow (k+1) H) := by
  cases p with
  | true =>
    simp only [numerator,ite_true,Nat.shiftLeft_zero] at h ⊢
    rw [mulX_xor,h,← mulXPow]
  | false =>
    simp only [numerator,ite_false,Bool.false_eq_true] at h ⊢
    rw [mulX_xor,h,← mulXPow,mulXPow_shift,Nat.shiftLeft_xor_distrib]
    ac_rfl

theorem nextCode_perturb (r : Rule) (Q k H : Nat) :
    nextCode r (Q ^^^ mulXPow k (H <<< (if r.phase then 0 else 1))) =
      nextCode r Q ^^^ mulXPow k (H <<< ((if r.phase then 0 else 1)+r.output.length)) := by
  unfold nextCode
  rw [Nat.shiftLeft_xor_distrib,← mulXPow_shift,← Nat.shiftLeft_add]
  ac_rfl

/-- A finite source-checked quotient trace transports uniformly over its
    entire X-adic cylinder. The perturbation loses one X factor per round.
    The result includes the exact total monomial shift, not a congruence
    approximation. -/
theorem check_sound_perturb (rules : Array Rule) (cs : List (Nat × Nat))
    (P P' : Nat) (s s' : List Bool)
    (h : check rules cs P s = some (P',s'))
    (w : List Bool) (k H : Nat)
    (hw : polyWord w = P ^^^ mulXPow (cs.length+k) H) :
    ∃ w' e, polyWord w' = P' ^^^ mulXPow k (H <<< e) ∧
      InnerPath cs.length (word w (pre s blank)) (word w' (pre s' blank)) := by
  induction cs generalizing P s w H with
  | nil =>
    simp [check] at h
    rcases h with ⟨rfl,rfl⟩
    exact ⟨w,0,by simpa using hw,InnerPath.nil _⟩
  | cons c cs ih =>
    rcases c with ⟨i,Q⟩
    cases hr : rules[i]? with
    | none => simp [check,hr] at h
    | some r =>
      simp only [check,hr] at h
      split at h
      · next hcond =>
        have hc : r.input = s ∧ mulX Q = numerator r.phase P := by simpa using hcond
        let j := cs.length+k
        let e := (if r.phase then 0 else 1)+r.output.length
        have hw0 : polyWord w = P ^^^ mulXPow (j+1) H := by
          rw [hw]
          simp [j,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
        obtain ⟨v,t,ht,hv⟩ := step_path r
          (P ^^^ mulXPow (j+1) H)
          (Q ^^^ mulXPow j (H <<< (if r.phase then 0 else 1))) w hw0
          (quotient_perturb r.phase P Q j H hc.2)
        rw [nextCode_perturb] at hv
        obtain ⟨w',f,hf,hpath⟩ :=
          ih (nextCode r Q) r.suffix h v (H <<< e) hv
        refine ⟨w',e+f,?_,?_⟩
        · simpa only [Nat.shiftLeft_add] using hf
        · rw [← hc.1]
          exact InnerPath.cons ht hpath
      · contradiction

#print axioms check_sound_perturb
end TraceChecker
end F368
