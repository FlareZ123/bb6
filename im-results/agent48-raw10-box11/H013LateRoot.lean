import H013DormantRank

namespace H013Separator

theorem scalarRun_add (a b : Nat) (s : ScalarState) :
    scalarRun (a+b) s=(scalarRun a s).bind (scalarRun b) := by
  induction a generalizing s with
  | zero => simp [scalarRun]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [scalarRun]
    cases he : scalarStep s with
    | none => rfl
    | some t => exact ih t

theorem scalarRun_prefix {a b : Nat} {s v : ScalarState}
    (h : scalarRun (a+b) s=some v) : ∃ t, scalarRun a s=some t := by
  rw [scalarRun_add] at h
  cases he : scalarRun a s with
  | none => simp [he] at h
  | some t => exact ⟨t,rfl⟩

/-- All five exceptional early root epochs are discharged by
kernel reduction; the future problem starts at this explicit
stable power-of-two root. Tokens here are outermost first. -/
def lateScalarRoot : ScalarState :=
  .root (.stable .f ⟨[.second,.second,.first,.first,.sealed 0,.second,
    .counter 0,.pass,.counter 0,.counter 0],8,9⟩)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem lateScalarRoot_reached : scalarRun 42 firstScalarState=some lateScalarRoot := by decide

/-- Any invariant for the post-startup arithmetic root suffices;
there is no need to redo the five early exceptional epochs. -/
theorem late_scalar_total_no_halt
    (h : ∀ n, (scalarRun n lateScalarRoot).isSome) :
    ∀ n, ¬ RawHalt n (decode start) := by
  apply scalar_total_no_halt
  intro n
  by_cases hn : 42≤n
  · have H := h (n-42)
    rw [show n=42+(n-42) by omega,scalarRun_add,lateScalarRoot_reached]
    exact H
  · obtain ⟨t,ht⟩ := scalarRun_prefix
      (a:=n) (b:=42-n) (s:=firstScalarState) (v:=lateScalarRoot)
      (by rw [show n+(42-n)=42 by omega]; exact lateScalarRoot_reached)
    simp [ht]

theorem late_scalar_invariant_no_halt (P : ScalarState → Prop)
    (h0 : P lateScalarRoot)
    (hs : ∀ s, P s → ∃ t, scalarStep s=some t ∧ P t) :
    ∀ n, ¬ RawHalt n (decode start) := by
  apply late_scalar_total_no_halt
  have H (n : Nat) (s : ScalarState) (hp : P s) :
      (scalarRun n s).isSome := by
    induction n generalizing s with
    | zero => simp [scalarRun]
    | succ n ih =>
      obtain ⟨t,ht,hp'⟩ := hs s hp
      simpa [scalarRun,ht] using ih t hp'
  exact fun n => H n lateScalarRoot h0

#print axioms lateScalarRoot_reached
#print axioms late_scalar_invariant_no_halt
end H013Separator
