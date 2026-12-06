import ClockSharp
namespace BB6.Agent2F321Clock
set_option maxHeartbeats 0

/-- Counted homogeneous high block. -/
inductive HighTrace : Nat → Nat → Nat → Nat → Nat → Nat → Prop
  | nil (a d : Nat) : HighTrace 0 a d 0 a d
  | cons {r d j t A D : Nat} :
      HighTrace j r (2*d+3) t A D →
      HighTrace (j+1) (r+d+2) d (highCost d+t) A D

theorem HighTrace.trace {j a d t A D : Nat} (h : HighTrace j a d t A D) :
    Trace a d t A D := by
  induction h with
  | nil => exact .nil _ _
  | cons ht ih => exact .cons (.high _ _) ih

theorem HighTrace.closed {j a d t A D : Nat} (h : HighTrace j a d t A D) :
    D+3=2^j*(d+3) ∧ A+D=a+d+j ∧
      t+2*(d+3)^2+16*(D+3)=2*(D+3)^2+16*(d+3)+20*j := by
  induction h with
  | nil => simp
  | @cons r d j t A D ht ih =>
    obtain ⟨hD,hS,hT⟩ := ih
    refine ⟨?_,by omega,?_⟩
    · rw [hD,Nat.pow_succ]
      grind
    · have hlocal : highCost d+2*(d+3)^2+16*(2*d+3+3)=
          2*(2*d+3+3)^2+16*(d+3)+20 := by
        unfold highCost
        simp [Nat.pow_succ]
        grind
      omega

/-- Counted homogeneous far block. -/
inductive FarTrace : Nat → Nat → Nat → Nat → Nat → Nat → Prop
  | nil (a d : Nat) : FarTrace 0 a d 0 a d
  | cons {a d j t A D : Nat} :
      3*a+1≤d → FarTrace j (4*a+6) (d-3*a) t A D →
      FarTrace (j+1) a d (farCost a d+t) A D

theorem FarTrace.trace {j a d t A D : Nat} (h : FarTrace j a d t A D) :
    Trace a d t A D := by
  induction h with
  | nil => exact .nil _ _
  | cons hg ht ih => exact .cons (.far _ _ (by omega) hg) ih

/-- All far clock summations telescope without truncating subtraction. -/
theorem FarTrace.closed {j a d t A D : Nat} (h : FarTrace j a d t A D) :
    A+2=4^j*(a+2) ∧ A+D=a+d+6*j ∧
      t+2*(a+2)^2+8*(A+2)=
      2*(A+2)^2+8*(a+2)+84*j+12*j*(a+d)+36*j*j := by
  induction h with
  | nil => simp
  | @cons a d j t A D hg ht ih =>
    obtain ⟨hA,hS,hT⟩ := ih
    refine ⟨?_,by omega,?_⟩
    · rw [hA,Nat.pow_succ]
      grind
    · have hlocal : farCost a d+2*(a+2)^2+8*(4*a+6+2)=
          2*(4*a+6+2)^2+8*(a+2)+120+12*(a+d) := by
        unfold farCost
        simp [Nat.pow_succ]
        grind
      have hsum : 4*a+6+(d-3*a)=a+d+6 := by omega
      rw [hsum] at hT
      simp only [Nat.add_mul,Nat.mul_add] at hT ⊢
      omega

theorem Trace.append {a d t b e u A D : Nat}
    (h : Trace a d t b e) (g : Trace b e u A D) :
    Trace a d (t+u) A D := by
  induction h with
  | nil => simpa using g
  | cons he ht ih => simpa [Nat.add_assoc] using Trace.cons he (ih g)

/-- Exact ordinary score of a high run followed by a far move and a halt,
    when the incoming second counter is 1. -/
theorem high_far_terminal_clock {j R h A E D : Nat}
    (ht : HighTrace j R 1 h A E) (hg : 3*A+1≤E)
    (hA : 4*A+6=D+1) (hD : E-3*A=D) :
    ∃ c, Run true (14*D*D+16*D+128+20*j) (H R 1) c ∧ step true c=none := by
  have hf : Edge A E (farCost A E) (D+1) D := by
    rw [←hA,←hD]
    exact .far _ _ (by omega) hg
  have hrun := (ht.trace.run.trans hf.run).trans (halt_exact D)
  obtain ⟨hz,hs,hc⟩ := ht.closed
  have hEd : E=D+3*A := by omega
  have hDt : D=4*A+5 := by omega
  rw [hEd,hDt] at hc
  rw [hEd,hDt] at hrun
  rw [hDt]
  simp at hc
  have hclock : h+farCost A (4*A+5+3*A)+haltCost (4*A+5)=
      14*(4*A+5)*(4*A+5)+16*(4*A+5)+128+20*j := by
    unfold farCost haltCost
    simp [Nat.pow_succ] at hc
    grind
  rw [hclock] at hrun
  exact ⟨_,hrun,halt6_none _ _⟩

#print axioms HighTrace.closed
#print axioms FarTrace.closed
#print axioms high_far_terminal_clock
end BB6.Agent2F321Clock
