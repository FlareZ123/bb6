import MovingTargetVirtual
import Lean.Elab.Tactic.Omega
namespace BB6.Agent31F321MovingTarget
open BB6.Agent31F321Density
open BB6.Agent2F321Phase6
set_option maxHeartbeats 1000000

private theorem pd (n : Nat) : 2^(n+1)=2*2^n := by rw [Nat.pow_succ,Nat.mul_comm]
private theorem pq (n : Nat) : 2^(n+2)=4*2^n := by
  rw [show n+2=(n+1)+1 by omega,pd,pd]
  omega
private theorem ge8 (n : Nat) : 8≤2^(n+3) := by
  induction n with
  | zero => decide
  | succ n ih => rw [show n+1+3=(n+3)+1 by omega,pd]; omega

theorem match_reverse_parity {q a d x y : Nat}
    (hm : Match (2*q) a d x y) (hp : VPhase x y) :
    (a+d+5)%2=0 → (d+3)%2=0 := by
  obtain ⟨r,t,hr,ht⟩ := hm
  rw [Nat.mul_assoc] at hr ht
  intro he
  have hxy : (x+y)%2=0 := by omega
  have hy := hp hxy
  omega

theorem high_reverse_phase {a d A D : Nat}
    (ha : a=A+d+2) (hd : D=2*d+3) (hp : Phase6 A D)
    (hpar : (a+d+5)%2=0 → (d+3)%2=0) : Phase6 a d := by
  unfold Phase6 at hp ⊢
  rcases hp with h01 | h02 | h15
  · by_cases he : d%2=0
    · right; left; omega
    · right; right; omega
  · omega
  · left
    have hh : (a+d+5)%2=0 := by omega
    have he := hpar hh
    omega

theorem far_reverse_phase {a d A D : Nat}
    (ha : A=4*a+6) (hd : d=D+3*a) (hp : Phase6 A D)
    (hpar : (a+d+5)%2=0 → (d+3)%2=0) : Phase6 a d := by
  unfold Phase6 at hp ⊢
  rcases hp with h01 | h02 | h15
  · left
    have hh : (a+d+5)%2=0 := by omega
    have he := hpar hh
    omega
  · by_cases he : a%2=0
    · right; left; omega
    · right; right; omega
  · omega

/-- Reverse virtual High is sufficient for an actual High given a large
    second counter. -/
theorem reconstruct_high {q A D x y : Nat}
    (hD : 3≤D) (he : y%2=0) (hm : Match (2*q) A D x y) :
    ∃ a d, a=A+d+2 ∧ D=2*d+3 ∧ CounterMove a d A D ∧
      Match q a d (x+y/2+7) (y/2) := by
  have hod : D%2=1 := by
    obtain ⟨r,t,hr,ht⟩ := hm
    rw [Nat.mul_assoc] at ht
    omega
  let d := (D-3)/2
  let a := A+d+2
  have ha : a=A+d+2 := rfl
  have hd : D=2*d+3 := by dsimp [d]; omega
  have hstep := CounterMove.high a d (by omega)
  have hA : a-d-2=A := by omega
  rw [hA,←hd] at hstep
  exact ⟨a,d,ha,hd,hstep,(match_high ha hd hm).2⟩

theorem reconstruct_far {q A D x y : Nat}
    (hA : 6≤A) (hD : 1≤D) (he : x%4=0)
    (hm : Match (4*q) A D x y) :
    ∃ a d, A=4*a+6 ∧ d=D+3*a ∧ CounterMove a d A D ∧
      Match q a d (x/4) (y+3*(x/4)+42) := by
  have hod : (A-6)%4=0 := by
    obtain ⟨r,t,hr,ht⟩ := hm
    rw [Nat.mul_assoc] at hr
    omega
  let a := (A-6)/4
  let d := D+3*a
  have ha : A=4*a+6 := by dsimp [a]; omega
  have hd : d=D+3*a := rfl
  have hstep := CounterMove.far a d (by omega) (by omega)
  have hdd : d-3*a=D := by omega
  rw [←ha,hdd] at hstep
  exact ⟨a,d,ha,hd,hstep,(match_far ha hd hm).2⟩

/-- Exact finite inverse suffix with weighted H/F threshold, literal guards
    and every actual state in Phase6. Not root ancestry. -/
inductive SourceCross : Nat → Nat → Nat → Prop where
  | done {A D} (hp : Phase6 A D) : SourceCross 0 A D
  | high {n a d A D} (hp : Phase6 A D)
      (ha : a=A+d+2) (hd : D=2*d+3) (hm : CounterMove a d A D)
      (ht : SourceCross n a d) : SourceCross (n+1) A D
  | far {n a d A D} (hp : Phase6 A D)
      (ha : A=4*a+6) (hd : d=D+3*a) (hm : CounterMove a d A D)
      (ht : SourceCross n a d) : SourceCross (n+2) A D
  | farOne {a d A D} (hp : Phase6 A D)
      (ha : A=4*a+6) (hd : d=D+3*a) (hm : CounterMove a d A D)
      (ht : SourceCross 0 a d) : SourceCross 1 A D

theorem sourceCross_phase {n A D : Nat} (h : SourceCross n A D) : Phase6 A D := by
  cases h <;> assumption
theorem cross_phase {n x y : Nat} (h : Cross n x y) : VPhase x y := by
  cases h <;> assumption

/-- A crossing can be truncated at any earlier weighted boundary. -/
theorem cross_mono {n x y : Nat} (h : Cross n x y) :
    ∀ m : Nat, m≤n → Cross m x y := by
  induction h with
  | done hp =>
    intro m hm
    have h : m=0 := by omega
    subst m
    exact Cross.done hp
  | @high n x y hp he ht ih =>
    intro m hm
    cases m with
    | zero => exact Cross.done hp
    | succ m => exact Cross.high hp he (ih m (by omega))
  | @far n x y hp he ht ih =>
    intro m hm
    cases m with
    | zero => exact Cross.done hp
    | succ m =>
      cases m with
      | zero => exact Cross.farOne hp he (ih 0 (by omega))
      | succ m => exact Cross.far hp he (ih m (by omega))
  | @farOne x y hp he ht ih =>
    intro m hm
    cases m with
    | zero => exact Cross.done hp
    | succ m =>
      have h : m=0 := by omega
      subst m
      exact Cross.farOne hp he ht

theorem cross_lift {n x y : Nat} (h : Cross n x y) :
    ∀ A D : Nat, Phase6 A D → 2^(n+3)≤A+2 → 2^(n+3)≤D+3 →
      Match (2^(n+3)) A D x y → SourceCross n A D := by
  induction h with
  | done hp =>
    intro A D hph hU hV hm
    exact SourceCross.done hph
  | @high n x y hp he ht ih =>
    intro A D hph hU hV hm
    have h8 := ge8 (n+1)
    have hm' : Match (2*2^(n+3)) A D x y := by
      rw [←pd (n+3)]; exact hm
    obtain ⟨a,d,ha,hd,hs,hchild⟩ := reconstruct_high (by omega) he hm'
    have hm2 : Match (2*2^(n+2)) a d (x+y/2+7) (y/2) := by
      rw [←pd (n+2)]; exact hchild
    have hpp := high_reverse_phase ha hd hph
      (match_reverse_parity hm2 (cross_phase ht))
    apply SourceCross.high hph ha hd hs
    apply ih a d hpp
    · rw [pd (n+3)] at hU hV
      have h8' := ge8 n
      omega
    · rw [pd (n+3)] at hV
      omega
    · exact hchild
  | @far n x y hp he ht ih =>
    intro A D hph hU hV hm
    have h8 := ge8 (n+2)
    have hm' : Match (4*2^(n+3)) A D x y := by
      rw [←pq (n+3)]; exact hm
    obtain ⟨a,d,ha,hd,hs,hchild⟩ := reconstruct_far (by omega) (by omega) he hm'
    have hm2 : Match (2*2^(n+2)) a d (x/4) (y+3*(x/4)+42) := by
      rw [←pd (n+2)]; exact hchild
    have hpp := far_reverse_phase ha hd hph
      (match_reverse_parity hm2 (cross_phase ht))
    apply SourceCross.far hph ha hd hs
    apply ih a d hpp
    · rw [pq (n+3)] at hU
      omega
    · rw [pq (n+3)] at hV
      omega
    · exact hchild
  | @farOne x y hp he ht ih =>
    intro A D hph hU hV hm
    have hm' : Match (4*4) A D x y := hm
    obtain ⟨a,d,ha,hd,hs,hchild⟩ := reconstruct_far (by omega) (by omega) he hm'
    have hpp := far_reverse_phase ha hd hph
      (match_reverse_parity (q:=2) hchild (cross_phase ht))
    exact SourceCross.farOne hph ha hd hs (SourceCross.done hpp)

theorem sourceCross_project {n A D : Nat} (h : SourceCross n A D) :
    ∀ x y : Nat, Match (2^(n+3)) A D x y → Cross n x y := by
  induction h with
  | done hp =>
    intro x y hm
    exact Cross.done (phase_match (q:=4) hp hm)
  | @high n a d A D hp ha hd hs ht ih =>
    intro x y hm
    have hm2 : Match (2*2^(n+3)) A D x y := by
      rw [←pd (n+3)]; exact hm
    have ⟨he,hchild⟩ := match_high ha hd hm2
    exact Cross.high (phase_match hp hm2) he (ih _ _ hchild)
  | @far n a d A D hp ha hd hs ht ih =>
    intro x y hm
    have hm2 : Match (4*2^(n+3)) A D x y := by
      rw [←pq (n+3)]; exact hm
    have hm3 : Match (2*2^(n+4)) A D x y := by
      rw [←pd (n+4)]; exact hm
    have ⟨he,hchild⟩ := match_far ha hd hm2
    exact Cross.far (phase_match hp hm3) he (ih _ _ hchild)
  | @farOne a d A D hp ha hd hs ht ih =>
    intro x y hm
    have hm2 : Match (4*4) A D x y := hm
    have hm3 : Match (2*8) A D x y := hm
    have ⟨he,hchild⟩ := match_far ha hd hm2
    have hchildphase := phase_match (q:=2) (sourceCross_phase ht) hchild
    exact Cross.farOne (phase_match hp hm3) he (Cross.done hchildphase)

theorem phaseB_iff {x y : Nat} : phaseB x y=true ↔ VPhase x y := by
  unfold phaseB VPhase
  by_cases h : (x+y)%2=0 <;> simp [h]

theorem accept_cross (n x y : Nat) (h : accept n x y=true) : Cross n x y := by
  cases n with
  | zero => exact Cross.done (phaseB_iff.mp h)
  | succ n =>
    cases n with
    | zero =>
      simp only [accept,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
      rcases h with ⟨hp,⟨he,ht⟩ | ⟨he,ht⟩⟩
      · exact Cross.high (phaseB_iff.mp hp) he (Cross.done (phaseB_iff.mp ht))
      · exact Cross.farOne (phaseB_iff.mp hp) he (Cross.done (phaseB_iff.mp ht))
    | succ n =>
      simp only [accept,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
      rcases h with ⟨hp,⟨he,ht⟩ | ⟨he,ht⟩⟩
      · exact Cross.high (phaseB_iff.mp hp) he (accept_cross (n+1) _ _ ht)
      · exact Cross.far (phaseB_iff.mp hp) he (accept_cross n _ _ ht)
termination_by n
decreasing_by all_goals omega

/-- Exact local certification in both directions. -/
theorem accept_iff_sourceCross {n A D x y : Nat}
    (hp : Phase6 A D) (hU : 2^(n+3)≤A+2) (hV : 2^(n+3)≤D+3)
    (hm : Match (2^(n+3)) A D x y) :
    accept n x y=true ↔ SourceCross n A D := by
  constructor
  · intro h
    exact cross_lift (accept_cross n x y h) A D hp hU hV hm
  · intro h
    exact cross_accept (sourceCross_project h x y hm)

theorem dangerous_accept_at {k s A D t L : Nat}
    (hA : 7*A+42*k+58=2^(24*k+25))
    (hD : D+2*s=3*A+1) (hlo : A+1≤D)
    (hr : CounterReach 1 1 t A D) (hL : L≤24*k+18) :
    accept L (42*k+44) (126*k+146+14*s)=true :=
  cross_accept (cross_mono (dangerous_cross hA hD hlo hr) L hL)

#print axioms reconstruct_high
#print axioms reconstruct_far
#print axioms cross_mono
#print axioms cross_lift
#print axioms sourceCross_project
#print axioms accept_cross
#print axioms accept_iff_sourceCross
#print axioms dangerous_accept_at
end BB6.Agent31F321MovingTarget
