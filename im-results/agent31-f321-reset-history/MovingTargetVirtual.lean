import Phase6Bridge
import Lean.Elab.Tactic.Omega

namespace BB6.Agent31F321MovingTarget
open BB6.Agent31F321Density
open BB6.Agent2F321Phase6
open BB6.Agent2F321Phase6Bridge

set_option maxHeartbeats 1000000

/-- Virtual residue match with a dyadic modulus q. No large target is
    needed in the executable virtual search. -/
def Match (q a d x y : Nat) : Prop :=
  ∃ r t : Nat, 7*(a+2)+x=q*r ∧ 7*(d+3)+y=q*t

def VPhase (x y : Nat) : Prop := (x+y)%2=0 → y%2=0

theorem phase_match {q a d x y : Nat}
    (hp : Phase6 a d) (hm : Match (2*q) a d x y) : VPhase x y := by
  obtain ⟨r,t,hr,ht⟩ := hm
  rw [Nat.mul_assoc] at hr ht
  unfold VPhase Phase6 at *
  rcases hp with h | h | h <;> omega

theorem phase_at {n q a d x y : Nat}
    (hr : CounterReach 1 1 n a d) (hd : 3≤d)
    (hm : Match (2*q) a d x y) : VPhase x y := by
  rcases counterReach_phase6 hr with hs | hp
  · omega
  · exact phase_match hp hm

/-- The exact virtual inverse H, consuming one dyadic digit. -/
theorem match_high {q a d A D x y : Nat}
    (ha : a=A+d+2) (hd : D=2*d+3)
    (hm : Match (2*q) A D x y) :
    y%2=0 ∧ Match q a d (x+y/2+7) (y/2) := by
  obtain ⟨r,t,hr,ht⟩ := hm
  rw [Nat.mul_assoc] at hr ht
  have hye : y%2=0 := by omega
  have ht' : 7*(d+3)+y/2=q*t := by omega
  refine ⟨hye,2*r+t,t,?_,ht'⟩
  simp only [Nat.mul_add,show q*(2*r)=2*(q*r) by ac_rfl]
  omega

/-- The exact virtual inverse F, consuming two dyadic digits. -/
theorem match_far {q a d A D x y : Nat}
    (ha : A=4*a+6) (hd : d=D+3*a)
    (hm : Match (4*q) A D x y) :
    x%4=0 ∧ Match q a d (x/4) (y+3*(x/4)+42) := by
  obtain ⟨r,t,hr,ht⟩ := hm
  rw [Nat.mul_assoc] at hr ht
  have hxe : x%4=0 := by omega
  have hr' : 7*(a+2)+x/4=q*r := by omega
  refine ⟨hxe,r,4*t+3*r,hr',?_⟩
  simp only [Nat.mul_add,show q*(4*t)=4*(q*t) by ac_rfl,
    show q*(3*r)=3*(q*r) by ac_rfl]
  omega

/-- The exact virtual weighted-crossing language. The final Far is
    allowed to overshoot the threshold by one digit. -/
inductive Cross : Nat → Nat → Nat → Prop where
  | done {x y} (hp : VPhase x y) : Cross 0 x y
  | high {n x y} (hp : VPhase x y) (he : y%2=0)
      (ht : Cross n (x+y/2+7) (y/2)) : Cross (n+1) x y
  | far {n x y} (hp : VPhase x y) (he : x%4=0)
      (ht : Cross n (x/4) (y+3*(x/4)+42)) : Cross (n+2) x y
  | farOne {x y} (hp : VPhase x y) (he : x%4=0)
      (ht : Cross 0 (x/4) (y+3*(x/4)+42)) : Cross 1 x y

private theorem pow_double (n : Nat) : 2^(n+1)=2*2^n := by
  rw [Nat.pow_succ,Nat.mul_comm]

private theorem pow_quad (n : Nat) : 2^(n+2)=4*2^n := by
  rw [show n+2=(n+1)+1 by omega,pow_double,pow_double]
  omega

private theorem pow_ge8 (n : Nat) : 8≤2^(n+3) := by
  induction n with
  | zero => decide
  | succ n ih => rw [show n+1+3=(n+3)+1 by omega,pow_double]; omega

/-- All authentic root histories, regardless of their total length,
    supply a virtual weighted crossing whenever both actual shifted
    coordinates are large enough and the dyadic residue match holds. -/
theorem reach_cross {t a d : Nat} (hr : CounterReach 1 1 t a d) :
    ∀ n x y : Nat, 2^(n+3)≤a+2 → 2^(n+3)≤d+3 →
      Match (2^(n+2)) a d x y → Cross n x y := by
  induction hr with
  | nil =>
    intro n x y hu hv hm
    have h := pow_ge8 n
    omega
  | @step t a d A D hr hm ih =>
    intro n x y hu hv hmatch
    have h8 := pow_ge8 n
    have hD : 3≤D := by omega
    have hp : VPhase x y := by
      apply phase_at (CounterReach.step hr hm) hD
      rw [←pow_double (n+1)]
      exact hmatch
    cases n with
    | zero => exact Cross.done hp
    | succ n =>
      rcases large_second_only_high_far hm hD with ⟨ha,hd⟩ | ⟨ha,hd⟩
      · have hmatch' : Match (2*2^(n+2)) A D x y := by
          rw [←pow_double (n+2)]
          exact hmatch
        obtain ⟨he,ht⟩ := match_high ha hd hmatch'
        apply Cross.high hp he
        apply ih n
        · rw [pow_double (n+3)] at hu hv
          have h8' := pow_ge8 n
          omega
        · rw [pow_double (n+3)] at hv
          omega
        · exact ht
      · cases n with
        | zero =>
          have hmatch' : Match (4*2) A D x y := hmatch
          obtain ⟨he,ht⟩ := match_far ha hd hmatch'
          apply Cross.farOne hp he
          apply Cross.done
          exact phase_at hr (by omega) (q:=1) ht
        | succ n =>
          have hmatch' : Match (4*2^(n+2)) A D x y := by
            rw [←pow_quad (n+2)]
            exact hmatch
          obtain ⟨he,ht⟩ := match_far ha hd hmatch'
          apply Cross.far hp he
          apply ih n
          · rw [pow_quad (n+3)] at hu
            omega
          · rw [pow_quad (n+3)] at hv
            omega
          · exact ht

def phaseB (x y : Nat) : Bool :=
  if (x+y)%2=0 then y%2==0 else true

theorem phaseB_of {x y : Nat} (hp : VPhase x y) : phaseB x y=true := by
  by_cases h : (x+y)%2=0
  · simp [phaseB,h,hp h]
  · simp [phaseB,h]

/-- Simple structurally recursive reference evaluator. The JS tool uses
    the equivalent seven-layer dynamic program, not this exponential
    worst-case recursion. -/
def accept : Nat → Nat → Nat → Bool
  | 0,x,y => phaseB x y
  | 1,x,y => phaseB x y &&
    ((y%2==0 && phaseB (x+y/2+7) (y/2)) ||
     (x%4==0 && phaseB (x/4) (y+3*(x/4)+42)))
  | n+2,x,y => phaseB x y &&
    ((y%2==0 && accept (n+1) (x+y/2+7) (y/2)) ||
     (x%4==0 && accept n (x/4) (y+3*(x/4)+42)))

theorem cross_accept {n x y : Nat} (h : Cross n x y) : accept n x y=true := by
  induction h with
  | done hp => exact phaseB_of hp
  | @high n x y hp he ht ih =>
    cases n with
    | zero =>
      change phaseB (x+y/2+7) (y/2)=true at ih
      simp [accept,phaseB_of hp,he,ih]
    | succ n => simp [accept,phaseB_of hp,he,ih]
  | @far n x y hp he ht ih => simp [accept,phaseB_of hp,he,ih]
  | @farOne x y hp he ht ih =>
    change phaseB (x/4) (y+3*(x/4)+42)=true at ih
    simp [accept,phaseB_of hp,he,ih]

private theorem pow_ge (n : Nat) : n+1≤2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

private theorem scale_large (k : Nat) : 42*k+44≤2^(24*k+21) := by
  have hp := pow_ge k
  have h := Nat.pow_le_pow_right (by decide : 0<2) (show k+21≤24*k+21 by omega)
  rw [Nat.pow_add,show (2:Nat)^21=2097152 by decide] at h
  omega

/-- Root-specific virtual test for every non-Equal producing predecessor
    of the dangerous family, using the exact target arithmetic. -/
theorem dangerous_cross {k s A D t : Nat}
    (hA : 7*A+42*k+58=2^(24*k+25))
    (hD : D+2*s=3*A+1) (hlo : A+1≤D)
    (hr : CounterReach 1 1 t A D) :
    Cross (24*k+18) (42*k+44) (126*k+146+14*s) := by
  have hb : 2^(24*k+25)=16*2^(24*k+21) := by
    rw [show 24*k+25=(24*k+21)+4 by omega,Nat.pow_add,
      show (2:Nat)^4=16 by decide,Nat.mul_comm]
  have hb' : 2^(24*k+25)=32*2^(24*k+20) := by
    rw [show 24*k+25=(24*k+20)+5 by omega,Nat.pow_add,
      show (2:Nat)^5=32 by decide,Nat.mul_comm]
  have hscale := scale_large k
  have hA' := hA
  rw [hb] at hA'
  have hU : 2^(24*k+21)≤A+2 := by omega
  have hV : 2^(24*k+21)≤D+3 := by omega
  have hm : Match (2^(24*k+20)) A D (42*k+44) (126*k+146+14*s) := by
    refine ⟨32,96,?_,?_⟩
    · have hA'' := hA
      rw [hb'] at hA''
      rw [Nat.mul_comm _ 32]
      omega
    · have hA'' := hA
      rw [hb'] at hA''
      rw [Nat.mul_comm _ 96]
      omega
  exact reach_cross hr (24*k+18) _ _ hU hV hm

theorem dangerous_accept {k s A D t : Nat}
    (hA : 7*A+42*k+58=2^(24*k+25))
    (hD : D+2*s=3*A+1) (hlo : A+1≤D)
    (hr : CounterReach 1 1 t A D) :
    accept (24*k+18) (42*k+44) (126*k+146+14*s)=true :=
  cross_accept (dangerous_cross hA hD hlo hr)

/-- A failed small-integer test is an all-time root exclusion,
    not a cutoff on the original counter execution. -/
theorem farOne_excluded_of_test {k A t : Nat}
    (hA : 7*A+42*k+58=2^(24*k+25))
    (htest : accept (24*k+18) (42*k+44) (126*k+146)=false) :
    ¬ CounterReach 1 1 t A (3*A+1) := by
  intro hr
  have h := dangerous_accept (s:=0) hA (by omega) (by omega) hr
  simp only [Nat.mul_zero,Nat.add_zero] at h
  exact Bool.noConfusion (htest.symm.trans h)

#print axioms phase_match
#print axioms match_high
#print axioms match_far
#print axioms reach_cross
#print axioms cross_accept
#print axioms dangerous_accept
#print axioms farOne_excluded_of_test

end BB6.Agent31F321MovingTarget
