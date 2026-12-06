import DangerCompressedBounds
import Lean.Elab.Tactic.Omega

set_option maxHeartbeats 0

namespace BB6.Agent2F321DirectMiddleVirtual
open BB6.Agent2F321DirectMiddleCompressed
open BB6.Agent2F321DirectMiddleEntry
open BB6.Agent31F321Density

/-- A common power-of-two high part for both shifted source counters. -/
def VRep (p a d x y : Nat) : Prop :=
  ∃ X Y, 7*(a+2)+x=2^p*X ∧ 7*(d+3)+y=2^p*Y

theorem virtualHigh {p a d A D x y : Nat}
    (hr : VRep (p+1) A D x y) (ha : a=A+d+2) (hd : D=2*d+3) :
    y%2=0 ∧ VRep p a d (x+y/2+7) (y/2) := by
  obtain ⟨X,Y,hX,hY⟩ := hr
  rw [Nat.pow_succ] at hX hY
  have hx : 2^p*2*X=2*(2^p*X) := by ac_rfl
  have hy : 2^p*2*Y=2*(2^p*Y) := by ac_rfl
  rw [hx] at hX
  rw [hy] at hY
  refine ⟨by omega,2*X+Y,Y,?_,by omega⟩
  have hQ : 2^p*(2*X+Y)=2*(2^p*X)+2^p*Y := by
    rw [Nat.mul_add,show 2^p*(2*X)=2*(2^p*X) by ac_rfl]
  rw [hQ]
  omega

theorem virtualFar {p a d A D x y : Nat}
    (hr : VRep (p+2) A D x y) (ha : A=4*a+6) (hd : d=D+3*a) :
    x%4=0 ∧ VRep p a d (x/4) (y+3*(x/4)+42) := by
  obtain ⟨X,Y,hX,hY⟩ := hr
  rw [Nat.pow_add,show (2:Nat)^2=4 by decide] at hX hY
  have hx : 2^p*4*X=4*(2^p*X) := by ac_rfl
  have hy : 2^p*4*Y=4*(2^p*Y) := by ac_rfl
  rw [hx] at hX
  rw [hy] at hY
  refine ⟨by omega,X,4*Y+3*X,by omega,?_⟩
  have hQ : 2^p*(4*Y+3*X)=4*(2^p*Y)+3*(2^p*X) := by
    rw [Nat.mul_add,show 2^p*(4*Y)=4*(2^p*Y) by ac_rfl,
      show 2^p*(3*X)=3*(2^p*X) by ac_rfl]
  rw [hQ]
  omega

/-- Exact virtual window search with H weight one and F weight two.
    It is only a necessary root test; it does not assert root reachability. -/
def accepts : Nat → Nat → Nat → Prop
  | 0,_,_ => True
  | n+1,x,y => (y%2=0 ∧ accepts n (x+y/2+7) (y/2)) ∨
    (x%4=0 ∧ accepts (n-1) (x/4) (y+3*(x/4)+42))
termination_by n => n
decreasing_by all_goals omega

theorem root_virtual_window {n p a d x y : Nat}
    (hr : Root a d) (hv : VRep p a d x y)
    (hp : n+2≤p) (ha : 2^(n+3)≤a+2) (hd : 2^(n+3)≤d+3) :
    accepts n x y := by
  induction n using Nat.strongRecOn generalizing p a d x y with
  | ind n ih =>
    cases n with
    | zero => rw [accepts]; trivial
    | succ n =>
      have hscale : 2^(n+3)*2=2^(n+1+3) := by
        calc
          2^(n+3)*2 = 2^((n+3)+1) := (Nat.pow_succ 2 (n+3)).symm
          _ = 2^(n+1+3) := by congr 1 <;> omega
      have hpos : 8≤2^(n+3) := by
        have h := Nat.pow_le_pow_right (by decide : 0<2) (show 3≤n+3 by omega)
        exact h
      rw [←hscale] at ha hd
      cases hr with
      | seed => omega
      | @step a' d' _ _ hr' hm =>
        have hd' : 3≤d := by omega
        rcases large_second_only_high_far hm hd' with ⟨hA,hD⟩ | ⟨hA,hD⟩
        · have hp' : p=(p-1)+1 := by omega
          rw [hp'] at hv
          obtain ⟨hy,hv'⟩ := virtualHigh hv hA hD
          rw [accepts]
          exact Or.inl ⟨hy,ih n (by omega) hr' hv' (by omega) (by omega) (by omega)⟩
        · have hp' : p=(p-2)+2 := by omega
          rw [hp'] at hv
          obtain ⟨hx,hv'⟩ := virtualFar hv hA hD
          rw [accepts]
          right
          refine ⟨hx,?_⟩
          cases n with
          | zero => rw [accepts]; trivial
          | succ n =>
            have hsc : 2^(n+1+3)=2^(n+3)*2 := by
              calc
                2^(n+1+3) = 2^((n+3)+1) := by congr 1 <;> omega
                _ = 2^(n+3)*2 := Nat.pow_succ 2 (n+3)
            rw [hsc] at ha hd
            exact ih n (by omega) hr' hv' (by omega) (by omega) (by omega)

/-- Far-to-small predecessor of any compressed frontier anchor. The low
    seed is L/4, 3L/4+7(3-c), independent of the astronomical high part. -/
theorem farSmall_virtual_seed {s : Small} {T a c : Nat}
    (hr : Rep s T) (hp : 2≤s.p) (hc : c=1∨c=2)
    (hT : T=4*(a+2)) :
    VRep (s.p-2) a (3*a+c) (s.low/4) (3*(s.low/4)+7*(3-c)) := by
  unfold Rep at hr
  have hpow : 2^s.p*s.q=4*(2^(s.p-2)*s.q) := by
    have hh : 2^s.p=2^(s.p-2)*4 := by
      calc
        2^s.p=2^((s.p-2)+2) := by congr 1 <;> omega
        _=_ := by rw [Nat.pow_add,show (2:Nat)^2=4 by decide]
    rw [hh]
    ac_rfl
  rw [hpow] at hr
  refine ⟨s.q,3*s.q,by omega,?_⟩
  rw [show 2^(s.p-2)*(3*s.q)=3*(2^(s.p-2)*s.q) by ac_rfl]
  omega

theorem farSmall_window {s : Small} {T a c n : Nat}
    (hr : Rep s T) (hc : c=1∨c=2) (hT : T=4*(a+2))
    (hroot : Root a (3*a+c)) (hp : n+4≤s.p)
    (ha : 2^(n+3)≤a+2) :
    accepts n (s.low/4) (3*(s.low/4)+7*(3-c)) := by
  exact root_virtual_window hroot (farSmall_virtual_seed hr (by omega) hc hT)
    (by omega) ha (by omega)

#print axioms virtualHigh
#print axioms virtualFar
#print axioms root_virtual_window
#print axioms farSmall_virtual_seed
#print axioms farSmall_window

end BB6.Agent2F321DirectMiddleVirtual
