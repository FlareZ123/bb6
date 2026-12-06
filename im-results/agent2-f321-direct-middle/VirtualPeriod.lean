import AffineVirtualChecker
import Lean.Elab.Tactic.Omega

set_option maxHeartbeats 0
namespace BB6.Agent2F321DirectMiddleVirtual

/-- Uniform dyadic periodicity for arbitrary virtual seeds. -/
theorem accepts_add_grid (n x y a b : Nat) :
    accepts n (x+2^(n+1)*a) (y+2^(n+1)*b) ↔ accepts n x y := by
  induction n using Nat.strongRecOn generalizing x y a b with
  | ind n ih =>
    cases n with
    | zero => simp [accepts]
    | succ n =>
      have hH : 2^(n+1+1)=2*2^(n+1) := by
        rw [show n+1+1=(n+1)+1 by omega,Nat.pow_succ,Nat.mul_comm]
      have hF : 2^(n+1+1)=4*2^n := by
        rw [show n+1+1=n+2 by omega,Nat.pow_add]
        rw [show (2:Nat)^2=4 by decide,Nat.mul_comm]
      rw [accepts,accepts]
      have hy : (y+2^(n+1+1)*b)%2=y%2 := by
        rw [hH, Nat.mul_assoc,Nat.add_mul_mod_self_left]
      have hx : (x+2^(n+1+1)*a)%4=x%4 := by
        rw [hF, Nat.mul_assoc,Nat.add_mul_mod_self_left]
      have hh : (y+2^(n+1+1)*b)/2=y/2+2^(n+1)*b := by
        rw [hH,Nat.mul_assoc,Nat.add_mul_div_left _ _ (by decide : 0<2)]
      have hf : (x+2^(n+1+1)*a)/4=x/4+2^n*a := by
        rw [hF,Nat.mul_assoc,Nat.add_mul_div_left _ _ (by decide : 0<4)]
      have h1 : (x+2^(n+1+1)*a)+(y+2^(n+1+1)*b)/2+7 =
          (x+y/2+7)+2^(n+1)*(2*a+b) := by
        rw [hh,hH,Nat.mul_add]
        ac_rfl
      have h2 : (y+2^(n+1+1)*b)+3*((x+2^(n+1+1)*a)/4)+42 =
          (y+3*(x/4)+42)+2^n*(4*b+3*a) := by
        rw [hf,hF,Nat.mul_add,Nat.mul_add]
        ac_rfl
      rw [hy,hx,h1,hh,h2,hf]
      rw [ih n (by omega)]
      cases n with
      | zero => simp [accepts]
      | succ n =>
        rw [show n+1-1=n by omega]
        exact or_congr Iff.rfl (and_congr Iff.rfl (ih n (by omega) _ _ _ _))

theorem accepts_reduce (n x y : Nat) :
    accepts n x y ↔ accepts n (x%2^(n+1)) (y%2^(n+1)) := by
  have hx := Nat.mod_add_div x (2^(n+1))
  have hy := Nat.mod_add_div y (2^(n+1))
  calc
    accepts n x y ↔ accepts n (x%2^(n+1)+2^(n+1)*(x/2^(n+1))) (y%2^(n+1)+2^(n+1)*(y/2^(n+1))) := by rw [hx,hy]
    _ ↔ _ := accepts_add_grid _ _ _ _ _

/-- The entire infinite ray is rejected iff its first dyadic period is.
    This is a finite decision certificate, not a bounded-parameter sample. -/
theorem infinite_ray_iff (n x dx y dy : Nat) :
    safe n ⟨2^(n+1),x,dx,y,dy⟩ = true ↔
      ∀ t : Nat, ¬ accepts n (x+dx*t) (y+dy*t) := by
  rw [safe_iff]
  constructor
  · intro hs t ht
    let P := 2^(n+1)
    have hP : 0<P := Nat.two_pow_pos _
    have hr : t%P<P := Nat.mod_lt _ hP
    have h := hs (t%P) hr
    apply h
    change accepts n (x+dx*(t%P)) (y+dy*(t%P))
    have h1 : x+dx*t=(x+dx*(t%P))+P*(dx*(t/P)) := by
      calc
        _ = x+dx*(t%P+P*(t/P)) := by rw [Nat.mod_add_div]
        _ = _ := by rw [Nat.mul_add]; ac_rfl
    have h2 : y+dy*t=(y+dy*(t%P))+P*(dy*(t/P)) := by
      calc
        _ = y+dy*(t%P+P*(t/P)) := by rw [Nat.mod_add_div]
        _ = _ := by rw [Nat.mul_add]; ac_rfl
    rw [h1,h2] at ht
    exact (accepts_add_grid n _ _ _ _).mp ht
  · intro hs t ht
    exact hs t

#print axioms accepts_add_grid
#print axioms infinite_ray_iff
end BB6.Agent2F321DirectMiddleVirtual
