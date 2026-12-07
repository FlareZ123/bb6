import DangerEntry

set_option maxHeartbeats 0
namespace BB6.Agent2F321DirectMiddleScaled
open BB6.Agent31F321Density
open BB6.Agent2F321DirectMiddleEntry

/-- Signed offsets and an arbitrary integral multiplier. This avoids
inverting a large odd denominator modulo an astronomical power. -/
def SRep (μ : Int) (p a d : Nat) (x y : Int) : Prop :=
  ∃ X Y : Int, μ*((a:Int)+2)+x=2^p*X ∧ μ*((d:Int)+3)+y=2^p*Y

theorem scaledHigh {μ x y : Int} {p a d A D : Nat}
    (hr : SRep μ (p+1) A D x y) (ha : a=A+d+2) (hd : D=2*d+3) :
    y%2=0 ∧ SRep μ p a d (x+y/2+μ) (y/2) := by
  obtain ⟨X,Y,hX,hY⟩ := hr
  have ha' : (a:Int)+2=((A:Int)+2)+((d:Int)+3)-1 := by omega
  have hd' : (D:Int)+3=2*((d:Int)+3) := by omega
  rw [hd',show μ*(2*((d:Int)+3))=2*(μ*((d:Int)+3)) by ac_rfl] at hY
  rw [Int.pow_succ] at hX hY
  have hpx : 2^p*2*X=2*(2^p*X) := by ac_rfl
  have hpy : 2^p*2*Y=2*(2^p*Y) := by ac_rfl
  rw [hpx] at hX
  rw [hpy] at hY
  refine ⟨by omega,2*X+Y,Y,?_,by omega⟩
  rw [ha',Int.mul_sub,Int.mul_add,Int.mul_one]
  have he : 2^p*(2*X+Y)=2*(2^p*X)+2^p*Y := by
    rw [Int.mul_add,show 2^p*(2*X)=2*(2^p*X) by ac_rfl]
  rw [he]
  omega

theorem scaledFar {μ x y : Int} {p a d A D : Nat}
    (hr : SRep μ (p+2) A D x y) (ha : A=4*a+6) (hd : d=D+3*a) :
    x%4=0 ∧ SRep μ p a d (x/4) (y+3*(x/4)+6*μ) := by
  obtain ⟨X,Y,hX,hY⟩ := hr
  have ha' : (A:Int)+2=4*((a:Int)+2) := by omega
  have hd' : (d:Int)+3=((D:Int)+3)+3*((a:Int)+2)-6 := by omega
  rw [ha',show μ*(4*((a:Int)+2))=4*(μ*((a:Int)+2)) by ac_rfl] at hX
  rw [Int.pow_add,show (2:Int)^2=4 by decide] at hX hY
  have hpx : 2^p*4*X=4*(2^p*X) := by ac_rfl
  have hpy : 2^p*4*Y=4*(2^p*Y) := by ac_rfl
  rw [hpx] at hX
  rw [hpy] at hY
  refine ⟨by omega,X,4*Y+3*X,by omega,?_⟩
  have hmu : μ*((d:Int)+3)=μ*((D:Int)+3)+3*(μ*((a:Int)+2))-6*μ := by
    rw [hd',Int.mul_sub,Int.mul_add]
    rw [show μ*(3*((a:Int)+2))=3*(μ*((a:Int)+2)) by ac_rfl,show μ*6=6*μ by ac_rfl]
  rw [hmu]
  have he : 2^p*(4*Y+3*X)=4*(2^p*Y)+3*(2^p*X) := by
    rw [Int.mul_add,show 2^p*(4*Y)=4*(2^p*Y) by ac_rfl,
      show 2^p*(3*X)=3*(2^p*X) by ac_rfl]
  rw [he]
  omega

/-- The finite weighted virtual inverse search with signed coordinates.
Only the offset and small multiplier enter the computation. -/
def saccepts (μ : Int) : Nat → Int → Int → Prop
  | 0,_,_ => True
  | n+1,x,y => (y%2=0 ∧ saccepts μ n (x+y/2+μ) (y/2)) ∨
    (x%4=0 ∧ saccepts μ (n-1) (x/4) (y+3*(x/4)+6*μ))
termination_by n _ _ => n
decreasing_by all_goals omega

theorem scaled_root_window {μ x y : Int} {n p a d : Nat}
    (hr : Root a d) (hv : SRep μ p a d x y)
    (hp : n+2≤p) (ha : 2^(n+3)≤a+2) (hd : 2^(n+3)≤d+3) :
    saccepts μ n x y := by
  induction n using Nat.strongRecOn generalizing p a d x y with
  | ind n ih =>
    cases n with
    | zero => rw [saccepts]; trivial
    | succ n =>
      have hscale : 2^(n+3)*2=2^(n+1+3) := by
        calc
          2^(n+3)*2 = 2^((n+3)+1) := (Nat.pow_succ 2 (n+3)).symm
          _ = 2^(n+1+3) := by congr 1 <;> omega
      have hpos : 8≤2^(n+3) := Nat.pow_le_pow_right (by decide : 0<2) (show 3≤n+3 by omega)
      rw [←hscale] at ha hd
      cases hr with
      | seed => omega
      | @step a' d' _ _ hr' hm =>
        have hd' : 3≤d := by omega
        rcases large_second_only_high_far hm hd' with ⟨hA,hD⟩ | ⟨hA,hD⟩
        · have hp' : p=(p-1)+1 := by omega
          rw [hp'] at hv
          obtain ⟨hy,hv'⟩ := scaledHigh hv hA hD
          rw [saccepts]
          exact Or.inl ⟨hy,ih n (by omega) hr' hv' (by omega) (by omega) (by omega)⟩
        · have hp' : p=(p-2)+2 := by omega
          rw [hp'] at hv
          obtain ⟨hx,hv'⟩ := scaledFar hv hA hD
          rw [saccepts]
          right
          refine ⟨hx,?_⟩
          cases n with
          | zero => rw [saccepts]; trivial
          | succ n =>
            have hsc : 2^(n+1+3)=2^(n+3)*2 := by
              calc
                2^(n+1+3)*2 = 2^((n+3)+1) := by congr 1 <;> omega
                _ = 2^(n+1+3) := Nat.pow_succ 2 (n+3)
            rw [hsc] at ha hd
            exact ih n (by omega) hr' hv' (by omega) (by omega) (by omega)

def scheck (μ : Int) : Nat → Int → Int → Bool
  | 0,_,_ => true
  | n+1,x,y => (y%2==0 && scheck μ n (x+y/2+μ) (y/2)) ||
    (x%4==0 && scheck μ (n-1) (x/4) (y+3*(x/4)+6*μ))
termination_by n _ _ => n
decreasing_by all_goals omega

theorem scheck_iff (μ : Int) (n : Nat) (x y : Int) :
    scheck μ n x y=true ↔ saccepts μ n x y := by
  induction n using Nat.strongRecOn generalizing x y with
  | ind n ih =>
    cases n with
    | zero => simp [scheck,saccepts]
    | succ n =>
      rw [scheck,saccepts]
      simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]
      rw [ih n (by omega),ih (n-1) (by omega)]


/-- Absolute coordinate growth is linear even for signed offsets.
This is the key finite-state bound for memoizing the inverse search. -/
theorem signed_high_bound {μ x y : Int} (hy : y%2=0) :
    (x+y/2+μ).natAbs+(y/2).natAbs≤x.natAbs+y.natAbs+μ.natAbs := by
  have hd : y/2*2=y := Int.ediv_mul_cancel (Int.dvd_iff_emod_eq_zero.mpr hy)
  have he := congrArg Int.natAbs hd
  rw [Int.natAbs_mul,show (2:Int).natAbs=2 by decide] at he
  have h1 := Int.natAbs_add_le x (y/2)
  have h2 := Int.natAbs_add_le (x+y/2) μ
  omega

theorem signed_far_bound {μ x y : Int} (hx : x%4=0) :
    (x/4).natAbs+(y+3*(x/4)+6*μ).natAbs≤x.natAbs+y.natAbs+6*μ.natAbs := by
  have hd : x/4*4=x := Int.ediv_mul_cancel (Int.dvd_iff_emod_eq_zero.mpr hx)
  have he := congrArg Int.natAbs hd
  rw [Int.natAbs_mul,show (4:Int).natAbs=4 by decide] at he
  have h1 := Int.natAbs_add_le y (3*(x/4))
  have h2 := Int.natAbs_add_le (y+3*(x/4)) (6*μ)
  rw [Int.natAbs_mul,show (3:Int).natAbs=3 by decide] at h1
  rw [Int.natAbs_mul,show (6:Int).natAbs=6 by decide] at h2
  omega

#print axioms signed_high_bound
#print axioms signed_far_bound
#print axioms scaledHigh
#print axioms scaledFar
#print axioms scaled_root_window
#print axioms scheck_iff
end BB6.Agent2F321DirectMiddleScaled
