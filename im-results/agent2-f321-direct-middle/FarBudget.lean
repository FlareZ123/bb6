import AlternatingBudget
import Lean.Elab.Tactic.Omega

set_option maxHeartbeats 0
namespace BB6.Agent2F321AlternatingBudget

/-- Eliminate z rather than u, retaining the low-part expression whose
cancellation would require 7 to divide a power of two times 16. -/
theorem eliminate_far {T R P l0 l r b u z U V W C : Nat}
    (hT : 1≤T) (hR : 1≤R)
    (hl : l=l0+7*b)
    (hU : 7*U+l0=16*P)
    (hV : V=T*z) (hW : W=C*P)
    (hs : U+V=R*u+z+b)
    (hf : W+6*r+u=R*u+z) :
    7*T*R*u+l=(16+7*C*(T-1))*P+(T-1)*(7*u+42*r) := by
  let t := T-1
  have ht : t+1=T := by dsimp [t]; omega
  have e0 : T*z=t*z+z := by rw [←ht,Nat.add_mul,Nat.one_mul]
  have e1 : U+t*z=R*u+b := by rw [hV,e0] at hs; omega
  have e2 := congrArg (fun x : Nat => t*x) hf
  simp only [Nat.mul_add] at e2
  have e3 : T*R*u=t*(R*u)+R*u := by
    conv => lhs; rw [←ht,Nat.add_mul,Nat.one_mul,Nat.add_mul]
    rw [Nat.mul_assoc]
  have e4 : U+t*W+t*(6*r)+t*u=T*R*u+b := by omega
  have e5 := congrArg (fun x : Nat => 7*x) e4
  simp only [Nat.mul_add] at e5
  rw [hW,show 7*(t*(C*P))=7*C*t*P by ac_rfl,
    show 7*(t*(6*r))=t*(42*r) by
      calc
        7*(t*(6*r))=7*6*(t*r) := by ac_rfl
        _=t*(42*r) := by rw [show (7:Nat)*6=42 by decide]; ac_rfl,
    show 7*(t*u)=t*(7*u) by ac_rfl,
    show 7*(T*R*u)=7*T*R*u by ac_rfl] at e5
  change 7*T*R*u+l=(16+7*C*t)*P+t*(7*u+42*r)
  rw [Nat.add_mul,Nat.mul_add]
  omega
/-- Cancellation of the Far scale using a common dyadic divisor G of P
and R. The signed low correction need not be nonnegative. -/
theorem far_cancellation {T R P G B l r u C : Nat}
    (hT : 1≤T) (hG : 0<G) (hB : 0<B)
    (hGP : G∣P) (hGR : G∣R)
    (hU : R*u<10*P) (hR : R≤4*G)
    (hbig : 1024*P*T*B≤R*R)
    (hsmall : 42*r≤B ∧ l≤B)
    (hBT : 16*B*T<G)
    (hP7 : P%7≠0)
    (he : 7*T*R*u+l=(16+7*C*(T-1))*P+(T-1)*(7*u+42*r)) : False := by
  have hRbig : 1024*P*T≤R*R := by
    have hh := Nat.mul_le_mul_left (1024*P*T) (show 1≤B by omega)
    rw [Nat.mul_one] at hh
    exact Nat.le_trans hh hbig
  have hlow : 2*(7*(T*u))<G := by
    have h1 := Nat.mul_lt_mul_of_pos_left hU (show 0<7*T by omega)
    have h2 := Nat.mul_le_mul_right R hR
    have h3 : 1024*(P*T)≤4*(G*R) := Nat.le_trans (by simpa [Nat.mul_assoc] using hRbig) (by
      simpa [Nat.mul_assoc] using h2)
    have h4 : 2*(7*(T*u))*R< G*R := by
      rw [show 2*(7*(T*u))*R=2*(7*T)*(R*u) by ac_rfl]
      have h5 := Nat.mul_lt_mul_of_pos_left h1 (by decide : 0<2)
      rw [show 2*(7*T*(R*u))=2*(7*T)*(R*u) by ac_rfl,
          show 2*(7*T*(10*P))=140*(P*T) by
            calc
              2*(7*T*(10*P))=2*7*10*(P*T) := by ac_rfl
              _=140*(P*T) := by rfl] at h5
      omega
    have h5 := Nat.lt_of_mul_lt_mul_left (by
      simpa [Nat.mul_comm R, Nat.mul_left_comm R, Nat.mul_assoc] using h4 :
      R*(2*(7*(T*u)))<R*G)
    omega
  have hcorr : (T-1)*(7*u+42*r)<G := by
    have ht : T-1≤T := by omega
    have hh := Nat.mul_le_mul ht (Nat.add_le_add (Nat.le_refl (7*u)) hsmall.1)
    rw [Nat.mul_add T (7*u) B,show T*(7*u)=7*(T*u) by ac_rfl] at hh
    rw [show 16*B*T=16*(T*B) by ac_rfl] at hBT
    have heq : (T-1)*(7*u+42*r) = (T-1)*(7*u+42*r) := rfl
    omega
  have hlG : l<G := by
    have hh := Nat.mul_le_mul_left B hT
    rw [Nat.mul_one] at hh
    rw [show 16*B*T=16*(B*T) by ac_rfl] at hBT
    omega
  have hm := congrArg (fun x : Nat => x%G) he
  have hR0 : R%G=0 := Nat.mod_eq_zero_of_dvd hGR
  have hP0 : P%G=0 := Nat.mod_eq_zero_of_dvd hGP
  rw [Nat.add_mod (7*T*R*u) l G,
      Nat.mul_mod (7*T*R) u G,Nat.mul_mod (7*T) R G,hR0,
      Nat.add_mod ((16+7*C*(T-1))*P) ((T-1)*(7*u+42*r)) G,
      Nat.mul_mod (16+7*C*(T-1)) P G,hP0] at hm
  simp only [Nat.mul_zero,Nat.zero_mod,Nat.zero_mul,Nat.zero_add] at hm
  rw [Nat.mod_mod,Nat.mod_mod,Nat.mod_eq_of_lt hlG,Nat.mod_eq_of_lt hcorr] at hm
  have hmain : 7*T*R*u=(16+7*C*(T-1))*P := by omega
  have h7 := congrArg (fun x : Nat => x%7) hmain
  have hleft : (7*T*R*u)%7=0 := by
    exact Nat.mod_eq_zero_of_dvd ⟨T*R*u,by ac_rfl⟩
  have hr : (16+7*C*(T-1))%7=2 := by
    rw [show 7*C*(T-1)=7*(C*(T-1)) by ac_rfl]
    omega
  rw [hleft,Nat.mul_mod,hr] at h7
  have hPlt := Nat.mod_lt P (by decide : 0<7)
  omega

#print axioms eliminate_far
#print axioms far_cancellation
end BB6.Agent2F321AlternatingBudget

namespace BB6.Agent2F321AlternatingBudget
set_option maxHeartbeats 150000
private theorem pow_mono {a b : Nat} (h : a≤b) : 2^a≤2^b :=
  Nat.pow_le_pow_right (by decide : 0<2) h

private theorem two_pow_mod7 (n : Nat) :
    2^n%7=1 ∨ 2^n%7=2 ∨ 2^n%7=4 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_mod]
    rcases ih with h|h|h <;> rw [h] <;> decide

/-- A second scale bound, in the complementary direction. The Far run
cannot consume the entire leading binary scale, even if its trailing
High run is short. -/
theorem far_scale {k c h r b u z U V W j : Nat}
    (hc : c=1∨c=2) (hr : 0<r) (hb : 0<b)
    (hu : 2≤u) (hz : 4≤z)
    (hU : 7*U+42*k+44=16*P k)
    (hlo : U+2≤V) (hhi : V+2<3*U)
    (hW : W=2^h*(c+3)) (hV : V=2^b*z)
    (hs : U+V=4^r*u+z+b)
    (hf : W+6*r+u=4^r*u+z)
    (hj : k+1≤2^j) :
    4*r<M k+b+2*j+32 := by
  obtain ⟨hbM,hrM,hsh⟩ := leading_scale hc hr hb hu hz hU hlo hhi hW hV hs hf
  let m := M k
  let p := P k
  let T := 2^b
  let R := 4^r
  let G := 2^(min (2*r) m)
  let B := 512*(k+1)
  let l := 42*k+44+7*b
  have hm : m=24*k+21 := rfl
  have hp : p=2^m := rfl
  have hRp : R=2^(2*r) := by dsimp [R]; rw [Nat.pow_mul]
  have hT : 1≤T := Nat.two_pow_pos b
  have hR : 1≤R := Nat.pow_pos (by decide)
  have hG : 0<G := Nat.two_pow_pos _
  have hB : 0<B := by dsimp [B]; omega
  have hGP : G∣p := Nat.pow_dvd_pow 2 (Nat.min_le_right _ _)
  have hGR : G∣R := by rw [hRp]; exact Nat.pow_dvd_pow 2 (Nat.min_le_left _ _)
  have hRG : R≤4*G := by
    have hh : 2*r≤min (2*r) m+2 := by omega
    have hh' := pow_mono hh
    rw [Nat.pow_add,show (2:Nat)^2=4 by decide] at hh'
    rw [hRp]
    simpa [G,Nat.mul_comm] using hh'
  obtain ⟨C,hWC⟩ : ∃ C, W=C*p := by
    rcases hsh with ⟨rfl,hh|hh⟩|⟨rfl,hh⟩
    · exact ⟨4,by rw [hh,←hp] at hW; omega⟩
    · exact ⟨8,by rw [hh,Nat.pow_succ,←hp] at hW; omega⟩
    · exact ⟨5,by rw [hh,←hp] at hW; omega⟩
  change 7*U+42*k+44=16*p at hU
  change V=T*z at hV
  change U+V=R*u+z+b at hs
  change W+6*r+u=R*u+z at hf
  have hRu : R*u<10*p := by omega
  have he := eliminate_far hT hR (rfl : l=42*k+44+7*b) hU hV hWC hs hf
  have hsmall : 42*r≤B ∧ l≤B := by
    change 2*r≤m+2 at hrM
    change b≤m at hbM
    dsimp [B,l]
    omega
  have hp7 : p%7≠0 := by
    rw [hp]
    rcases two_pow_mod7 m with h|h|h <;> omega
  by_cases hgood : 4*r<M k+b+2*j+32
  · exact hgood
  exfalso
  change ¬4*r<m+b+2*j+32 at hgood
  have hBpow : B≤2^(9+j) := by
    dsimp [B]
    rw [Nat.pow_add,show (2:Nat)^9=512 by decide]
    exact Nat.mul_le_mul_left _ hj
  have hbig : 1024*p*T*B≤R*R := by
    have hh := Nat.mul_le_mul_left (1024*p*T) hBpow
    have he : 1024*p*T*2^(9+j)=2^(m+b+j+19) := by
      calc
        1024*p*T*2^(9+j)=2^10*2^m*2^b*2^(9+j) := by rw [hp]
        _=2^(m+b+j+19) := by rw [←Nat.pow_add 2 10 m,←Nat.pow_add 2 (10+m) b,←Nat.pow_add 2 (10+m+b) (9+j),show 10+m+b+(9+j)=m+b+j+19 by omega]
    rw [he] at hh
    have hh' := pow_mono (show m+b+j+19≤2*r+2*r by omega)
    rw [Nat.pow_add 2 (2*r) (2*r),←hRp] at hh'
    exact Nat.le_trans hh hh'
  have hgexp : b+j+14≤min (2*r) m := by
    have hh : b+j+16≤2*r := by omega
    have hh' : 2*r≤m+2 := hrM
    omega
  have hBT : 16*B*T<G := by
    have hh := Nat.mul_le_mul_right T (Nat.mul_le_mul_left 16 hBpow)
    have hh0 : 16*2^(9+j)*T=2^(b+j+13) := by
      calc
        16*2^(9+j)*T=2^4*2^(9+j)*2^b := rfl
        _=2^(b+j+13) := by rw [←Nat.pow_add 2 4 (9+j),←Nat.pow_add 2 (4+(9+j)) b,show 4+(9+j)+b=b+j+13 by omega]
    rw [hh0] at hh
    have hh' := pow_mono hgexp
    have hlt : 2^(b+j+13)<2^(b+j+14) := by
      have h := Nat.two_pow_pos (b+j+13)
      calc
        2^(b+j+13)<2^(b+j+13)*2 := by omega
        _=2^(b+j+14) := by
          rw [←Nat.pow_succ,show b+j+13+1=b+j+14 by omega]
    exact Nat.lt_of_le_of_lt hh (Nat.lt_of_lt_of_le hlt hh')
  exact far_cancellation hT hG hB hGP hGR hRu hRG hbig hsmall hBT hp7 he

#print axioms far_scale
end BB6.Agent2F321AlternatingBudget
