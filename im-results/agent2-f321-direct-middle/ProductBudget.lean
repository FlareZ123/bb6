import FarBudget
import Lean.Elab.Tactic.Omega

set_option maxHeartbeats 0
namespace BB6.Agent2F321AlternatingBudget

/-- A joint-scale cancellation, stronger than treating the two block
lengths separately.  Either R divides T, or T divides R; in the latter
case the small remainders force exact equality W=R*u.  The three
permitted leading scales then miss the required dyadic ratio. -/
theorem product_cancel {R T P B G l r u z U V W C l0 b : Nat}
    (hT : 1≤T) (hR : 0<R) (hP : 0<P) (hB : 2≤B) (hlpos : 0<l)
    (hC : C=4∨C=5∨C=8)
    (hbig : 128*P≤R*T) (hBT : B*T≤P)
    (hRscale : R≤4*G) (hGP : G∣P) (hGR : G∣R)
    (hsmall : 42*r≤B/4 ∧ l≤B/8)
    (hPsmall : B≤P)
    (hU : 7*U+l0=16*P)
    (hl : l=l0+7*b)
    (hV : V=T*z) (hW : W=C*P)
    (hs : U+V=R*u+z+b)
    (hf : W+6*r+u=R*u+z)
    (hRu : R*u<10*P) (hTz : T*z<7*P)
    (hTP : T∣P)
    (hcases : R∣T ∨ T=R ∨ 2*T=R ∨ 4*T≤R) : False := by
  have hRB : 128*B≤R := by
    apply Nat.le_of_mul_le_mul_right (c:=T) _ (by omega)
    rw [show 128*B*T=128*(B*T) by ac_rfl]
    exact Nat.le_trans (Nat.mul_le_mul_left 128 hBT) hbig
  have hzR : 14*z<R := by
    apply Nat.lt_of_mul_lt_mul_right (a:=T)
    rw [show 14*z*T=14*(T*z) by ac_rfl]
    have h := Nat.mul_lt_mul_of_pos_left hTz (by decide : 0<14)
    omega
  rcases hcases with hdiv | hEq | hHalf | hQuarter
  · have hPdiv : R∣P := Nat.dvd_trans hdiv hTP
    have hL : 7*z+l< R := by omega
    have hLpos : 0<7*z+l := by omega
    have he : 7*z+l+7*(R*u)=16*P+7*(T*z) := by omega
    have hright : R∣16*P+7*(T*z) := Nat.dvd_add
      (Nat.dvd_mul_left_of_dvd hPdiv _) (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd hdiv _) _)
    rw [←he] at hright
    have hRuD : R∣7*(R*u) := Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right R u) 7
    have hd := (Nat.dvd_add_iff_left hRuD).mpr hright
    have h := Nat.le_of_dvd hLpos hd
    omega
  all_goals
    have hTR : T≤R := by omega
    have hRbig : 128*P≤R*R :=
      Nat.le_trans hbig (Nat.mul_le_mul_left R hTR)
    have huR : 8*u<R := by
      apply Nat.lt_of_mul_lt_mul_right (a:=R)
      rw [show 8*u*R=8*(R*u) by ac_rfl]
      have h := Nat.mul_lt_mul_of_pos_left hRu (by decide : 0<8)
      omega
    have huG : u+6*r<G := by omega
    have hzG : z<G := by omega
    have hGD : G∣W := by rw [hW]; exact Nat.dvd_mul_left_of_dvd hGP _
    have hGRu : G∣R*u := Nat.dvd_mul_right_of_dvd hGR _
    have he := congrArg (·%G) hf
    have h1 : W+6*r+u=W+(6*r+u) := by omega
    rw [h1,Nat.add_mod W (6*r+u) G,Nat.mod_eq_zero_of_dvd hGD,
        Nat.add_mod (R*u) z G,Nat.mod_eq_zero_of_dvd hGRu] at he
    simp only [Nat.zero_add,Nat.mod_mod] at he
    rw [Nat.mod_eq_of_lt (by omega : 6*r+u<G),Nat.mod_eq_of_lt hzG] at he
    have hWR : W=R*u := by omega
    have hbalance : 7*W+(7*u+l)=16*P+7*T*u+42*r*(T-1) := by
      have hv := congrArg (fun x : Nat => T*x) he
      simp only [Nat.mul_add] at hv
      have hs' := congrArg (fun x : Nat => 7*x) hs
      simp only [Nat.mul_add] at hs'
      rw [hV,show 7*(T*z)=7*T*z by ac_rfl,←hWR] at hs'
      have ht : T-1+1=T := by omega
      have htr := congrArg (fun x : Nat => x*(42*r)) ht
      rw [Nat.add_mul,Nat.one_mul] at htr
      have hv' := congrArg (fun x : Nat => 7*x) hv
      rw [Nat.mul_add,show 7*(T*(6*r))=T*(42*r) by
        calc
          7*(T*(6*r))=7*6*(T*r) := by ac_rfl
          _=T*(42*r) := by rw [show (7:Nat)*6=42 by decide]; ac_rfl,
        show 7*(T*u)=7*T*u by ac_rfl,show 7*(T*z)=7*T*z by ac_rfl] at hv'
      rw [show 42*r*(T-1)=(T-1)*(42*r) by ac_rfl]
      omega
    have huP : 14*u<P := by
      apply Nat.lt_of_mul_lt_mul_right (a:=R)
      rw [show 14*u*R=14*(R*u) by ac_rfl]
      have hh := Nat.mul_lt_mul_of_pos_left hRu (by decide : 0<14)
      have hr140 : 140≤R := by
        -- B is at least 1; the source application provides l and r large
        -- enough for this consequence from the low positive target part.
        omega
      have hh' := Nat.mul_le_mul_left P hr140
      omega
    have hE : 7*u+l<P := by omega
    have hF : 42*r*(T-1)<P := by
      have h := Nat.mul_le_mul_right (T-1) hsmall.1
      have h' := Nat.mul_le_mul_left (B/4) (show T-1≤T by omega)
      have h'' := Nat.mul_le_mul_right T (show 4*(B/4)≤B by omega)
      rw [show 4*(B/4)*T=4*((B/4)*T) by ac_rfl] at h''
      omega
  · have ht : T*u=W := by rw [hEq,←hWR]
    rw [show 7*T*u=7*(T*u) by ac_rfl,ht] at hbalance
    omega
  · have ht : 2*(T*u)=W := by
      rw [show 2*(T*u)=2*T*u by ac_rfl,hHalf,←hWR]
    rw [show 7*T*u=7*(T*u) by ac_rfl] at hbalance
    rcases hC with rfl|rfl|rfl <;> omega
  · have ht : 4*(T*u)≤W := by
      rw [show 4*(T*u)=4*T*u by ac_rfl,hWR]
      exact Nat.mul_le_mul_right u hQuarter
    rw [show 7*T*u=7*(T*u) by ac_rfl] at hbalance
    rcases hC with rfl|rfl|rfl <;> omega

#print axioms product_cancel
end BB6.Agent2F321AlternatingBudget

namespace BB6.Agent2F321AlternatingBudget
set_option maxHeartbeats 150000
private theorem pow_mono {a b : Nat} (h : a≤b) : 2^a≤2^b :=
  Nat.pow_le_pow_right (by decide : 0<2) h

private theorem k_power (k : Nat) : k+1≤2^k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

private theorem budget_pow (k : Nat) : 2048*(k+2)≤2^(4*(k+1)+8) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 4*(k+1+1)+8=(4*(k+1)+8)+4 by omega,Nat.pow_add,
      show (2:Nat)^4=16 by decide]
    omega

/-- For every positive dangerous parameter, the combined binary loss
of the Far block and the trailing High block is strictly less than
the leading scale plus seven bits. -/
theorem product_scale {k c h r b u z U V W : Nat}
    (hk : 1≤k) (hc : c=1∨c=2) (hr : 0<r) (hb : 0<b)
    (hu : 2≤u) (hz : 4≤z)
    (hU : 7*U+42*k+44=16*P k)
    (hlo : U+2≤V) (hhi : V+2<3*U)
    (hW : W=2^h*(c+3)) (hV : V=2^b*z)
    (hs : U+V=4^r*u+z+b)
    (hf : W+6*r+u=4^r*u+z) :
    2*r+b<M k+7 := by
  obtain ⟨hbM,hrM,hsh⟩ := leading_scale hc hr hb hu hz hU hlo hhi hW hV hs hf
  have hbHalf := trailing_scale hc hr hb hu hz hU hlo hhi hW hV hs hf (k_power k)
  let m := M k
  let p := P k
  let T := 2^b
  let R := 4^r
  let G := 2^(min (2*r) m)
  let B := 2048*(k+1)
  let l := 42*k+44+7*b
  have hm : m=24*k+21 := rfl
  have hp : p=2^m := rfl
  have hRp : R=2^(2*r) := by dsimp [R]; rw [Nat.pow_mul]
  have hT : 1≤T := Nat.two_pow_pos b
  have hR : 0<R := Nat.pow_pos (by decide)
  have hp0 : 0<p := Nat.pow_pos (by decide)
  have hB : 2≤B := by dsimp [B]; omega
  have hlpos : 0<l := by dsimp [l]; omega
  have hGP : G∣p := Nat.pow_dvd_pow 2 (Nat.min_le_right _ _)
  have hGR : G∣R := by rw [hRp]; exact Nat.pow_dvd_pow 2 (Nat.min_le_left _ _)
  have hRG : R≤4*G := by
    have hh : 2*r≤min (2*r) m+2 := by omega
    have hh' := pow_mono hh
    rw [Nat.pow_add,show (2:Nat)^2=4 by decide] at hh'
    rw [hRp]
    simpa [G,Nat.mul_comm] using hh'
  obtain ⟨C,hC,hWC⟩ : ∃ C, (C=4∨C=5∨C=8) ∧ W=C*p := by
    rcases hsh with ⟨rfl,hh|hh⟩|⟨rfl,hh⟩
    · exact ⟨4,Or.inl rfl,by rw [hh,←hp] at hW; omega⟩
    · exact ⟨8,Or.inr (Or.inr rfl),by rw [hh,Nat.pow_succ,←hp] at hW; omega⟩
    · exact ⟨5,Or.inr (Or.inl rfl),by rw [hh,←hp] at hW; omega⟩
  change 7*U+42*k+44=16*p at hU
  change V=T*z at hV
  change U+V=R*u+z+b at hs
  change W+6*r+u=R*u+z at hf
  have hRu : R*u<10*p := by omega
  have hTz : T*z<7*p := by omega
  have hsmall : 42*r≤B/4 ∧ l≤B/8 := by
    change 2*r≤m+2 at hrM
    change b≤m at hbM
    dsimp [B,l]
    omega
  have hBT : B*T≤p := by
    have hBpow : B≤2^(4*k+8) := by
      obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hk
      subst k
      simpa [B,show 1+v+1=v+2 by omega,show 1+v=v+1 by omega] using budget_pow v
    have hh := Nat.mul_le_mul_right T hBpow
    have hbound : b+4*k+8≤m := by omega
    have hpw := pow_mono hbound
    rw [show b+4*k+8=(4*k+8)+b by omega,Nat.pow_add] at hpw
    exact Nat.le_trans hh hpw
  have hBP : B≤p := by
    have hh := Nat.mul_le_mul_left B hT
    rw [Nat.mul_one] at hh
    exact Nat.le_trans hh hBT
  have hTP : T∣p := Nat.pow_dvd_pow 2 hbM
  have hcases : R∣T ∨ T=R ∨ 2*T=R ∨ 4*T≤R := by
    rw [hRp]
    by_cases hle : 2*r≤b
    · exact Or.inl (Nat.pow_dvd_pow 2 hle)
    right; right
    by_cases he : 2*r=b+1
    · left; rw [he,Nat.pow_succ,Nat.mul_comm]
    · right
      have hh := pow_mono (show b+2≤2*r by omega)
      rw [Nat.pow_add,show (2:Nat)^2=4 by decide,Nat.mul_comm] at hh
      exact hh
  by_cases hgood : 2*r+b<M k+7
  · exact hgood
  exfalso
  have hbig : 128*p≤R*T := by
    have hh := pow_mono (show m+7≤2*r+b by omega)
    rw [Nat.pow_add 2 m 7, Nat.pow_add 2 (2*r) b,show (2:Nat)^7=128 by decide,
      Nat.mul_comm (2^m) 128,←hRp] at hh
    exact hh
  exact product_cancel hT hR hp0 hB hlpos hC hbig hBT hRG hGP hGR hsmall hBP
    hU (rfl : l=42*k+44+7*b) hV hWC hs hf hRu hTz hTP hcases

#print axioms product_scale
end BB6.Agent2F321AlternatingBudget
