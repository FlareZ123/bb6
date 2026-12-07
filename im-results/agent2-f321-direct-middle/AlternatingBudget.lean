import Lean
import Lean.Elab.Tactic.Omega

set_option maxHeartbeats 0
namespace BB6.Agent2F321AlternatingBudget

/-- Arithmetic cancellation for an arbitrary positive Far-block scale R.
The common divisor argument handles R near the trailing High scale T,
where simple low-part cancellation alone is not applicable. -/
theorem cancellation
    {T R P B l L z q Q : Nat}
    (hT : 0<T) (hR : 0<R) (hP : 0<P) (hB : 0<B)
    (hl : 0<l) (hL : L≤B)
    (hscale : T*z<7*P)
    (hbig : 128*P*B≤T*T) (hlbig : 2*B*l<T)
    (hTP : T∣P) (hcom : R∣T ∨ T∣R)
    (hq : q%3=0) (hQ : Q%3≠0) (hP3 : P%3≠0)
    (he : 7*z+l+T*(7*q*z)=Q*P+R*L) : False := by
  let A := 7*z+l
  have hApos : 0<A := by dsimp [A]; omega
  have h128 : 128*P≤T*T := by
    have hh := Nat.mul_le_mul_left (128*P) (show 1≤B by omega)
    rw [Nat.mul_one] at hh
    exact Nat.le_trans hh hbig
  have hzT : 14*z<T := by
    apply Nat.lt_of_mul_lt_mul_right (c:=T)
    have hh := Nat.mul_lt_mul_of_pos_left hscale (by decide : 0<14)
    have h1 : (14*z)*T=14*(T*z) := by ac_rfl
    rw [h1]
    omega
  have hlT : 2*l<T := by
    have hh := Nat.mul_le_mul_right (2*l) (show 1≤B by omega)
    rw [Nat.one_mul,show B*(2*l)=2*B*l by ac_rfl] at hh
    exact Nat.lt_of_le_of_lt hh hlbig
  have hAT : A<T := by dsimp [A]; omega
  change A+T*(7*q*z)=Q*P+R*L at he
  by_cases hs : R*B<T
  · have hRL : R*L<T := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left R hL) hs
    have hd : T∣Q*P := by
      obtain ⟨v,hv⟩ := hTP
      exact ⟨Q*v,by rw [hv]; ac_rfl⟩
    obtain ⟨v,hv⟩ := hd
    rw [hv] at he
    have hm := congrArg (fun x : Nat => x%T) he
    have heq : A=R*L := by
      simpa [Nat.add_mod,Nat.mul_mod,Nat.mod_eq_of_lt hAT,
        Nat.mod_eq_of_lt hRL] using hm
    have hcancel : T*(7*q*z)=Q*P := by rw [hv]; omega
    have h3 := congrArg (fun x : Nat => x%3) hcancel
    rw [Nat.mul_mod T (7*q*z) 3, Nat.mul_mod (7*q) z 3,
      Nat.mul_mod 7 q 3, hq] at h3
    simp only [Nat.mul_zero, Nat.zero_mod, Nat.zero_mul, Nat.mod_mod] at h3
    rw [Nat.mul_mod Q P 3] at h3
    have hq1 : Q%3=1 ∨ Q%3=2 := by have := Nat.mod_lt Q (by decide : 0<3); omega
    have hp1 : P%3=1 ∨ P%3=2 := by have := Nat.mod_lt P (by decide : 0<3); omega
    rcases hq1 with hh|hh <;> rcases hp1 with hp|hp <;> rw [hh,hp] at h3 <;> omega
  · have htr : T≤R*B := by omega
    have hRT : 128*P≤R*T := by
      apply Nat.le_of_mul_le_mul_right (c:=B) _ hB
      have hh := Nat.mul_le_mul_right T htr
      rw [show (R*B)*T=(R*T)*B by ac_rfl] at hh
      exact Nat.le_trans hbig hh
    have hzR : 14*z<R := by
      apply Nat.lt_of_mul_lt_mul_right (c:=R)
      have hh := Nat.mul_lt_mul_of_pos_left hscale (by decide : 0<14)
      rw [show (14*z)*T=14*(T*z) by ac_rfl]
      omega
    have hlR : 2*l<R := by
      apply Nat.lt_of_mul_lt_mul_right (c:=R)
      rw [show (2*l)*B=2*B*l by ac_rfl]
      exact Nat.lt_of_lt_of_le hlbig htr
    have hAR : A<R := by dsimp [A]; omega
    have impossible (d : Nat) (hdT : d∣T) (hdP : d∣P) (hdR : d∣R)
        (hdA : A<d) : False := by
      have hleft : d∣T*(7*q*z) := Nat.dvd_mul_right_of_dvd hdT _
      have hright : d∣Q*P+R*L := Nat.dvd_add
        (Nat.dvd_mul_left_of_dvd hdP _) (Nat.dvd_mul_right_of_dvd hdR _)
      rw [←he] at hright
      have ha : d∣A := (Nat.dvd_add_iff_left hleft).mpr hright
      have := Nat.le_of_dvd hApos ha
      omega
    rcases hcom with hrt|htr
    · exact impossible R hrt (Nat.dvd_trans hrt hTP) (Nat.dvd_refl _) hAR
    · exact impossible T (Nat.dvd_refl _) hTP htr hAT

#print axioms cancellation
end BB6.Agent2F321AlternatingBudget

namespace BB6.Agent2F321AlternatingBudget
theorem eliminate {T R P l0 l r b u z U V W q Q C : Nat}
    (hqr : q+1=R) (hl : l=l0+7*b)
    (hU : 7*U+l0=16*P)
    (hV : V=T*z) (hW : W=C*P)
    (hQ : Q+16*q=7*R*C)
    (hs : U+V=R*u+z+b)
    (hf : W+6*r+u=R*u+z) :
    7*z+l+T*(7*q*z)=Q*P+R*(l+42*r) := by
  have e1 : q*u+z=W+6*r := by
    have he := congrArg (fun x : Nat => x*u) hqr
    rw [Nat.add_mul,Nat.one_mul] at he
    omega
  have e2 : q*U+q*V+z=R*W+6*R*r+q*b := by
    have h1 := congrArg (fun x : Nat => q*x) hs
    have h2 := congrArg (fun x : Nat => R*x) e1
    have h3 := congrArg (fun x : Nat => x*z) hqr
    simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul] at h1 h2 h3
    rw [show q*(R*u)=R*(q*u) by ac_rfl] at h1
    rw [show R*(6*r)=6*R*r by ac_rfl] at h2
    omega
  have h1 := congrArg (fun x : Nat => 7*x) e2
  have h2 := congrArg (fun x : Nat => q*x) hU
  have h3 := congrArg (fun x : Nat => x*P) hQ
  have h4 := congrArg (fun x : Nat => x*l) hqr
  have h5 := congrArg (fun x : Nat => q*x) hl
  simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul] at h1 h2 h3 h4 h5
  rw [hV,hW] at h1
  rw [show 7*(q*U)=q*(7*U) by ac_rfl,
      show 7*(q*(T*z))=T*(7*q*z) by ac_rfl,
      show 7*(R*(C*P))=7*R*C*P by ac_rfl,
      show 7*(6*R*r)=R*(42*r) by
        calc
          7*(6*R*r)=7*6*(R*r) := by ac_rfl
          _=R*(42*r) := by rw [show (7:Nat)*6=42 by decide]; ac_rfl,
      show 7*(q*b)=q*(7*b) by ac_rfl] at h1
  rw [show q*(16*P)=16*q*P by ac_rfl] at h2
  rw [Nat.mul_add]
  omega

#print axioms eliminate
end BB6.Agent2F321AlternatingBudget

namespace BB6.Agent2F321AlternatingBudget
set_option maxHeartbeats 150000

def M (k : Nat) : Nat := 24*k+21
def P (k : Nat) : Nat := 2^M k

private theorem scale_large (k : Nat) : 100*(M k+1)<P k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hm : M (k+1)=M k+24 := by simp [M]; omega
    unfold P at *
    rw [hm,Nat.pow_add,show (2:Nat)^24=16777216 by decide]
    unfold M at *
    omega

private theorem power_mono {a b : Nat} (h : a≤b) : 2^a≤2^b :=
  Nat.pow_le_pow_right (by decide : 0<2) h

/-- Exact initial-scale restriction for one arbitrary Far block between
two nonempty High blocks.  No hypothesis on the incoming root phase parity. -/
theorem leading_scale {k c h r b u z U V W : Nat}
    (hc : c=1∨c=2) (hr : 0<r) (hb : 0<b)
    (hu : 2≤u) (hz : 4≤z)
    (hU : 7*U+42*k+44=16*P k)
    (hlo : U+2≤V) (hhi : V+2<3*U)
    (hW : W=2^h*(c+3)) (hV : V=2^b*z)
    (hs : U+V=4^r*u+z+b)
    (hf : W+6*r+u=4^r*u+z) :
    b≤M k ∧ 2*r≤M k+2 ∧
      ((c=1 ∧ (h=M k ∨ h=M k+1)) ∨ (c=2 ∧ h=M k)) := by
  let m := M k
  let p := P k
  have hm : m=24*k+21 := rfl
  have hp : p=2^m := rfl
  change 7*U+42*k+44=16*p at hU
  have hlarge : 100*(m+1)<p := scale_large k
  have hVmax : V<7*p := by omega
  have hsum : U+V<10*p := by omega
  have hR : 4≤4^r := by
    have hh := Nat.pow_le_pow_right (by decide : 0<4) (show 1≤r by omega)
    simpa using hh
  have h2R : 2*4^r<10*p := by
    have hh := Nat.mul_le_mul_left (4^r) hu
    omega
  have hrbound : 2*r≤m+2 := by
    by_cases hgood : 2*r≤m+2
    · exact hgood
    exfalso
    have hpow := power_mono (show m+3≤2*r by omega)
    rw [Nat.pow_add,show (2:Nat)^3=8 by decide, Nat.pow_mul] at hpow
    change 2^m*8≤4^r at hpow
    rw [←hp] at hpow
    omega
  have hbbound : b≤m := by
    by_cases hgood : b≤m
    · exact hgood
    exfalso
    have hpow := power_mono (show m+1≤b by omega)
    rw [Nat.pow_succ,←hp] at hpow
    have hh := Nat.mul_le_mul hpow hz
    rw [←hV] at hh
    omega
  have h4u : 4*u≤U+V := by
    have hh := Nat.mul_le_mul_right u hR
    omega
  have hWlo : 3*p<W := by omega
  have hWhi : W<10*p := by omega
  have hle : m≤h := by
    by_cases hgood : m≤h
    · exact hgood
    exfalso
    have hpow := power_mono (show h+1≤m by omega)
    rw [Nat.pow_succ,←hp] at hpow
    rcases hc with rfl|rfl <;> omega
  have hge : h≤m+1 := by
    by_cases hgood : h≤m+1
    · exact hgood
    exfalso
    have hpow := power_mono (show m+2≤h by omega)
    rw [Nat.pow_add,show (2:Nat)^2=4 by decide,←hp] at hpow
    rcases hc with rfl|rfl <;> omega
  refine ⟨hbbound,hrbound,?_⟩
  rcases hc with rfl|rfl
  · left; omega
  · right
    have heq : h=m := by
      by_cases hgood : h=m
      · exact hgood
      exfalso
      have hh : h=m+1 := by omega
      rw [hh,Nat.pow_succ,←hp] at hW
      omega
    exact ⟨rfl,heq⟩

private theorem two_pow_mod3 (n : Nat) : 2^n%3=1 ∨ 2^n%3=2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_mod]
    rcases ih with h|h <;> rw [h] <;> decide

private theorem four_pow_mod3 (n : Nat) : 4^n%3=1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ,Nat.mul_mod,ih]

private theorem k_power (k : Nat) : k+1≤2^k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

/-- Uniform bound for the trailing High block, with arbitrary positive
Far run length.  The logarithmic term is independent of r. -/
theorem trailing_scale {k c h r b u z U V W j : Nat}
    (hc : c=1∨c=2) (hr : 0<r) (hb : 0<b)
    (hu : 2≤u) (hz : 4≤z)
    (hU : 7*U+42*k+44=16*P k)
    (hlo : U+2≤V) (hhi : V+2<3*U)
    (hW : W=2^h*(c+3)) (hV : V=2^b*z)
    (hs : U+V=4^r*u+z+b)
    (hf : W+6*r+u=4^r*u+z)
    (hj : k+1≤2^j) :
    2*b<M k+18+j := by
  have ⟨hbM,hrM,hsh⟩ := leading_scale hc hr hb hu hz hU hlo hhi hW hV hs hf
  let m := M k
  let p := P k
  let T := 2^b
  let R := 4^r
  let q := R-1
  let l := 42*k+44+7*b
  let B := 2048*(k+1)
  have hm : m=24*k+21 := rfl
  have hp : p=2^m := rfl
  have hR : 0<R := Nat.pow_pos (by decide)
  have hqR : q+1=R := by dsimp [q]; omega
  have hT : 0<T := Nat.pow_pos (by decide)
  have hp0 : 0<p := Nat.pow_pos (by decide)
  have hR3 : R%3=1 := four_pow_mod3 r
  have hq3 : q%3=0 := by omega
  have hp3 : p%3≠0 := by
    rw [hp]
    rcases two_pow_mod3 m with h|h <;> omega
  obtain ⟨C,hC,hWC⟩ : ∃ C, (C=4∨C=5∨C=8) ∧ W=C*p := by
    rcases hsh with ⟨rfl,hh|hh⟩|⟨rfl,hh⟩
    · exact ⟨4,Or.inl rfl,by rw [hh,←hp] at hW; omega⟩
    · exact ⟨8,Or.inr (Or.inr rfl),by rw [hh,Nat.pow_succ,←hp] at hW; omega⟩
    · exact ⟨5,Or.inr (Or.inl rfl),by rw [hh,←hp] at hW; omega⟩
  let Q := 7*R*C-16*q
  have hQ : Q+16*q=7*R*C := by
    dsimp [Q]
    rcases hC with rfl|rfl|rfl <;> omega
  have hQ3 : Q%3≠0 := by
    have hh : (Q+16*q)%3=(7*R*C)%3 := congrArg (·%3) hQ
    rw [Nat.add_mod Q (16*q) 3,Nat.mul_mod 16 q 3,hq3,
      Nat.mul_mod (7*R) C 3,Nat.mul_mod 7 R 3,hR3] at hh
    rcases hC with rfl|rfl|rfl <;> simp at hh <;> omega
  change 7*U+42*k+44=16*p at hU
  change V=T*z at hV
  change U+V=R*u+z+b at hs
  change W+6*r+u=R*u+z at hf
  have hVmax : T*z<7*p := by omega
  have hL : l+42*r≤B := by
    change b≤m at hbM
    change 2*r≤m+2 at hrM
    dsimp [l,B]
    omega
  have hl : 0<l := by dsimp [l]; omega
  have hB : 0<B := by dsimp [B]; omega
  have hTP : T∣p := Nat.pow_dvd_pow 2 hbM
  have hRpow : R=2^(2*r) := by dsimp [R]; rw [Nat.pow_mul]
  have hcom : R∣T∨T∣R := by
    rw [hRpow]
    rcases Nat.le_total (2*r) b with h|h
    · exact Or.inl (Nat.pow_dvd_pow 2 h)
    · exact Or.inr (Nat.pow_dvd_pow 2 h)
  have e3 : 7*z+l+T*(7*q*z)=Q*p+R*(l+42*r) :=
    eliminate hqR (rfl : l=42*k+44+7*b) hU hV hWC hQ hs hf
  by_cases hgood : 2*b<M k+18+j
  · exact hgood
  exfalso
  change ¬2*b<m+18+j at hgood
  have hbig : 128*p*B≤T*T := by
    have hbpow : B≤2^(11+j) := by
      dsimp [B]
      rw [Nat.pow_add,show (2:Nat)^11=2048 by decide]
      exact Nat.mul_le_mul_left _ hj
    have hh := Nat.mul_le_mul_left (128*p) hbpow
    have he : 128*p*2^(11+j)=2^(m+18+j) := by
      calc
        128*p*2^(11+j)=2^7*2^m*2^(11+j) := by rw [hp]
        _=2^(m+18+j) := by rw [←Nat.pow_add 2 7 m,←Nat.pow_add 2 (7+m) (11+j),show 7+m+(11+j)=m+18+j by omega]
    rw [he] at hh
    have hh' := power_mono (show m+18+j≤b+b by omega)
    rw [Nat.pow_add 2 b b] at hh'
    exact Nat.le_trans hh hh'
  have hlbig : 2*B*l<T := by
    have hbb : 2*k+20≤b := by omega
    have hk := k_power k
    have hBup : B≤2048*2^k := Nat.mul_le_mul_left _ hk
    have hlup : l<256*2^k := by dsimp [l]; omega
    have hprod : B*l<(2048*2^k)*(256*2^k) :=
      Nat.mul_lt_mul_of_le_of_lt hBup hlup (by have := Nat.two_pow_pos k; omega)
    have hprod2 := Nat.mul_lt_mul_of_pos_left hprod (by decide : 0<2)
    have hpow := power_mono hbb
    have he : 2*((2048*2^k)*(256*2^k))=2^(2*k+20) := by
      rw [show 2*k+20=k+k+20 by omega,Nat.pow_add,Nat.pow_add,
        show (2:Nat)^20=1048576 by decide]
      calc
        2*(2048*2^k*(256*2^k))=(2*2048*256)*(2^k*2^k) := by ac_rfl
        _=2^k*2^k*1048576 := by rw [show (2:Nat)*2048*256=1048576 by decide]; ac_rfl
    rw [he] at hprod2
    exact Nat.lt_of_lt_of_le (by simpa [Nat.mul_assoc] using hprod2) hpow
  exact cancellation hT hR hp0 hB hl hL hVmax hbig hlbig hTP hcom hq3 hQ3 hp3 e3

#print axioms leading_scale
#print axioms trailing_scale
end BB6.Agent2F321AlternatingBudget
