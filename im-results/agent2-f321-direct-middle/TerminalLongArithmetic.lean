import LongParametric
import WordDyadic
namespace BB6.Agent2F321LongTail
open BB6.Agent2F321WordAffine

private theorem p2mono {n m : Nat} (h : n≤m) :
    (2:Int)^n≤2^m := by
  exact_mod_cast Nat.pow_le_pow_right (by decide : 0<2) h

private theorem p2dvd {n m : Nat} (h : n≤m) :
    (2:Int)^n∣2^m := by
  refine ⟨2^(m-n),?_⟩
  rw [←Int.pow_add]
  congr 1
  omega

private theorem odd_pow'' {a : Int} (ha : a%2=1) (t : Nat) :
    a^t%2=1 := by
  induction t with
  | zero => simp
  | succ t ih => rw [Int.pow_succ,Int.mul_emod,ih,ha]; decide

private theorem two_pow_ge {a : Int} (ha : 2≤a) (t : Nat) :
    (2:Int)^t≤a^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Int.pow_succ,Int.pow_succ]
    have h := Int.mul_le_mul_of_nonneg_right ih (by omega : 0≤a)
    have h' := Int.mul_le_mul_of_nonneg_left ha (Int.pow_nonneg (n:=2) (m:=t) (by decide))
    omega

private theorem four_ge_linear (g : Nat) : 4*(g:Int)≤(2:Int)^(2*g) := by
  induction g with
  | zero => decide
  | succ g ih =>
    rw [show 2*(g+1)=2*g+2 by omega,Int.pow_add,show (2:Int)^2=4 by decide]
    have hp : 1≤(2:Int)^(2*g) := by have := Int.pow_pos (n:=2) (m:=2*g) (by decide); omega
    omega

/-- After stripping a nonempty terminal Far block, the reduced low
term is small relative to the reduced target exponent, uniformly in g. -/
theorem reduced_low_bound {k g M : Nat} {L : Int}
    (hg : 1≤g) (hM : 3≤M) (hm : M+2*g=24*k+21)
    (hL : (2:Int)^(2*g)*L=42*(k:Int)+44) :
    0<L ∧ L<3*(M:Int) := by
  let G : Int := 2^(2*g)
  change G*L=42*(k:Int)+44 at hL
  have hG : 0<G := Int.pow_pos (by decide)
  have hG4 : 4*(g:Int)≤G := four_ge_linear g
  have hL0 : 0<L := by
    by_cases h : L≤0
    · have h' := Int.mul_nonpos_of_nonneg_of_nonpos (show 0≤G by omega) h
      omega
    · omega
  constructor
  · exact hL0
  · by_cases h : L<3*(M:Int)
    · exact h
    · have h1 := Int.mul_le_mul_of_nonneg_left (show 3*(M:Int)≤L by omega) (show 0≤G by omega)
      have h2 := Int.mul_le_mul_of_nonneg_right hG4 (show 0≤3*(M:Int) by omega)
      have h3 := Int.mul_le_mul_of_nonneg_left (show (3:Int)≤M by omega) (show 0≤(g:Int)-1 by omega)
      grind

/-- Cancellation of the odd tail coefficient makes the high split an
exact one-variable exponential relation rather than a dyadic fraction. -/
theorem terminal_high_factor {a C : Int} {g t δ : Nat} {x : Int}
    (ha : 0<a) (hao : a%2=1) (hC : 0≤C)
    (he : (16+7*C*2^(2*g)*a)*a^t=2^δ*x) :
    ∃ u : Int, 0<u ∧ 16+7*C*2^(2*g)*a=2^δ*u ∧ x=u*a^t := by
  have hp := Int.pow_pos (n:=a) (m:=t) ha
  have ho := odd_pow'' hao t
  have hd : (2:Int)^δ∣a^t*(16+7*C*2^(2*g)*a) := by
    refine ⟨x,?_⟩
    rw [Int.mul_comm]
    exact he
  obtain ⟨u,hu⟩ := cancel_odd_int (by omega : 0≤a^t) ho hd
  refine ⟨u,?_,hu,?_⟩
  · have hh := Int.mul_nonneg hC (show 0≤(2:Int)^(2*g) by have := Int.pow_pos (n:=2) (m:=2*g) (by decide); omega)
    have hh' := Int.mul_nonneg hh (show 0≤a by omega)
    have hc : 0<16+7*C*2^(2*g)*a := by rw [show 7*C*2^(2*g)*a=7*((C*2^(2*g))*a) by ac_rfl]; omega
    have h2 := Int.pow_pos (n:=2) (m:=δ) (by decide)
    by_cases hn : u≤0
    · have := Int.mul_nonpos_of_nonneg_of_nonpos (show 0≤(2:Int)^δ by omega) hn
      omega
    · omega
  · rw [hu,Int.mul_assoc] at he
    exact (Int.eq_of_mul_eq_mul_left (by have := Int.pow_pos (n:=2) (m:=δ) (by decide); omega) he).symm

/-- The extra terminal Far block eliminates the low-remainder branch
for both admissible leading scales. No valuation cutoff is assumed. -/
theorem terminal_root_high {m b r g : Nat} {C a f L B : Int}
    (hg : 1≤g) (hm : 3≤m) (hmo : m%2=1) (hb : b%2=0)
    (hn : 3≤b+2*r) (hC : C=5∨C=8) (ha : 0<a) (hao : a%2=1)
    (hB : B%8≠0) (hBe : B%2=0)
    (he : 7*(2^(b+2*r)-a)*B=
      (16+7*2^(b+2*r)*C*2^(2*g))*2^m+42*(r:Int)*a-(L+7*f))
    (hsplit :
      let n := b+2*r
      let t := m/n
      let s := m%n
      let K := (16+7*C*2^(2*g)*a)*a^t
      let T := L+7*f
      K*2^s+42*(r:Int)*a=T ∨
      ∃ x, 0≤x ∧ x≤K ∧ K*2^s=2^n*x ∧ a*(42*(r:Int)+x)=T) :
    let n := b+2*r
    let t := m/n
    let s := m%n
    let δ := n-s
    1≤δ ∧ δ%2=1 ∧
    ∃ u : Int, 0<u ∧ u%2=0 ∧ u%8≠0 ∧
      16+7*C*2^(2*g)*a=2^δ*u ∧
      a*(42*(r:Int)+u*a^t)=L+7*f := by
  let n := b+2*r
  let t := m/n
  let s := m%n
  let δ := n-s
  let K := (16+7*C*2^(2*g)*a)*a^t
  let T := L+7*f
  have hn0 : 0<n := by omega
  have hs : s<n := Nat.mod_lt m hn0
  have hmt : n*t+s=m := Nat.div_add_mod m n
  have hn2 : n%2=0 := by dsimp [n]; omega
  have hnt : (n*t)%2=0 := by rw [Nat.mul_mod,hn2]; simp
  have hso : s%2=1 := by omega
  have hnr := root_remainder_nonzero (C:=C*2^(2*g)) hm hn hao hB (by
    rw [←Int.mul_assoc]; exact he)
  change ¬(8:Int)∣T-42*(r:Int)*a at hnr
  have hC0 : 0≤C := by omega
  have hG := Int.pow_pos (n:=2) (m:=2*g) (by decide)
  have hc : 0<16+7*C*2^(2*g)*a := by
    have hh := Int.mul_nonneg hC0 (show 0≤(2:Int)^(2*g) by omega)
    have hh' := Int.mul_nonneg hh (show 0≤a by omega)
    rw [show 7*C*2^(2*g)*a=7*((C*2^(2*g))*a) by ac_rfl]
    omega
  have hK0 : 0<K := Int.mul_pos hc (Int.pow_pos ha)
  have hT2 : T%2=0 := by
    have hd := p2dvd (show 1≤m by omega)
    obtain ⟨z,hz⟩ := hd
    change (2:Int)^m=2*z at hz
    obtain ⟨w,hw⟩ := Int.dvd_iff_emod_eq_zero.mpr hBe
    rw [hz,hw] at he
    have hh : T=2*((16+7*2^n*C*2^(2*g))*z+21*(r:Int)*a-7*(2^n-a)*w) := by dsimp [T]; grind
    omega
  change K*2^s+42*(r:Int)*a=T ∨
      ∃ x, 0≤x ∧ x≤K ∧ K*2^s=2^n*x ∧ a*(42*(r:Int)+x)=T at hsplit
  rcases hsplit with hlo|⟨x,hx0,hxK,hKx,hhi⟩
  · exfalso
    apply hnr
    have hG4 : (4:Int)∣2^(2*g) := p2dvd (show 2≤2*g by omega)
    obtain ⟨G,hG'⟩ := hG4
    have hS2 : (2:Int)∣2^s := p2dvd (show 1≤s by omega)
    obtain ⟨S,hS⟩ := hS2
    rw [←hlo,Int.add_sub_cancel]
    refine ⟨(4+7*C*G*a)*a^t*S,?_⟩
    dsimp [K]
    rw [hG',hS]
    grind
  · have hp : (2:Int)^n=2^s*2^δ := by
      rw [←Int.pow_add]
      congr 1
      omega
    have hK' : K=2^δ*x := by
      rw [hp] at hKx
      have hx : (2:Int)^s*K=2^s*(2^δ*x) := by grind
      exact Int.eq_of_mul_eq_mul_left (by have := Int.pow_pos (n:=2) (m:=s) (by decide); omega) hx
    obtain ⟨u,hu0,hu,hx⟩ := terminal_high_factor ha hao hC0 hK'
    have hx2 : x%2=0 := by
      have hh := congrArg (fun y : Int => y%2) hhi
      rw [Int.mul_emod,hao,hT2] at hh
      simp only [Int.one_mul] at hh
      omega
    have hu2 : u%2=0 := by
      rw [hx,Int.mul_emod,odd_pow'' hao] at hx2
      omega
    have hu8 : u%8≠0 := by
      intro h
      apply hnr
      obtain ⟨y,hy⟩ := Int.dvd_iff_emod_eq_zero.mpr h
      rw [←hhi,hx,hy]
      refine ⟨a*y*a^t,?_⟩
      grind
    change 1≤δ ∧ δ%2=1 ∧ ∃ u : Int, 0<u ∧ u%2=0 ∧ u%8≠0 ∧
      16+7*C*2^(2*g)*a=2^δ*u ∧ a*(42*(r:Int)+u*a^t)=T
    have hd : δ+s=n := by dsimp [δ]; omega
    refine ⟨by omega,by omega,u,hu0,hu2,hu8,hu,?_⟩
    rw [←hx]
    exact hhi


private theorem qpow_large {q : Int} (hq : 3≤q) {e : Nat} (he : 4≤e) :
    6*q*(e:Int)≤q^e := by
  induction e with
  | zero => omega
  | succ e ih =>
    by_cases h : e=3
    · subst e
      have hq2 := Int.mul_le_mul_of_nonneg_right hq (show 0≤q by omega)
      have hq3 := Int.mul_le_mul_of_nonneg_right (show 9≤q*q by omega) (show 0≤q by omega)
      have hq4 := Int.mul_le_mul_of_nonneg_right (show 27≤q*q*q by omega) (show 0≤q by omega)
      simp only [Int.pow_succ,Int.pow_zero,Int.one_mul]
      omega
    · have h1 := Int.mul_le_mul_of_nonneg_right (ih (by omega)) (show 0≤q by omega)
      have h2 := Int.mul_le_mul_of_nonneg_left hq (show 0≤6*q*(e:Int) from
        Int.mul_nonneg (by omega) (by omega))
      have h3 := Int.mul_le_mul_of_nonneg_left (show (e:Int)+1≤3*(e:Int) by omega) (show 0≤6*q by omega)
      rw [Int.pow_succ,Int.natCast_succ]
      rw [show (6*q*(e:Int))*3=6*q*(3*(e:Int)) by ac_rfl] at h2
      omega

/-- Exact parametric equation in the terminal-Far case. The factor 4^g
strengthens the exponent bound rather than weakening it. -/
theorem terminal_parametric {k g M b r t δ j : Nat} {q f L u : Int}
    (hg : 1≤g) (hM : 3≤M) (hm : M+2*g=24*k+21)
    (hL : (2:Int)^(2*g)*L=42*(k:Int)+44)
    (hr : 0<r) (hb : 2≤b) (hq : 3≤q) (hbq : (b:Int)≤q)
    (hwidth : 2^b≤2*q) (hf : f≤q)
    (hu : 2≤u) (hn : b+2*r≤4*r)
    (hδ : 1≤δ ∧ δ<b+2*r)
    (hM' : (b+2*r)*(t+1)=M+δ)
    (heq : q*(42*(r:Int)+u*q^t)=L+7*f)
    (hj : k+1≤2^j) :
    let G : Int := 2^(2*g)
    let e := t+1
    q≤(t:Int) ∧ e<j+7 ∧ 2^b≤2*(j+7) ∧
    12*G*q<(e:Int) ∧ G*q^e<42*(k:Int)+44 ∧
    14*(r:Int)*((e:Int)-12*G*q)=
      4*G*u*q^e-7*(b:Int)*(e:Int)-14*(g:Int)+7*(δ:Int)-29-28*G*f := by
  let G : Int := 2^(2*g)
  let e := t+1
  change G*L=42*(k:Int)+44 at hL
  have hG := Int.pow_pos (n:=2) (m:=2*g) (by decide)
  change 0<G at hG
  have hG4 : 4*(g:Int)≤G := four_ge_linear g
  have hLbd := reduced_low_bound hg hM hm hL
  have hpos := Int.pow_pos (n:=q) (m:=t) (by omega)
  have heq' : 42*(r:Int)*q+u*q^e=L+7*f := by
    dsimp [e]
    rw [Int.pow_succ]
    grind
  have hpow : 0<q^e := Int.pow_pos (by omega)
  have huq : 2*q^e≤u*q^e := Int.mul_le_mul_of_nonneg_right hu (by omega)
  have h35 : 35*(r:Int)*q<L := by
    have hh := Int.mul_le_mul_of_nonneg_right (show 1≤(r:Int) by omega) (show 0≤q by omega)
    rw [Int.one_mul] at hh
    rw [show 42*(r:Int)*q=42*((r:Int)*q) by ac_rfl] at heq'
    rw [show 35*(r:Int)*q=35*((r:Int)*q) by ac_rfl]
    omega
  have hnm : M<4*r*(t+1) := by
    have h1 := Nat.mul_le_mul_right (t+1) hn
    omega
  have hnm' : (M:Int)<4*(r:Int)*((t:Int)+1) := by exact_mod_cast hnm
  have hqt : q≤(t:Int) := by
    by_cases h : q≤(t:Int)
    · exact h
    · have hh := Int.mul_le_mul_of_nonneg_left (show (t:Int)+1≤q by omega) (show 0≤(r:Int) by omega)
      grind
  have he4 : 4≤e := by dsimp [e]; omega
  have hQ : G*q^e<42*(k:Int)+44 := by
    have hh := Int.mul_lt_mul_of_pos_left (show q^e<L by
      have hx := Int.mul_le_mul_of_nonneg_right (show 1≤(r:Int) by omega) (show 0≤q by omega)
      rw [Int.one_mul] at hx
      rw [show 42*(r:Int)*q=42*((r:Int)*q) by ac_rfl] at heq'
      omega) hG
    omega
  have hqL : q^e<42*(k:Int)+44 := by
    have hh := Int.mul_le_mul_of_nonneg_right (show 1≤G by omega) (show 0≤q^e by omega)
    simp at hh
    omega
  have hj' : (k:Int)+1≤2^j := by exact_mod_cast hj
  have h2e := two_pow_ge (show 2≤q by omega) e
  have he' : (2:Int)^e<2^(j+7) := by
    rw [Int.pow_add (2:Int) j 7,show (2:Int)^7=128 by decide]
    omega
  have hej : e<j+7 := by
    by_cases h : e<j+7
    · exact h
    · have hh := p2mono (show j+7≤e by omega)
      omega
  have hbe : 2^b≤2*(j+7) := by
    have hh : (2:Int)^b≤2*((j+7:Nat):Int) := by dsimp [e] at hej; omega
    exact_mod_cast hh
  have hM'' : ((b:Int)+2*(r:Int))*(e:Int)=(M:Int)+(δ:Int) := by
    dsimp [e]
    exact_mod_cast hM'
  have hex : 14*(r:Int)*((e:Int)-12*G*q)=
      4*G*u*q^e-7*(b:Int)*(e:Int)-14*(g:Int)+7*(δ:Int)-29-28*G*f := by
    have heqG := congrArg (fun x : Int => 4*G*x) heq'
    simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul] at heqG hM'' ⊢
    rw [show 4*G*L=4*(G*L) by ac_rfl,hL] at heqG
    rw [show 4*G*(42*(r:Int)*q)=168*((r:Int)*G*q) by grind,
        show 4*G*(u*q^e)=4*G*u*q^e by ac_rfl,
        show 4*G*(7*f)=28*G*f by grind] at heqG
    rw [show 2*(r:Int)*(e:Int)=2*((r:Int)*(e:Int)) by ac_rfl] at hM''
    rw [show 14*(r:Int)*(e:Int)=14*((r:Int)*(e:Int)) by ac_rfl,
        show 14*(r:Int)*(12*G*q)=168*((r:Int)*G*q) by grind,
        show 7*(b:Int)*(e:Int)=7*((b:Int)*(e:Int)) by ac_rfl]
    omega
  have hqpow := qpow_large hq he4
  have hnum : 0<4*G*u*q^e-7*(b:Int)*(e:Int)-14*(g:Int)+7*(δ:Int)-29-28*G*f := by
    have h1 := Int.mul_le_mul_of_nonneg_left huq (show 0≤4*G by omega)
    have h2 := Int.mul_le_mul_of_nonneg_left hqpow (show 0≤8*G by omega)
    have h3 := Int.mul_le_mul_of_nonneg_right hbq (show 0≤(e:Int) by omega)
    have h4 := Int.mul_le_mul_of_nonneg_left hf (show 0≤28*G by omega)
    have h5 := Int.mul_le_mul_of_nonneg_left (show 4≤(e:Int) by omega) (show 0≤G*q by exact Int.mul_nonneg (by omega) (by omega))
    have h6 := Int.mul_le_mul_of_nonneg_right (show 1≤G by omega) (show 0≤q*(e:Int) from Int.mul_nonneg (by omega) (by omega))
    have h7 := Int.mul_le_mul_of_nonneg_left (show 1≤q by omega) (show 0≤G by omega)
    have h8 : 4*G*u*q^e≥48*(G*q*(e:Int)) := by
      rw [show 4*G*(u*q^e)=4*G*u*q^e by ac_rfl,show 4*G*(2*q^e)=8*(G*q^e) by grind] at h1
      rw [show 8*G*(6*q*(e:Int))=48*(G*q*(e:Int)) by grind,
          show 8*G*q^e=8*(G*q^e) by ac_rfl] at h2
      omega
    rw [show 28*G*f=28*(G*f) by ac_rfl,show 28*G*q=28*(G*q) by ac_rfl] at h4
    rw [show G*q*4=4*(G*q) by ac_rfl] at h5
    rw [Int.one_mul,←Int.mul_assoc] at h6
    rw [Int.mul_one] at h7
    rw [show 7*(b:Int)*(e:Int)=7*((b:Int)*(e:Int)) by ac_rfl,
        show 28*G*f=28*(G*f) by ac_rfl]
    omega
  have heG : 12*G*q<(e:Int) := by
    by_cases h : 12*G*q<(e:Int)
    · exact h
    · have hh := Int.mul_nonpos_of_nonneg_of_nonpos (show 0≤14*(r:Int) by omega)
        (show (e:Int)-12*G*q≤0 by omega)
      omega
  exact ⟨hqt,hej,hbe,heG,hQ,hex⟩

#print axioms terminal_parametric

#print axioms reduced_low_bound
#print axioms terminal_high_factor
#print axioms terminal_root_high
end BB6.Agent2F321LongTail
