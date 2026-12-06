import SourceCounter
import Lean.Elab.Tactic.Omega

set_option maxHeartbeats 0
namespace BB6.Agent2F321Monotone
open BB6.Agent31F321Density

/-- Literal High-only and Far-only blocks, with exact guards built into
    their reverse snoc constructors. -/
inductive Highs : Nat → Nat → Nat → Nat → Nat → Prop where
  | nil (a d : Nat) : Highs 0 a d a d
  | snoc {h a d A D : Nat} :
      Highs h a d (A+D+2) D → Highs (h+1) a d A (2*D+3)

inductive Fars : Nat → Nat → Nat → Nat → Nat → Prop where
  | nil (a d : Nat) : Fars 0 a d a d
  | snoc {r a d A D : Nat} :
      Fars r a d A (D+3*A) → 1≤D →
      Fars (r+1) a d (4*A+6) D

theorem Highs.balances {h a d A D : Nat} (hr : Highs h a d A D) :
    D+3=2^h*(d+3) ∧ A+D=a+d+h := by
  induction hr with
  | nil => simp
  | @snoc h a d A D ht ih =>
    obtain ⟨hd,hs⟩ := ih
    rw [Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm 2 (d+3),←Nat.mul_assoc,←hd]
    omega

private theorem scale_pos (d h : Nat) : 3≤2^h*(d+3) := by
  have hp : 0<2^h := Nat.pow_pos (by decide)
  have he := Nat.mul_le_mul_right (d+3) (show 1≤2^h by omega)
  simpa using Nat.le_trans (show 3≤1*(d+3) by omega) he

theorem highs_of_balances {h a d A D : Nat}
    (hd : D+3=2^h*(d+3)) (hs : A+D=a+d+h) : Highs h a d A D := by
  induction h generalizing A D with
  | zero =>
    simp at hd hs
    have he : A=a := by omega
    subst D
    subst A
    exact .nil _ _
  | succ h ih =>
    let E := 2^h*(d+3)-3
    have he : E+3=2^h*(d+3) := by
      have hp := scale_pos d h
      dsimp [E]
      omega
    have hD : D=2*E+3 := by
      rw [Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm 2 (d+3),←Nat.mul_assoc,←he] at hd
      omega
    have hp : A+E+2+E=a+d+h := by omega
    rw [hD]
    exact .snoc (ih he hp)

theorem Fars.balances {r a d A D : Nat} (hr : Fars r a d A D) :
    A+2=4^r*(a+2) ∧ A+D=a+d+6*r := by
  induction hr with
  | nil => simp
  | @snoc r a d A D ht hD ih =>
    obtain ⟨hu,hs⟩ := ih
    rw [Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm 4 (a+2),←Nat.mul_assoc,←hu]
    omega

theorem fars_of_balances {r a d A D : Nat}
    (hu : A+2=4^r*(a+2)) (hs : A+D=a+d+6*r) (hD : 1≤D) :
    Fars r a d A D := by
  induction r generalizing A D with
  | zero =>
    simp at hu hs
    subst A
    have he : D=d := by omega
    subst D
    exact .nil _ _
  | succ r ih =>
    let B := 4^r*(a+2)-2
    have hpos : 0<4^r := Nat.pow_pos (by decide)
    have hbig := Nat.mul_le_mul_right (a+2) (show 1≤4^r by omega)
    have hB : B+2=4^r*(a+2) := by dsimp [B]; omega
    have hA : A=4*B+6 := by
      rw [Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm 4 (a+2),←Nat.mul_assoc,←hB] at hu
      omega
    have hsum : B+(D+3*B)=a+d+6*r := by omega
    rw [hA]
    exact .snoc (ih hB hsum (by omega)) hD

theorem high_source {A D : Nat} :
    CounterMove (A+D+2) D A (2*D+3) := by
  have hh := CounterMove.high (A+D+2) D (by omega)
  rw [show A+D+2-D-2=A by omega] at hh
  exact hh

theorem far_source {A D : Nat} (hD : 1≤D) :
    CounterMove A (D+3*A) (4*A+6) D := by
  have hh := CounterMove.far A (D+3*A) (by omega) (by omega)
  rw [show D+3*A-3*A=D by omega] at hh
  exact hh

/-- Shifted input/output first counters; h positive; r arbitrary,
    including zero. The terminal boundary is strictly Middle, not Far.
    The two inequalities express its exact guard after eliminating d. -/
def HFM (A c T e h r : Nat) : Prop :=
  (c=1∨c=2) ∧ 0<h ∧ 2≤A ∧
  ∃ u, 2≤u ∧ T=4^(r+1)*u ∧
    A+c+3+h=u+2^h*(c+3) ∧
    2*(4^r*u)+2≤u+2^h*(c+3)+6*r ∧
    u+2^h*(c+3)+6*r+2<4*(4^r*u) ∧
    ((e=1 ∧ u%2=0) ∨ (e=2 ∧ u%2=1))

def SourceHFM (A c T e h r : Nat) : Prop :=
  (c=1∨c=2) ∧ 0<h ∧ 2≤A ∧
  ∃ b f a d, Highs h (A-2) c b f ∧ Fars r b f a d ∧
    a<d ∧ d<3*a+1 ∧ T=4*(a+2) ∧
    ((e=1 ∧ (d-a)%2=1) ∨ (e=2 ∧ (d-a)%2=0))

private theorem scale_even {c h : Nat} (hh : 0<h) : (2^h*(c+3))%2=0 := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 1≤h by omega)
  rw [hj,Nat.pow_add,Nat.pow_one,Nat.mul_assoc]
  omega

theorem hfm_iff_source {A c T e h r : Nat} :
    HFM A c T e h r ↔ SourceHFM A c T e h r := by
  constructor
  · rintro ⟨hc,hh,hA,u,hu,hT,hbal,hlo,hhi,hphase⟩
    let B := 2^h*(c+3)
    let U := 4^r*u
    let W := u+B+6*r-U
    have hB : 3≤B := scale_pos c h
    have hU : 2≤U := by
      have hp : 0<4^r := Nat.pow_pos (by decide)
      have hm := Nat.mul_le_mul_right u (show 1≤4^r by omega)
      dsimp [U]
      omega
    change 2*U+2≤u+B+6*r at hlo
    change u+B+6*r+2<4*U at hhi
    have hW : W+U=u+B+6*r := by dsimp [W]; omega
    have hWlo : U+2≤W := by omega
    have hWhi : W+2<3*U := by omega
    let b := u-2
    let f := B-3
    let a := U-2
    let d := W-3
    have hb : b+2=u := by dsimp [b]; omega
    have hf : f+3=B := by dsimp [f]; omega
    have ha : a+2=U := by dsimp [a]; omega
    have hd : d+3=W := by dsimp [d]; omega
    have hhigh : Highs h (A-2) c b f :=
      highs_of_balances hf (by change A+c+3+h=u+B at hbal; omega)
    have hfar : Fars r b f a d := fars_of_balances
      (by rw [ha,hb]) (by omega) (by omega)
    have ht : T=4*(a+2) := by
      rw [ha]
      rw [Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm 4 u,←Nat.mul_assoc] at hT
      dsimp [U]
      simpa [Nat.mul_comm] using hT
    have he := scale_even (c:=c) hh
    change B%2=0 at he
    refine ⟨hc,hh,hA,b,f,a,d,hhigh,hfar,by omega,by omega,ht,?_⟩
    rcases hphase with ⟨rfl,hp⟩ | ⟨rfl,hp⟩
    · left; omega
    · right; omega
  · rintro ⟨hc,hh,hA,b,f,a,d,hhigh,hfar,hlo,hhi,hT,hphase⟩
    obtain ⟨hf,hs⟩ := hhigh.balances
    obtain ⟨ha,ht⟩ := hfar.balances
    have hpow : T=4^(r+1)*(b+2) := by
      rw [Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm 4 (b+2),←Nat.mul_assoc,←ha]
      omega
    have he := scale_even (c:=c) hh
    refine ⟨hc,hh,hA,b+2,by omega,hpow,by omega,by omega,by omega,?_⟩
    rcases hphase with ⟨rfl,hp⟩ | ⟨rfl,hp⟩
    · left; omega
    · right; omega

theorem sourceHFM_last {A c T e h r : Nat} (hs : SourceHFM A c T e h r) :
    ∃ b f a d, Highs h (A-2) c b f ∧ Fars r b f a d ∧
      CounterMove a d (T-2) e := by
  rcases hs with ⟨_,_,_,b,f,a,d,hh,hf,hl,hu,hT,hp⟩
  have he : T-2=4*a+6 := by omega
  refine ⟨b,f,a,d,hh,hf,?_⟩
  rw [he]
  rcases hp with ⟨rfl,hp⟩ | ⟨rfl,hp⟩
  · exact .middleOdd a d hl hu hp
  · exact .middleEven a d hl hu hp

#print axioms Highs.balances
#print axioms highs_of_balances
#print axioms Fars.balances
#print axioms fars_of_balances
#print axioms hfm_iff_source
#print axioms sourceHFM_last
end BB6.Agent2F321Monotone

namespace BB6.Agent2F321Monotone

private theorem pow4_as_pow2 (r : Nat) : 4^r=2^(2*r) := by
  rw [Nat.pow_mul]

/-- A positive compressed low part bounds the entire Far run even if
    the target's high part is exponentially large. The parity of the
    remaining low quotient determines the output phase. -/
theorem hfm_low_budget {A c T e h r p q L : Nat}
    (hm : HFM A c T e h r) (hr : 7*T+L=2^p*q)
    (hL : 0<L) (hLp : L<2^p) :
    2*(r+1)<p ∧ 4^(r+1)∣L ∧ 4^(r+1)≤L ∧
      ((e=1 ∧ (L/4^(r+1))%2=0) ∨ (e=2 ∧ (L/4^(r+1))%2=1)) := by
  rcases hm with ⟨_,_,_,u,_,hT,_,_,_,he⟩
  let j := 2*(r+1)
  have h4 : 4^(r+1)=2^j := pow4_as_pow2 _
  have hTJ : T=2^j*u := by rw [←h4]; exact hT
  have hj : j<p := by
    by_cases hn : j<p
    · exact hn
    · exfalso
      have hpj : p≤j := by omega
      obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le hpj
      rw [hs,Nat.pow_add] at hTJ
      have hdiv : 2^p∣7*T := by
        refine ⟨7*(2^s*u),?_⟩
        rw [hTJ]
        ac_rfl
      have hdq : 2^p∣2^p*q := ⟨q,rfl⟩
      rw [←hr] at hdq
      have hdl : 2^p∣L := (Nat.dvd_add_iff_right hdiv).mpr hdq
      have hle := Nat.le_of_dvd hL hdl
      omega
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le (show j+1≤p by omega)
  have hpow : 2^p=2^j*(2*2^s) := by
    rw [hs,Nat.pow_add,Nat.pow_succ]
    ac_rfl
  have hp : 0<2^j := Nat.pow_pos (by decide)
  have hd7 : 2^j∣7*T := by
    refine ⟨7*u,?_⟩
    rw [hTJ]
    ac_rfl
  have hdq : 2^j∣2^p*q := by
    refine ⟨2*2^s*q,?_⟩
    rw [hpow,Nat.mul_assoc]
  rw [←hr] at hdq
  have hdl : 2^j∣L := (Nat.dvd_add_iff_right hd7).mpr hdq
  have hle := Nat.le_of_dvd hL hdl
  obtain ⟨v,hv⟩ := hdl
  have hEq : 2^j*(7*u+v)=2^j*(2*(2^s*q)) := by
    calc
      2^j*(7*u+v) = 7*T+L := by rw [hTJ,hv,Nat.mul_add]; ac_rfl
      _ = 2^p*q := hr
      _ = 2^j*(2*(2^s*q)) := by rw [hpow]; ac_rfl
  have hq : 7*u+v=2*(2^s*q) := Nat.eq_of_mul_eq_mul_left hp hEq
  have hquot : L/2^j=v := by rw [hv,Nat.mul_comm,Nat.mul_div_cancel _ hp]
  rw [h4,hquot]
  refine ⟨hj,⟨v,hv⟩,hle,?_⟩
  rcases he with ⟨rfl,he⟩ | ⟨rfl,he⟩
  · left; omega
  · right; omega

#print axioms hfm_low_budget
end BB6.Agent2F321Monotone

namespace BB6.Agent2F321Monotone

def M (k : Nat) : Nat := 24*k+21
def L (k : Nat) : Nat := 168*k+176
def Target (k T : Nat) : Prop := 7*T+L k=64*2^M k

private theorem scale_large (k : Nat) : 100*L k<2^M k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show M (k+1)=M k+24 by unfold M; omega,Nat.pow_add,
      show (2:Nat)^24=16777216 by decide]
    unfold L at *
    omega

private theorem pow_ge_succ (n : Nat) : n+1≤4^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

/-- All lengths of a consecutive Far block are treated uniformly. For
    the initial dangerous phase-one anchor, exactly two leading scales
    survive the middle guard and positive-time input-anchor parity.
    The r=0 case retains only the phase-two scale. -/
theorem initial_hfm_shape {k T A c h r : Nat}
    (ht : Target k T) (hm : HFM A c T 1 h r) (ha : A%2=0) :
    (c=2 ∧ h=M k) ∨ (0<r ∧ c=1 ∧ h=M k+1) := by
  let m := M k
  let P := 2^m
  let B := 2^h*(c+3)
  have hscale : 100*L k<P := scale_large k
  have htarget : 7*T+L k=64*P := ht
  have hpow : 2^(m+6)=64*P := by
    rw [Nat.pow_add,show (2:Nat)^6=64 by decide,Nat.mul_comm]
  have hrep : 7*T+L k=2^(m+6)*1 := by rw [hpow,Nat.mul_one]; exact htarget
  have hLp : L k<2^(m+6) := by rw [hpow]; omega
  have hLb := hfm_low_budget hm hrep (by unfold L; omega) hLp
  have hrL : r≤L k := by
    have hh := pow_ge_succ (r+1)
    have hle := hLb.2.2.1
    omega
  rcases hm with ⟨hc,hh,hAA,u,hu,hTu,hbal,hlo,hhi,hph⟩
  have hue : u%2=0 := by rcases hph with hp | hp <;> omega
  have hB : B%2=0 := scale_even hh
  have hcp : (c+h)%2=1 := by change A+c+3+h=u+B at hbal; omega
  have hU : 4*(4^r*u)=T := by
    rw [hTu,Nat.pow_succ]
    ac_rfl
  change 2*(4^r*u)+2≤u+B+6*r at hlo
  change u+B+6*r+2<4*(4^r*u) at hhi
  rw [hU] at hhi
  have hBlt : B<T := by omega
  have hmOdd : m%2=1 := by dsimp [m,M]; omega
  have hmax : h≤m+1 := by
    by_cases hle : h≤m+1
    · exact hle
    · have hp := Nat.pow_le_pow_right (by decide : 0<2) (show m+2≤h by omega)
      rw [Nat.pow_add,show (2:Nat)^2=4 by decide] at hp
      have hb : 4*2^h≤B := by dsimp [B]; rcases hc with rfl | rfl <;> omega
      change P*4≤2^h at hp
      omega
  have hmin : m-1≤h := by
    by_cases hle : m-1≤h
    · exact hle
    · have hp := Nat.pow_le_pow_right (by decide : 0<2) (show h+2≤m by omega)
      rw [Nat.pow_add,show (2:Nat)^2=4 by decide] at hp
      change 2^h*4≤P at hp
      have hb : B≤5*2^h := by dsimp [B]; rcases hc with rfl | rfl <;> omega
      have htu : 4*u≤T := by
        have hp4 := Nat.pow_le_pow_right (by decide : 0<4) (show 1≤r+1 by omega)
        have hmul := Nat.mul_le_mul_right u hp4
        simpa [←hTu] using hmul
      omega
  have hcase : h=m-1 ∨ h=m ∨ h=m+1 := by omega
  rcases hcase with hcase | hcase | hcase
  · have hm' : 1≤m := by dsimp [m,M]; omega
    have hh' : h+1=m := by omega
    have hpow' : 2*2^h=P := by dsimp [P]; rw [←hh',Nat.pow_succ,Nat.mul_comm]
    have hc' : c=1 := by rcases hc with hc|hc <;> omega
    have hb : B=2*P := by dsimp [B]; rw [hc']; omega
    have htu : 4*u≤T := by
      have hp4 := Nat.pow_le_pow_right (by decide : 0<4) (show 1≤r+1 by omega)
      have hmul := Nat.mul_le_mul_right u hp4
      simpa [←hTu] using hmul
    omega
  · have hc' : c=2 := by rcases hc with hc|hc <;> omega
    exact Or.inl ⟨hc',hcase⟩
  · have hc' : c=1 := by rcases hc with hc|hc <;> omega
    have hb : B=8*P := by dsimp [B]; rw [hc',hcase,Nat.pow_succ]; omega
    have hr : 0<r := by
      by_cases hr : 0<r
      · exact hr
      · have hz : r=0 := by omega
        subst r
        simp at hTu
        omega
    exact Or.inr ⟨hr,hc',hcase⟩

/-- When k is odd or divisible by four, no nonempty Far block after the
    leading High block can feed the initial dangerous phase-one target.
    This covers 3/4 of all parameters, with no bound on r. -/
theorem initial_hfm_no_far_three_quarters {k T A c h r : Nat}
    (ht : Target k T) (hm : HFM A c T 1 h r)
    (hk : k%2=1 ∨ k%4=0) : r=0 := by
  have hscale : 100*L k<2^M k := scale_large k
  have hpow : 2^(M k+6)=64*2^M k := by
    rw [Nat.pow_add,show (2:Nat)^6=64 by decide,Nat.mul_comm]
  have hrep : 7*T+L k=2^(M k+6)*1 := by rw [hpow,Nat.mul_one]; exact ht
  have hL : 0<L k := by unfold L; omega
  have hLp : L k<2^(M k+6) := by rw [hpow]; omega
  obtain ⟨_,hd,_,hp⟩ := hfm_low_budget hm hrep hL hLp
  have hEven : (L k/4^(r+1))%2=0 := by rcases hp with hp|hp <;> omega
  by_cases hz : r=0
  · exact hz
  · have hr : 2≤r+1 := by omega
    obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le hr
    have hPow : 4^(r+1)=16*4^s := by rw [hs,Nat.pow_add]
    obtain ⟨v,hv⟩ := hd
    have hv' : L k/4^(r+1)=v := by
      rw [hv,Nat.mul_comm,Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]
    rw [hv'] at hEven
    rw [hPow] at hv
    have h32 : L k%32=0 := by
      have he : v=2*(v/2) := by omega
      rw [he] at hv
      have heq : 16*4^s*(2*(v/2))=32*(4^s*(v/2)) := by
        rw [show 32=16*2 by decide]; ac_rfl
      rw [heq] at hv
      omega
    unfold L at h32
    rcases hk with hk|hk <;> omega

#print axioms initial_hfm_shape
#print axioms initial_hfm_no_far_three_quarters
end BB6.Agent2F321Monotone
