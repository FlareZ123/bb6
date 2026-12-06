import SourceCounter
import Lean.Elab.Tactic.Omega

namespace BB6.Agent2F321DirectMiddle
open BB6.Agent31F321Density

def Phase (c : Nat) : Prop := c=1 ∨ c=2

/-- Shifted first coordinate A = a+2.  Every positive High block followed
    immediately by a Middle step has this output signature. -/
def Signature (A c : Nat) : Prop :=
  (c=1 ∧ A%8=0) ∨ (c=2 ∧ A%8=4)

def Scale (c h : Nat) : Nat := 2^h*(c+3)

/-- High-only source path, with the last High described by its exact
    inverse.  Each constructor is a legal source High step. -/
inductive HighOnly : Nat → Nat → Nat → Nat → Nat → Prop
  | nil (a d : Nat) : HighOnly 0 a d a d
  | snoc {h a d A D : Nat} :
      HighOnly h a d (A+D+2) D →
      HighOnly (h+1) a d A (2*D+3)

theorem high_step_source (A D : Nat) :
    CounterMove (A+D+2) D A (2*D+3) := by
  have hh := CounterMove.high (A+D+2) D (by omega)
  rw [show A+D+2-D-2=A by omega] at hh
  exact hh

theorem HighOnly.balances {h a d A D : Nat} (hr : HighOnly h a d A D) :
    D+3=2^h*(d+3) ∧ A+D=a+d+h := by
  induction hr with
  | nil => simp
  | @snoc h a d A D ht ih =>
    obtain ⟨hd,hs⟩ := ih
    rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2 (d+3), ←Nat.mul_assoc, ←hd]
    omega

private theorem scale_pos (d h : Nat) : 3≤2^h*(d+3) := by
  have hp : 0<2^h := Nat.pow_pos (by decide)
  have he := Nat.mul_le_mul_right (d+3) (show 1≤2^h by omega)
  simpa using Nat.le_trans (show 3≤1*(d+3) by omega) he

/-- Exact, not merely necessary: the two balances construct every
    nonnegative High-only trajectory. -/
theorem highOnly_of_balances {h a d A D : Nat}
    (hd : D+3=2^h*(d+3)) (hs : A+D=a+d+h) :
    HighOnly h a d A D := by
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
      rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2 (d+3), ←Nat.mul_assoc, ←he] at hd
      omega
    have hp : A+E+2+E=a+d+h := by omega
    rw [hD]
    exact .snoc (ih he hp)

/-- Arithmetic inverse of a nonempty High block followed immediately by
    a Middle reset.  T is the shifted output first coordinate; u is the
    shifted first coordinate just before the reset. -/
def HM (A c T e h : Nat) : Prop :=
  Phase c ∧ 0<h ∧ 2≤A ∧
  ∃ u, T=4*u ∧ u+2≤Scale c h ∧ Scale c h+2<3*u ∧
    A+c+3+h=u+Scale c h ∧
    ((e=1 ∧ u%2=0) ∨ (e=2 ∧ u%2=1))

/-- Source-level form, keeping the exact guards and parity of Middle. -/
def SourceHM (A c T e h : Nat) : Prop :=
  Phase c ∧ 0<h ∧ 2≤A ∧ ∃ a d,
    HighOnly h (A-2) c a d ∧ a<d ∧ d<3*a+1 ∧
    T=4*(a+2) ∧ ((e=1 ∧ (d-a)%2=1) ∨ (e=2 ∧ (d-a)%2=0))

private theorem scale_even {c h : Nat} (hh : 0<h) : Scale c h%2=0 := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 1≤h by omega)
  rw [Scale,hj,Nat.pow_add,Nat.pow_one,Nat.mul_assoc]
  omega

theorem hm_iff_source {A c T e h : Nat} : HM A c T e h ↔ SourceHM A c T e h := by
  constructor
  · rintro ⟨hc,hh,hA,u,hT,hlo,hhi,hbal,hp⟩
    have hu : 2≤u := by omega
    have hB : 3≤Scale c h := by omega
    let a := u-2
    let d := Scale c h-3
    have ha : a+2=u := by dsimp [a]; omega
    have hd : d+3=Scale c h := by dsimp [d]; omega
    have hsum : a+d=A-2+c+h := by omega
    have ht := highOnly_of_balances (a:=A-2) (d:=c) (A:=a) (D:=d) (h:=h) hd hsum
    have heven := scale_even (c:=c) hh
    refine ⟨hc,hh,hA,a,d,ht,by omega,by omega,by omega,?_⟩
    rcases hp with hp | hp
    · left; omega
    · right; omega
  · rintro ⟨hc,hh,hA,a,d,hr,hlt,hhi,hT,hp⟩
    obtain ⟨hd,hs⟩ := hr.balances
    change d+3=Scale c h at hd
    have heven := scale_even (c:=c) hh
    refine ⟨hc,hh,hA,a+2,hT,by omega,by omega,by omega,?_⟩
    rcases hp with hp | hp
    · left; omega
    · right; omega

theorem sourceHM_last_move {A c T e h : Nat} (hr : SourceHM A c T e h) :
    ∃ a d, HighOnly h (A-2) c a d ∧ CounterMove a d (T-2) e := by
  rcases hr with ⟨_,_,_,a,d,hw,hlt,hhi,hT,hp⟩
  refine ⟨a,d,hw,?_⟩
  have he : T-2=4*a+6 := by omega
  rw [he]
  rcases hp with ⟨rfl,hp⟩ | ⟨rfl,hp⟩
  · exact .middleOdd a d hlt hhi hp
  · exact .middleEven a d hlt hhi hp

theorem hm_signature {A c T e h : Nat} (hr : HM A c T e h) : Signature T e := by
  rcases hr with ⟨_,_,_,u,hT,_,_,_,hp⟩
  unfold Signature
  rcases hp with hp | hp
  · left; omega
  · right; omega

theorem hm_rank {A c T e h : Nat} (hr : HM A c T e h) :
    A+c+3+h+3≤T := by
  rcases hr with ⟨_,_,_,u,hT,_,hhi,hbal,_⟩
  omega

private theorem scale_bounds {c h : Nat} (hc : Phase c) :
    4*2^h≤Scale c h ∧ Scale c h≤5*2^h := by
  unfold Phase at hc
  rcases hc with rfl | rfl <;> unfold Scale <;> omega

private theorem scale_div8 {c h : Nat} (hh : 3≤h) : Scale c h%8=0 := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hh
  rw [Scale,hj,Nat.pow_add,show (2:Nat)^3=8 by decide,Nat.mul_assoc]
  omega

private theorem large_exponent {c h u : Nat} (hc : Phase c) (hu : 19≤u)
    (hB : u+2≤Scale c h) : 3≤h := by
  by_cases ht : 3≤h
  · exact ht
  · have hp := Nat.pow_le_pow_right (by decide : 0<2) (show h≤2 by omega)
    change 2^h≤4 at hp
    have hb := (scale_bounds (h:=h) hc).2
    omega

private theorem nearby_exponents {c d h j u : Nat}
    (hc : Phase c) (hd : Phase d)
    (hlo : u+2≤Scale c h) (hhi : Scale c h+2<3*u)
    (jlo : u+2≤Scale d j) (jhi : Scale d j+2<3*u) :
    h≤j+1 ∧ j≤h+1 := by
  have hb := scale_bounds (h:=h) hc
  have jb := scale_bounds (h:=j) hd
  constructor
  · by_cases ht : h≤j+1
    · exact ht
    · have hp := Nat.pow_le_pow_right (by decide : 0<2) (show j+2≤h by omega)
      rw [Nat.pow_add,show (2:Nat)^2=4 by decide] at hp
      omega
  · by_cases ht : j≤h+1
    · exact ht
    · have hp := Nat.pow_le_pow_right (by decide : 0<2) (show h+2≤j by omega)
      rw [Nat.pow_add,show (2:Nat)^2=4 by decide] at hp
      omega

/-- Above 76, two direct-Middle predecessors which themselves have a
    direct-Middle output signature must coincide, including the High
    exponent.  The proof uses exact guards, not sampled residues. -/
theorem hm_signature_pred_unique {A c A' c' T e h h' : Nat}
    (hT : 76≤T)
    (hr : HM A c T e h) (hr' : HM A' c' T e h')
    (hs : Signature A c) (hs' : Signature A' c') :
    A=A' ∧ c=c' ∧ h=h' := by
  rcases hr with ⟨hc,_,_,u,ht,hlo,hhi,hbal,_⟩
  rcases hr' with ⟨hc',_,_,u',ht',hlo',hhi',hbal',_⟩
  have he : u'=u := by omega
  subst u'
  have hu : 19≤u := by omega
  have hh := large_exponent hc hu hlo
  have hh' := large_exponent hc' hu hlo'
  have h8 := scale_div8 (c:=c) hh
  have h8' := scale_div8 (c:=c') hh'
  obtain ⟨hn,hn'⟩ := nearby_exponents hc hc' hlo hhi hlo' hhi'
  unfold Signature at hs hs'
  have he : c=c' ∧ h=h' := by
    rcases hs with ⟨hc1,ha⟩ | ⟨hc1,ha⟩ <;>
      rcases hs' with ⟨hc2,ha'⟩ | ⟨hc2,ha'⟩ <;> omega
  obtain ⟨rfl,rfl⟩ := he
  exact ⟨by omega,rfl,rfl⟩

/-- The gap to a fixed inverse branch's affine fixed point, multiplied
    by three to retain natural integer arithmetic. -/
def Gap (c h T : Nat) : Nat := 3*T+4*(c+3+h)-4*Scale c h

private theorem pow_ge_succ (h : Nat) : h+1≤2^h := by
  induction h with
  | zero => decide
  | succ h ih => rw [Nat.pow_succ]; omega

theorem scale_ge_offset (c h : Nat) : c+3+h≤Scale c h := by
  have hp := Nat.mul_le_mul_right (c+3) (pow_ge_succ h)
  rw [Nat.add_mul, Nat.one_mul] at hp
  have hc := Nat.mul_le_mul_left h (show 1≤c+3 by omega)
  rw [Nat.mul_one] at hc
  unfold Scale
  omega

theorem gap_le (c h T : Nat) : Gap c h T≤3*T := by
  have hb := scale_ge_offset c h
  unfold Gap
  omega

theorem gap_mono (c h : Nat) {A T : Nat} (hle : A≤T) :
    Gap c h A≤Gap c h T := by
  unfold Gap
  omega

/-- Each use of a fixed inverse branch divides its positive gap by four.
    Since rank decreases even across different branches, this gives a
    bound on the total number of occurrences of any label. -/
theorem hm_gap_contraction {A c T e h : Nat} (hr : HM A c T e h) :
    Gap c h T=4*Gap c h A ∧ 0<Gap c h A := by
  rcases hr with ⟨_,_,_,u,hT,_,hhi,hbal,_⟩
  unfold Gap
  omega

theorem hm_exponent_le {A c T e h J : Nat}
    (hr : HM A c T e h) (hT : T≤2^J) : h≤J := by
  rcases hr with ⟨hc,_,_,u,ht,_,hhi,_,_⟩
  have hb := (scale_bounds (h:=h) hc).1
  by_cases hn : h≤J
  · exact hn
  · have hp := Nat.pow_le_pow_right (by decide : 0<2) (show J+1≤h by omega)
    rw [Nat.pow_succ] at hp
    omega

#print axioms high_step_source
#print axioms HighOnly.balances
#print axioms highOnly_of_balances
#print axioms hm_iff_source
#print axioms sourceHM_last_move
#print axioms hm_signature_pred_unique
#print axioms hm_gap_contraction
#print axioms hm_exponent_le


/-- Reverse histories list the incoming phase and High exponent of
    each removed direct-Middle epoch. -/
inductive Back : List (Nat×Nat) → Nat → Nat → Nat → Nat → Prop
  | nil (T e : Nat) : Back [] T e T e
  | cons {w : List (Nat×Nat)} {A c T e Z z h : Nat} :
      HM A c T e h → Back w A c Z z → Back ((c,h)::w) T e Z z

theorem Back.rank {w T e Z z} (hr : Back w T e Z z) : Z≤T := by
  induction hr with
  | nil => omega
  | cons hr ht ih => have h := hm_rank hr; omega

theorem Back.label_bound {w T e Z z J} (hr : Back w T e Z z)
    (hT : T≤2^J) : ∀ l ∈ w, Phase l.1 ∧ l.2≤J := by
  induction hr with
  | nil => simp
  | @cons w A c T e Z z h hm ht ih =>
    intro l hl
    have hA := hm_rank hm
    simp only [List.mem_cons] at hl
    rcases hl with rfl | hl
    · exact ⟨hm.1, hm_exponent_le hm hT⟩
    · exact ih (by omega) l hl

theorem Back.count_gap {w T e Z z} (hr : Back w T e Z z)
    (l : Nat×Nat) (hn : 0<w.count l) :
    4^(w.count l)≤Gap l.1 l.2 T := by
  induction hr with
  | nil => simp at hn
  | @cons w A c T e Z z h hm ht ih =>
    have hA := hm_rank hm
    by_cases he : (c,h)=l
    · subst l
      simp only [List.count_cons_self] at hn ⊢
      obtain ⟨hg,hp⟩ := hm_gap_contraction hm
      by_cases hw : 0<w.count (c,h)
      · have hb := ih hw
        rw [Nat.pow_succ,hg]
        simpa [Nat.mul_comm] using Nat.mul_le_mul_left 4 hb
      · have hz : w.count (c,h)=0 := by omega
        rw [hz]
        change 4≤Gap c h T
        omega
    · have hbe : ((c,h) == l)=false := by
        exact beq_eq_false_iff_ne.mpr he
      simp only [List.count_cons, hbe, Bool.false_eq_true, ite_false] at hn ⊢
      exact Nat.le_trans (ih hn) (gap_mono l.1 l.2 (by omega))

theorem Back.count_bound {w T e Z z J} (hr : Back w T e Z z)
    (hT : T≤2^J) (l : Nat×Nat) : w.count l≤J+1 := by
  by_cases hn : 0<w.count l
  · have hg := hr.count_gap l hn
    have hp := gap_le l.1 l.2 T
    by_cases hh : w.count l≤J+1
    · exact hh
    · have hb := Nat.pow_le_pow_right (by decide : 0<4) (show J+2≤w.count l by omega)
      have hq : 2^(J+2)≤4^(J+2) := Nat.pow_le_pow_left (by decide) _
      rw [Nat.pow_add,show (2:Nat)^2=4 by decide] at hq
      have hpos : 0<2^J := Nat.pow_pos (by decide)
      omega
  · omega

#print axioms Back.rank
#print axioms Back.label_bound
#print axioms Back.count_gap
#print axioms Back.count_bound


private def quota (w us : List (Nat×Nat)) : Nat :=
  (us.map (fun x => w.count x)).sum

private theorem quota_cons_mono (w us : List (Nat×Nat)) (a : Nat×Nat) :
    quota w us≤quota (a::w) us := by
  induction us with
  | nil => simp [quota]
  | cons x xs ih =>
    simp only [quota,List.map_cons,List.sum_cons,List.count_cons] at ih ⊢
    omega

private theorem quota_cons_mem (w us : List (Nat×Nat)) (a : Nat×Nat)
    (ha : a∈us) : quota w us+1≤quota (a::w) us := by
  induction us with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · have hq := quota_cons_mono w xs a
      simp only [quota,List.map_cons,List.sum_cons,List.count_cons_self] at hq ⊢
      omega
    · have hq := ih ha
      simp only [quota,List.map_cons,List.sum_cons,List.count_cons] at hq ⊢
      omega

private theorem length_le_quota (w us : List (Nat×Nat))
    (h : ∀ a ∈ w, a∈us) : w.length≤quota w us := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    have h1 := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have h2 := quota_cons_mem xs us x (h x (by simp))
    simp only [List.length_cons]
    omega

private theorem quota_le (w us : List (Nat×Nat)) (K : Nat)
    (h : ∀ x∈us, w.count x≤K) : quota w us≤us.length*K := by
  induction us with
  | nil => simp [quota]
  | cons x xs ih =>
    have h1 := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have h2 := h x (by simp)
    simp only [quota,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul] at h1 ⊢
    omega

def labelUniverse (J : Nat) : List (Nat×Nat) :=
  ((List.range (J+1)).map (fun h => (1,h))) ++
  ((List.range (J+1)).map (fun h => (2,h)))

theorem labelUniverse_mem {c h J : Nat} (hc : Phase c) (hh : h≤J) :
    (c,h)∈labelUniverse J := by
  have hr : h∈List.range (J+1) := List.mem_range.mpr (by omega)
  rcases hc with rfl | rfl
  · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨h,hr,rfl⟩))
  · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨h,hr,rfl⟩))

/-- The complete backward direct-Middle history has quadratic length in
    the bit length of the target, without a bound on the number of source
    steps per epoch. -/
theorem Back.length_bound {w T e Z z J} (hr : Back w T e Z z)
    (hT : T≤2^J) : w.length≤2*(J+1)*(J+1) := by
  have h1 : ∀ a ∈ w, a∈labelUniverse J := by
    intro a ha
    have hh := hr.label_bound hT a ha
    exact labelUniverse_mem hh.1 hh.2
  have h2 := length_le_quota w (labelUniverse J) h1
  have h3 := quota_le w (labelUniverse J) (J+1) (fun a _ => hr.count_bound hT a)
  have he : (labelUniverse J).length=2*(J+1) := by simp [labelUniverse]; omega
  rw [he] at h3
  exact Nat.le_trans h2 h3

/-- An executable direct-HM inverse, with guard checks and subtraction
    checked by its balance equation. -/
def candidate (T e c h : Nat) : Option Nat :=
  let u := T/4
  let B := Scale c h
  let A := u+B-(c+3+h)
  if (c=1∨c=2) ∧ 0<h ∧ 2≤A ∧ T=4*u ∧
      u+2≤B ∧ B+2<3*u ∧ A+c+3+h=u+B ∧
      ((e=1 ∧ u%2=0) ∨ (e=2 ∧ u%2=1))
  then some A else none

theorem candidate_iff {T e c h A : Nat} :
    candidate T e c h=some A ↔ HM A c T e h := by
  simp only [candidate]
  split
  · rename_i hyes
    simp only [Option.some.injEq]
    constructor
    · intro he
      subst A
      exact ⟨hyes.1,hyes.2.1,hyes.2.2.1,T/4,hyes.2.2.2⟩
    · rintro ⟨hc,hh,hA,u,hT,hlo,hhi,hbal,hp⟩
      have hu : T/4=u := by omega
      omega
  · rename_i hno
    constructor
    · simp
    · rintro ⟨hc,hh,hA,u,hT,hlo,hhi,hbal,hp⟩
      have hu : T/4=u := by omega
      have hA' : T/4+Scale c h-(c+3+h)=A := by omega
      rw [hu] at hA'
      exfalso
      apply hno
      rw [hu]
      rw [hA']
      exact ⟨hc,hh,hA,hT,hlo,hhi,hbal,hp⟩

def predecessors (J T e : Nat) : List (Nat×Nat×Nat) :=
  (labelUniverse J).filterMap (fun (c,h) => (candidate T e c h).map (fun A => (A,c,h)))

theorem mem_predecessors_iff {J T e A c h : Nat} (hT : T≤2^J) :
    (A,c,h)∈predecessors J T e ↔ HM A c T e h := by
  constructor
  · intro hm
    obtain ⟨⟨c',h'⟩,_,he⟩ := List.mem_filterMap.mp hm
    simp only at he
    cases hx : candidate T e c' h' with
    | none => simp [hx] at he
    | some A' =>
      simp only [hx,Option.map_some,Option.some.injEq,Prod.mk.injEq] at he
      rcases he with ⟨rfl,rfl,rfl⟩
      exact candidate_iff.mp hx
  · intro hm
    have hmem := labelUniverse_mem hm.1 (hm_exponent_le hm hT)
    exact List.mem_filterMap.mpr ⟨(c,h),hmem,by simp [candidate_iff.mpr hm]⟩

#print axioms Back.length_bound
#print axioms candidate_iff
#print axioms mem_predecessors_iff

end BB6.Agent2F321DirectMiddle
