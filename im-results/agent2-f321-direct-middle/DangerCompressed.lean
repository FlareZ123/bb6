import DangerEntry
import Lean.Elab.Tactic.Omega

set_option maxHeartbeats 0

namespace BB6.Agent2F321DirectMiddleCompressed
open BB6.Agent2F321DirectMiddle
open BB6.Agent2F321DirectMiddleDanger
open BB6.Agent2F321DirectMiddleFrontier

/-- Decide 2^p*a <= b without evaluating 2^p when p exceeds log2(b). -/
def powMulLe (p a b : Nat) : Bool :=
  if a=0 then true
  else if b=0 ∨ b.log2<p then false
  else decide (2^p*a≤b)

theorem powMulLe_iff (p a b : Nat) : powMulLe p a b=true ↔ 2^p*a≤b := by
  unfold powMulLe
  split
  · rename_i ha
    simp [ha]
  · rename_i ha
    split
    · rename_i hb
      have hp : 0<2^p := Nat.pow_pos (by decide)
      have hmul := Nat.mul_le_mul_left (2^p) (show 1≤a by omega)
      rw [Nat.mul_one] at hmul
      rcases hb with rfl | hb
      · simp; omega
      · by_cases hb0 : b=0
        · subst b
          simp
          omega
        · have hlt := (Nat.log2_lt hb0).mp hb
          simp
          omega
    · simp

/-- Exact comparison of two high-plus-low representations. The only power
    potentially evaluated by powMulLe is bounded by the small offset. -/
def scaledLe (p a u b v : Nat) : Bool :=
  if a≤b then
    if u≤v then true else !(powMulLe p (b-a) (u-v-1))
  else
    if v<u then false else powMulLe p (a-b) (v-u)

theorem scaledLe_iff (p a u b v : Nat) :
    scaledLe p a u b v=true ↔ 2^p*a+u≤2^p*b+v := by
  unfold scaledLe
  split
  · rename_i hab
    have he : 2^p*b=2^p*a+2^p*(b-a) := by
      rw [←Nat.mul_add,show a+(b-a)=b by omega]
    split
    · simp; omega
    · simp only [Bool.not_eq_true',Bool.eq_false_iff]
      simp only [ne_eq,powMulLe_iff]
      omega
  · rename_i hab
    have he : 2^p*a=2^p*b+2^p*(a-b) := by
      rw [←Nat.mul_add,show b+(a-b)=a by omega]
    have hp : 0<2^p*(a-b) := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
    split
    · simp; omega
    · rw [powMulLe_iff]; omega

structure Small where
  p : Nat
  q : Nat
  low : Nat
  phase : Nat
  j : Nat
  deriving Repr, DecidableEq

def Rep (s : Small) (T : Nat) : Prop := 7*T+s.low=2^s.p*s.q

def sigSmall (s : Small) : Bool :=
  (s.phase==1 && s.low%8==0) || (s.phase==2 && s.low%8==4)

private theorem pow_mod8 {p : Nat} (hp : 3≤p) : 2^p%8=0 := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hp
  rw [hj,Nat.pow_add,show (2:Nat)^3=8 by decide]
  omega

theorem sigSmall_iff {s : Small} {T : Nat} (hr : Rep s T) (hp : 3≤s.p) :
    sigSmall s=true ↔ Signature T s.phase := by
  have hm := pow_mod8 hp
  have h8 : (2^s.p*s.q)%8=0 := by rw [Nat.mul_mod,hm]; simp
  unfold Rep at hr
  simp [sigSmall,Signature]
  omega

private theorem scale_factor {r p q : Nat} (hr : r≤p) :
    2^r*(q*2^(p-r))=2^p*q := by
  rw [Nat.mul_comm q (2^(p-r)),←Nat.mul_assoc,←Nat.pow_add,show r+(p-r)=p by omega]

/-- Guard in small arithmetic: common exponent r=min(p,h); comparisons
    use coefficients and low offsets instead of the astronomical target. -/
def smallGuard (s : Small) (c h : Nat) : Bool :=
  let r := min s.p h
  let q := s.q*2^(s.p-r)
  let b := (c+3)*2^(h-r)
  decide ((c=1∨c=2) ∧ 0<h) && sigSmall s &&
    scaledLe r q 56 (28*b) s.low &&
    !(scaledLe r (3*q) 0 (28*b) (56+3*s.low))

theorem smallGuard_iff {s : Small} {T c h : Nat}
    (hr : Rep s T) (hp : 3≤s.p) (_hT : 76≤T) :
    smallGuard s c h=true ↔ ∃ A, HM A c T s.phase h := by
  let r := min s.p h
  let q := s.q*2^(s.p-r)
  let b := (c+3)*2^(h-r)
  have hq : 2^r*q=2^s.p*s.q := scale_factor (Nat.min_le_left _ _)
  have hb : 2^r*b=Scale c h := scale_factor (Nat.min_le_right _ _)
  have hq28 : 2^r*(3*q)=3*(2^s.p*s.q) := by rw [←hq]; ac_rfl
  have hb28 : 2^r*(28*b)=28*Scale c h := by rw [←hb]; ac_rfl
  change (decide ((c=1∨c=2) ∧ 0<h) && sigSmall s &&
    scaledLe r q 56 (28*b) s.low &&
    !(scaledLe r (3*q) 0 (28*b) (56+3*s.low)))=true ↔ _
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',Bool.eq_false_iff]
  simp only [ne_eq, sigSmall_iff hr hp,scaledLe_iff,hq,hb28,hq28]
  unfold Rep at hr
  constructor
  · rintro ⟨⟨⟨⟨hc,hh⟩,hs⟩,hlo⟩,hhi⟩
    have hdiv : T%4=0 := by rcases hs with hs | hs <;> omega
    let u := T/4
    have hu : T=4*u := by omega
    have hscale := scale_ge_offset c h
    let A := u+Scale c h-(c+3+h)
    have hA : 2≤A := by dsimp [A]; omega
    have hbal : A+c+3+h=u+Scale c h := by dsimp [A]; omega
    refine ⟨A,hc,hh,hA,u,hu,by omega,by omega,hbal,?_⟩
    unfold Signature at hs
    rcases hs with hs | hs
    · left; omega
    · right; omega
  · rintro ⟨A,hm⟩
    have hs := hm_signature hm
    rcases hm with ⟨hc,hh,_,u,hu,hlo,hhi,_,_⟩
    exact ⟨⟨⟨⟨hc,hh⟩,hs⟩,by omega⟩,by omega⟩

/-- Exact compact high/low transport; the new exponent is the minimum
    of the two exponents in Q/4 + 7(c+3)2^h. -/
def pull (s : Small) (c h : Nat) : Small :=
  let p := min (s.p-2) h
  ⟨p,s.q*2^(s.p-2-p)+7*(c+3)*2^(h-p),
    s.low/4+7*(c+3+h),c,h⟩

theorem pull_rep {s : Small} {T A c h : Nat} (hr : Rep s T)
    (hp : 2≤s.p) (hm : HM A c T s.phase h) : Rep (pull s c h) A := by
  let p := min (s.p-2) h
  have h1 : 2^p*(s.q*2^(s.p-2-p))=2^(s.p-2)*s.q :=
    scale_factor (Nat.min_le_left _ _)
  have h2 : 2^p*(7*(c+3)*2^(h-p))=2^h*(7*(c+3)) :=
    scale_factor (Nat.min_le_right _ _)
  have h3 : 2^s.p*s.q=4*(2^(s.p-2)*s.q) := by
    have he : 2^s.p=2^(s.p-2)*4 := by
      calc
        2^s.p = 2^((s.p-2)+2) := by congr 1; omega
        _ = _ := by rw [Nat.pow_add,show (2:Nat)^2=4 by decide]
    rw [he]
    ac_rfl
  rcases hm with ⟨_,_,_,u,hu,_,_,hbal,_⟩
  unfold Rep at hr
  change 7*A+(s.low/4+7*(c+3+h))=2^p*(s.q*2^(s.p-2-p)+7*(c+3)*2^(h-p))
  have hQ : 2^p*(s.q*2^(s.p-2-p)+7*(c+3)*2^(h-p))=2^(s.p-2)*s.q+2^h*(7*(c+3)) := by
    rw [Nat.mul_add,h1,h2]
  rw [hQ]
  unfold Scale at hbal
  have h4 : 2^h*(7*(c+3))=7*(2^h*(c+3)) := by ac_rfl
  rw [h4]
  omega

def labels (s : Small) : List (Nat×Nat) :=
  [(1,s.j-1),(1,s.j),(2,s.j-1),(2,s.j)]

def smallPred (s : Small) : List Small :=
  (labels s).filterMap (fun (c,h) => if smallGuard s c h then some (pull s c h) else none)

def LabelBound (s : Small) (T : Nat) : Prop :=
  ∀ A c h, HM A c T s.phase h → h≤s.j ∧ s.j≤h+1

theorem smallPred_sound {s t : Small} {T : Nat} (hr : Rep s T)
    (hp : 3≤s.p) (hT : 76≤T) (hm : t∈smallPred s) :
    ∃ A, Rep t A ∧ HM A t.phase T s.phase t.j ∧ t=pull s t.phase t.j := by
  obtain ⟨⟨c,h⟩,_,he⟩ := List.mem_filterMap.mp hm
  simp only at he
  split at he
  · rename_i hg
    have he' : pull s c h=t := Option.some.inj he
    subst t
    obtain ⟨A,hh⟩ := (smallGuard_iff hr hp hT).mp hg
    exact ⟨A,pull_rep hr (by omega) hh,hh,rfl⟩
  · simp at he

theorem smallPred_complete {s : Small} {T A c h : Nat} (hr : Rep s T)
    (hp : 3≤s.p) (hT : 76≤T) (hl : LabelBound s T)
    (hm : HM A c T s.phase h) :
    pull s c h∈smallPred s := by
  obtain ⟨h1,h2⟩ := hl A c h hm
  have he : h=s.j-1 ∨ h=s.j := by omega
  have hc := hm.1
  have hmL : (c,h)∈labels s := by
    rcases hc with rfl | rfl <;> rcases he with he | he <;> simp [labels,he]
  have hg := (smallGuard_iff hr hp hT).mpr ⟨A,hm⟩
  exact List.mem_filterMap.mpr ⟨(c,h),hmL,by simp [hg]⟩

def Ready (n : Nat) (s : Small) (T : Nat) : Prop :=
  Rep s T ∧ 76*4^n≤T ∧ 2*n+3≤s.p ∧ 2*n+3≤s.j ∧ LabelBound s T

private theorem ready_large {n s T} (hr : Ready n s T) : 76≤T := by
  have hp : 0<4^n := Nat.pow_pos (by decide)
  have hh := Nat.mul_le_mul_left 76 (show 1≤4^n by omega)
  have hf := hr.2.1
  omega

theorem ready_pull {n s T A c h} (hr : Ready (n+1) s T)
    (hm : HM A c T s.phase h) : Ready n (pull s c h) A := by
  rcases hr with ⟨hrep,hf,hp,hj,hl⟩
  have hb := hm_quarter hm
  have hfloor : 76*4^n≤A := by
    rw [Nat.pow_succ,←Nat.mul_assoc] at hf
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans hf (by simpa [Nat.mul_comm] using hb)) (by decide)
  obtain ⟨hh,hh'⟩ := hl A c h hm
  refine ⟨pull_rep hrep (by omega) hm,hfloor,?_,by change 2*n+3≤h; omega,?_⟩
  · change 2*n+3≤min (s.p-2) h
    exact Nat.le_min.mpr ⟨by omega,by omega⟩
  · intro B d j hn
    exact adjacent_exponents hm hn

def smallStem (s : Small) : Option Small := (smallPred s).find? sigSmall

theorem smallStem_complete {n s T A c h} (hr : Ready (n+1) s T)
    (hm : HM A c T s.phase h) (hs : Signature A c) :
    smallStem s=some (pull s c h) := by
  have hp : 3≤s.p := by have h := hr.2.2.1; omega
  have hT := ready_large hr
  have hmP := smallPred_complete hr.1 hp hT hr.2.2.2.2 hm
  have hR := ready_pull hr hm
  have hp' : 3≤(pull s c h).p := by have h := hR.2.2.1; omega
  have hs' := (sigSmall_iff hR.1 hp').mpr hs
  cases hx : smallStem s with
  | none =>
    exact False.elim (List.find?_eq_none.mp hx _ hmP hs')
  | some t =>
    have ht := List.mem_of_find?_eq_some hx
    obtain ⟨B,hrep,hb,he⟩ := smallPred_sound hr.1 hp hT ht
    have hR' : Ready n t B := by rw [he]; exact ready_pull hr hb
    have hp'' : 3≤t.p := by have h := hR'.2.2.1; omega
    have ht' := (sigSmall_iff hrep hp'').mp (List.find?_some hx)
    obtain ⟨_,hc,hj⟩ := hm_signature_pred_unique hT hm hb hs ht'
    rw [he,←hc,←hj]

/-- Compact exact frontier: the only recursion is through a single signature
    predecessor; all other direct predecessor states are emitted as leaves. -/
def smallFrontier : Nat → Small → List Small
  | 0,s => [s]
  | n+1,s => s :: (smallPred s ++
      match smallStem s with
      | none => []
      | some t => smallFrontier n t)

theorem smallFrontier_sound {n s T} (hr : Ready n s T)
    {t : Small} (ht : t∈smallFrontier n s) :
    ∃ A w, Rep t A ∧ Back w T s.phase A t.phase ∧ w.length≤n := by
  induction n generalizing s T with
  | zero =>
    simp [smallFrontier] at ht
    subst t
    exact ⟨T,[],hr.1,Back.nil _ _,by simp⟩
  | succ n ih =>
    have hp : 3≤s.p := by have h := hr.2.2.1; omega
    have hT := ready_large hr
    simp only [smallFrontier,List.mem_cons,List.mem_append] at ht
    rcases ht with rfl | hm | hm
    · exact ⟨T,[],hr.1,Back.nil _ _,by simp⟩
    · obtain ⟨A,hrep,hh,_⟩ := smallPred_sound hr.1 hp hT hm
      exact ⟨A,[(t.phase,t.j)],hrep,Back.cons hh (Back.nil _ _),by simp⟩
    · cases hx : smallStem s with
      | none => simp [hx] at hm
      | some b =>
        simp only [hx] at hm
        obtain ⟨B,hrep,hb,he⟩ := smallPred_sound hr.1 hp hT (List.mem_of_find?_eq_some hx)
        have hR : Ready n b B := by rw [he]; exact ready_pull hr hb
        obtain ⟨A,w,hrep',hw,hl⟩ := ih hR hm
        exact ⟨A,(b.phase,b.j)::w,hrep',Back.cons hb hw,by simp; omega⟩

theorem smallFrontier_complete {n s T A c w} (hr : Ready n s T)
    (hw : Back w T s.phase A c) (hl : w.length≤n) :
    ∃ t∈smallFrontier n s, Rep t A ∧ t.phase=c := by
  induction n generalizing s T A c w with
  | zero =>
    cases hw with
    | nil => exact ⟨s,by simp [smallFrontier],hr.1,rfl⟩
    | cons => simp at hl
  | succ n ih =>
    cases hw with
    | nil => exact ⟨s,by simp [smallFrontier],hr.1,rfl⟩
    | @cons w B d T e A c h hm ht =>
      have hp : 3≤s.p := by have h := hr.2.2.1; omega
      have hT := ready_large hr
      have hR := ready_pull hr hm
      cases ht with
      | nil =>
        exact ⟨pull s c h,by simp only [smallFrontier,List.mem_cons,List.mem_append]; exact Or.inr (Or.inl (smallPred_complete hr.1 hp hT hr.2.2.2.2 hm)),hR.1,rfl⟩
      | @cons w C f B d A c j hm' ht' =>
        have hx := smallStem_complete hr hm (hm_signature hm')
        have hlen : ((f,j)::w).length≤n := by simp at hl ⊢; omega
        obtain ⟨t,hm,hrep,hc⟩ := ih hR (Back.cons hm' ht') hlen
        exact ⟨t,by simp only [smallFrontier,List.mem_cons,List.mem_append,hx]; exact Or.inr (Or.inr hm),hrep,hc⟩

def init (k e : Nat) : Small :=
  ⟨scaleExp k+6,1,initialLow k,e,scaleExp k⟩

theorem init_ready {k T e : Nat} (hd : Danger k T) :
    Ready (horizon k+5) (init k e) T := by
  have hh := (horizon_properties k).2
  refine ⟨?_,danger_frontier_floor hd,?_,?_,?_⟩
  · simpa [Rep,init,Danger,initialHigh] using hd
  · simp [init,scaleExp]; omega
  · simp [init,scaleExp]; omega
  · intro A c h hm
    exact first_exponent hd hm

def compressed (k e : Nat) : List Small := smallFrontier (horizon k+5) (init k e)

theorem compressed_iff {k T e A c : Nat} (hd : Danger k T) :
    (∃ t∈compressed k e, Rep t A ∧ t.phase=c) ↔ ∃ w, Back w T e A c := by
  constructor
  · rintro ⟨t,ht,hr,hc⟩
    obtain ⟨B,w,hrep,hw,_⟩ := smallFrontier_sound (init_ready (e:=e) hd) ht
    have he : B=A := by unfold Rep at hr hrep; omega
    exact ⟨w,by simpa [init,he,hc] using hw⟩
  · rintro ⟨w,hw⟩
    exact smallFrontier_complete (init_ready (e:=e) hd) hw (danger_log_bound hd hw)

#print axioms powMulLe_iff
#print axioms scaledLe_iff
#print axioms smallGuard_iff
#print axioms pull_rep
#print axioms ready_pull
#print axioms smallFrontier_sound
#print axioms smallFrontier_complete
#print axioms compressed_iff


end BB6.Agent2F321DirectMiddleCompressed
