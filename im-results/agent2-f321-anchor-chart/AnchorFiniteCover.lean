import AnchorAffineChart
import Lean.Elab.Tactic.Omega

namespace BB6.Agent2F321AnchorChart

/-- Composition of the chart and of the guard conjunction. -/
theorem endChart_append (q : Chart) (u v : List Letter) :
    endChart q (u++v)=endChart (endChart q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons z u ih => simpa [endChart] using ih (q.next z)

theorem legal_append (q : Chart) (r : Int) (u v : List Letter) :
    Legal q r (u++v) ↔ Legal q r u ∧ Legal (endChart q u) r v := by
  induction u generalizing q with
  | nil => simp [Legal,endChart]
  | cons z u ih =>
      simp only [List.cons_append,Legal,endChart,ih]
      exact and_assoc.symm

theorem highChart_formula (q : Chart) (h : Nat) :
    endChart q (List.replicate h .high)=
      ⟨q.e+(h:Int),(2:Int)^h*q.b,2^h*q.m⟩ := by
  induction h generalizing q with
  | zero => simp [endChart]
  | succ h ih =>
      simp only [List.replicate_succ,endChart,Chart.next,ih,Chart.high,Int.natCast_succ]
      congr 1
      · omega
      · rw [Int.pow_succ,Int.mul_assoc]
      · rw [Nat.pow_succ,Nat.mul_assoc]

private theorem pow_two_lower (n : Nat) : n+1≤2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

/-- A legal initial High block from a small-second anchor at most 2^k
cannot have more than k letters, for k≥2. -/
theorem leading_high_bound {r c k h : Nat} (hk : 2≤k) (hr : r≤2^k)
    (hc : c=1 ∨ c=2) (hl : Legal (Chart.anchor c) r (List.replicate h .high)) : h≤k := by
  obtain ⟨a,d,_,hrep⟩ := chart_run (anchor_rep r c) hl
  have hv := rep_valid hrep
  rw [highChart_formula] at hv
  unfold Valid Chart.anchor Chart.x Chart.v at hv
  simp only [Nat.mul_zero, Int.natCast_zero, Int.zero_mul, Int.sub_zero] at hv
  have hp : (2:Int)^h=(2^h:Nat) := by simp
  rw [hp] at hv
  have hmul : 4*(2^h:Nat)≤r+c+3+h := by
    rcases hc with hc | hc
    · subst c
      simp at hv
      omega
    · subst c
      simp at hv
      omega
  have hlow := pow_two_lower h
  by_cases hle : h≤k
  · exact hle
  exfalso
  have hpow : 2^(k+1)≤2^h := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_succ] at hpow
  have hk4 : 4≤2^k := Nat.pow_le_pow_right (by decide : 0<2) hk
  omega

/-- The first Far gives slope magnitude at least three; every subsequent
letter multiplies its magnitude by at least two. -/
theorem slope_growth (q : Chart) (w : List Letter) :
    2^w.length*q.m≤(endChart q w).m := by
  induction w generalizing q with
  | nil => simp [endChart]
  | cons z w ih =>
      simp only [List.length_cons,Nat.pow_succ,Nat.mul_assoc,endChart]
      have hm : 2*q.m≤(q.next z).m := by cases z <;> simp [Chart.next,Chart.high,Chart.far] <;> omega
      exact Nat.le_trans (Nat.mul_le_mul_left _ hm) (ih (q.next z))

theorem e_growth (q : Chart) (w : List Letter) :
    (endChart q w).e≤q.e+6*(w.length:Int) := by
  induction w generalizing q with
  | nil => simp [endChart]
  | cons z w ih =>
      have he := ih (q.next z)
      cases z <;> simp only [endChart,Chart.next,Chart.high,Chart.far,List.length_cons,Int.natCast_succ] at * <;> omega

/-- Split any word at its first Far (or certify that it is entirely High). -/
theorem first_far (w : List Letter) :
    (∃ h, w=List.replicate h .high) ∨
    (∃ h tail, w=List.replicate h .high++(.far::tail)) := by
  induction w with
  | nil => exact Or.inl ⟨0,rfl⟩
  | cons z w ih =>
      cases z with
      | far => exact Or.inr ⟨0,w,rfl⟩
      | high =>
          rcases ih with ⟨h,rfl⟩ | ⟨h,tail,rfl⟩
          · exact Or.inl ⟨h+1,by simp [List.replicate_succ]⟩
          · exact Or.inr ⟨h+1,tail,by simp [List.replicate_succ]⟩

/-- Two distinct legal starting anchors constrain the chart slope by the
    maximum starting counter plus its linear rank growth. -/
theorem two_legal_slope_bound {r s c N : Nat} {w : List Letter}
    (hrs : r<s) (hsN : s≤N)
    (hr : Legal (Chart.anchor c) r w) (hs : Legal (Chart.anchor c) s w) :
    (endChart (Chart.anchor c) w).m≤N+c+6*w.length := by
  obtain ⟨a,d,_,hrep⟩ := chart_run (anchor_rep r c) hr
  obtain ⟨A,D,_,hrep'⟩ := chart_run (anchor_rep s c) hs
  let q := endChart (Chart.anchor c) w
  have h1 : Valid q r := rep_valid hrep
  have h2 : Valid q s := rep_valid hrep'
  have hm := Int.mul_le_mul_of_nonneg_left (show (r:Int)+1≤(s:Int) by omega) (Int.natCast_nonneg q.m)
  rw [Int.mul_add,Int.mul_one] at hm
  have he : q.e≤(c:Int)+5+6*(w.length:Int) := e_growth (Chart.anchor c) w
  unfold Valid Chart.x Chart.v at h1 h2
  change q.m≤N+c+6*w.length
  omega

/-- Uniform finite-depth collapse: for R≤2^k, any fixed guarded word of
length 2k+4 is legal for at most one starting anchor with fixed c∈{1,2}.
This permits an entirely executable finite superset of all dangerous anchors,
including terminal words longer than the explored depth. -/
theorem depth_unique {r s c k : Nat} {w : List Letter}
    (hk : 2≤k) (hc : c=1 ∨ c=2) (hrN : r≤2^k) (hsN : s≤2^k)
    (hlen : w.length=2*k+4)
    (hr : Legal (Chart.anchor c) r w) (hs : Legal (Chart.anchor c) s w) : r=s := by
  by_cases heq : r=s
  · exact heq
  have hupper : (endChart (Chart.anchor c) w).m≤2^k+c+6*w.length := by
    by_cases hlt : r<s
    · exact two_legal_slope_bound hlt hsN hr hs
    · exact two_legal_slope_bound (by omega : s<r) hrN hs hr
  rcases first_far w with ⟨h,hw⟩ | ⟨h,tail,hw⟩
  · subst w
    have h := leading_high_bound hk hrN hc hr
    simp at hlen
    omega
  · subst w
    have hh := (legal_append _ _ _ _).mp hr
    have hb := leading_high_bound hk hrN hc hh.1
    have htail : k+3≤tail.length := by simp at hlen; omega
    have hpow : 2^(k+3)≤2^tail.length := Nat.pow_le_pow_right (by decide) htail
    have hbase : (endChart (Chart.anchor c) (List.replicate h .high)).far.m=3 := by
      rw [highChart_formula]
      simp [Chart.anchor,Chart.far]
    have hlow := slope_growth ((endChart (Chart.anchor c) (List.replicate h .high)).far) tail
    rw [hbase] at hlow
    rw [endChart_append] at hupper
    change (endChart ((endChart (Chart.anchor c) (List.replicate h .high)).far) tail).m≤_ at hupper
    have hp := pow_two_lower k
    have hk4 : 4≤2^k := Nat.pow_le_pow_right (by decide : 0<2) hk
    rw [Nat.pow_add] at hpow
    rw [hlen] at hupper
    rw [show (2:Nat)^3=8 by decide] at hpow
    omega


/-- Any word of this exact depth has at most one input in the clipped range. -/
def SingletonAt (q : Chart) (B : Bounds) (fuel : Nat) : Prop :=
  ∀ w : List Letter, w.length=fuel → ∀ r s : Int,
    (wordBounds q B w).mem r → (wordBounds q B w).mem s → r=s

def terminalList (q : Chart) (B : Bounds) : List Int :=
  match terminalRoot q with
  | none => []
  | some r => if B.lo≤r ∧ r≤B.hi then [r] else []

theorem terminalList_mem (q : Chart) (B : Bounds) (r : Int) :
    r∈terminalList q B ↔ B.mem r ∧ Terminal q r := by
  rw [←terminalRoot_iff]
  unfold terminalList Bounds.mem
  cases h : terminalRoot q with
  | none => simp
  | some s =>
      simp only [Option.some.injEq]
      split <;> simp_all <;> omega

/-- Guard-pruned executable exploration. At the depth cutoff one keeps the
    lower endpoint of each nonempty live interval. The singleton theorem is
    what turns this representative into a sound cover for all word lengths. -/
def cutCover : Nat → Chart → Bounds → List Int
  | 0, _, B => if B.lo≤B.hi then [B.lo] else []
  | n+1, q, B =>
      if B.lo≤B.hi then
        terminalList q B ++
        cutCover n q.high (B.clipHigh q) ++
        cutCover n q.far (B.clipFar q)
      else []

theorem singleton_child {q B n} (hs : SingletonAt q B (n+1)) (z : Letter) :
    SingletonAt (q.next z) (B.clip q z) n := by
  intro w hw r s hr hs'
  apply hs (z::w) (by simp [hw]) r s
  · exact hr
  · exact hs'

/-- No terminal word of any finite length can escape the cover. -/
theorem cutCover_complete {fuel q B r w}
    (hs : SingletonAt q B fuel) (hb : B.mem r)
    (hl : Legal q r w) (ht : Terminal (endChart q w) r) :
    r∈cutCover fuel q B := by
  induction fuel generalizing q B w with
  | zero =>
      have hle : B.lo≤B.hi := Int.le_trans hb.1 hb.2
      have hmin : B.mem B.lo := ⟨Int.le_refl _,hle⟩
      have he := hs [] rfl r B.lo hb hmin
      simp [cutCover,hle,he]
  | succ n ih =>
      have hle : B.lo≤B.hi := Int.le_trans hb.1 hb.2
      simp only [cutCover,ite_eq_left hle,List.mem_append]
      cases w with
      | nil =>
          exact Or.inl (Or.inl ((terminalList_mem q B r).mpr ⟨hb,ht⟩))
      | cons z w =>
          cases z with
          | high =>
              have hB := (clipHigh_mem B q r).mpr ⟨hb,hl.1⟩
              have hm := ih (singleton_child hs .high) hB hl.2 ht
              exact Or.inl (Or.inr hm)
          | far =>
              have hB := (clipFar_mem B q r).mpr ⟨hb,hl.1⟩
              exact Or.inr (ih (singleton_child hs .far) hB hl.2 ht)

/-- Every returned candidate is either an exact early terminal or follows a
    genuine H/F word through the depth cutoff. No unguarded false paths. -/
theorem cutCover_sound {fuel q B r} (hr : r∈cutCover fuel q B) :
    B.mem r ∧ ((∃ w : List Letter, w.length<fuel ∧ Legal q r w ∧ Terminal (endChart q w) r) ∨
      ∃ w : List Letter, w.length=fuel ∧ Legal q r w) := by
  induction fuel generalizing q B with
  | zero =>
      unfold cutCover at hr
      split at hr
      · rename_i hle
        simp at hr
        subst r
        exact ⟨⟨Int.le_refl _,hle⟩,Or.inr ⟨[],rfl,trivial⟩⟩
      · simp at hr
  | succ n ih =>
      unfold cutCover at hr
      split at hr
      · simp only [List.mem_append] at hr
        rcases hr with (ht | hh) | hf
        · have ht' := (terminalList_mem q B r).mp ht
          exact ⟨ht'.1,Or.inl ⟨[],by simp, trivial,ht'.2⟩⟩
        · obtain ⟨hB,hw⟩ := ih hh
          obtain ⟨hb,hg⟩ := (clipHigh_mem B q r).mp hB
          refine ⟨hb,?_⟩
          rcases hw with ⟨w,hn,hl,ht⟩ | ⟨w,hn,hl⟩
          · exact Or.inl ⟨.high::w,by simp; omega,⟨hg,hl⟩,ht⟩
          · exact Or.inr ⟨.high::w,by simp [hn],⟨hg,hl⟩⟩
        · obtain ⟨hB,hw⟩ := ih hf
          obtain ⟨hb,hg⟩ := (clipFar_mem B q r).mp hB
          refine ⟨hb,?_⟩
          rcases hw with ⟨w,hn,hl,ht⟩ | ⟨w,hn,hl⟩
          · exact Or.inl ⟨.far::w,by simp; omega,⟨hg,hl⟩,ht⟩
          · exact Or.inr ⟨.far::w,by simp [hn],⟨hg,hl⟩⟩
      · simp at hr

/-- The guard-pruned depth 2k+4 chart intervals over [0,2^k] are singletons. -/
theorem anchor_singleton (k c : Nat) (hk : 2≤k) (hc : c=1 ∨ c=2) :
    SingletonAt (Chart.anchor c) ⟨0,(2^k:Nat)⟩ (2*k+4) := by
  intro w hlen r s hr hs
  obtain ⟨hr,hlr⟩ := (wordBounds_mem _ _ _ _).mp hr
  obtain ⟨hs,hls⟩ := (wordBounds_mem _ _ _ _).mp hs
  change 0≤r ∧ r≤(2^k:Nat) at hr
  change 0≤s ∧ s≤(2^k:Nat) at hs
  have hrc : (r.toNat:Int)=r := Int.toNat_of_nonneg hr.1
  have hsc : (s.toNat:Int)=s := Int.toNat_of_nonneg hs.1
  have hrN : r.toNat≤2^k := by have h := hr.2; omega
  have hsN : s.toNat≤2^k := by have h := hs.2; omega
  have h := depth_unique hk hc hrN hsN hlen
    (by rw [hrc]; exact hlr) (by rw [hsc]; exact hls)
  omega

def anchorCandidates (k c : Nat) : List Int :=
  cutCover (2*k+4) (Chart.anchor c) ⟨0,(2^k:Nat)⟩

/-- A fully computable finite cover of all terminal-before-reset anchors
    in the entire dyadic window, with no cutoff on the true terminal word. -/
theorem anchorCandidates_complete {k c r t : Nat} {w : List Letter}
    (hk : 2≤k) (hc : c=1 ∨ c=2) (hrN : r≤2^k) (hw : Run w r c (t+1) t) :
    (r:Int)∈anchorCandidates k c := by
  obtain ⟨hl,hr⟩ := run_chart (anchor_rep r c) hw
  have ht := (terminal_iff hr).mpr rfl
  have hb : (Bounds.mk 0 (2^k:Nat)).mem (r:Int) := by
    change 0≤(r:Int) ∧ (r:Int)≤(2^k:Nat)
    omega
  exact cutCover_complete (anchor_singleton k c hk hc) hb hl ht

#print axioms depth_unique
#print axioms cutCover_complete
#print axioms cutCover_sound
#print axioms anchor_singleton
#print axioms anchorCandidates_complete
end BB6.Agent2F321AnchorChart
