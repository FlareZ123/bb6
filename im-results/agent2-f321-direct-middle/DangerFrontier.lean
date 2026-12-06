import DirectMiddleDanger
import Lean.Elab.Tactic.Omega

set_option maxHeartbeats 0

namespace BB6.Agent2F321DirectMiddleFrontier
open BB6.Agent2F321DirectMiddle
open BB6.Agent2F321DirectMiddleDanger

/-- Only three adjacent candidate exponents per phase can satisfy the exact
    direct-HM guard, independently of the size of the target. -/
def shortLabels (T : Nat) : List (Nat×Nat) :=
  let j := (T/4).log2
  [(1,j-2),(1,j-1),(1,j),(2,j-2),(2,j-1),(2,j)]

theorem shortLabels_complete {A c T e h : Nat} (hr : HM A c T e h) :
    (c,h)∈shortLabels T := by
  rcases hr with ⟨hc,_,_,u,hT,hlo,hhi,_,_⟩
  have hu : u≠0 := by omega
  have hdiv : T/4=u := by omega
  let j := u.log2
  have hjlo : 2^j≤u := (Nat.le_log2 hu).mp (by omega)
  have hjhi : u<2^(j+1) := (Nat.log2_lt hu).mp (by omega)
  rw [Nat.pow_succ] at hjhi
  have hB : 4*2^h≤Scale c h ∧ Scale c h≤5*2^h := by
    rcases hc with rfl | rfl <;> unfold Scale <;> omega
  have hupper : h≤j := by
    by_cases hn : h≤j
    · exact hn
    · have hp := Nat.pow_le_pow_right (by decide : 0<2) (show j+1≤h by omega)
      rw [Nat.pow_succ] at hp
      omega
  have hlower : j≤h+2 := by
    by_cases hn : j≤h+2
    · exact hn
    · have hp := Nat.pow_le_pow_right (by decide : 0<2) (show h+3≤j by omega)
      rw [Nat.pow_add,show (2:Nat)^3=8 by decide] at hp
      omega
  have he : h=j-2 ∨ h=j-1 ∨ h=j := by omega
  rcases hc with rfl | rfl <;> rcases he with he | he | he <;>
    simp [shortLabels,hdiv,←show j=u.log2 by rfl,he]

def shortPred (T e : Nat) : List (Nat×Nat×Nat) :=
  (shortLabels T).filterMap (fun (c,h) => (candidate T e c h).map (fun A => (A,c,h)))

theorem shortPred_iff {A c T e h : Nat} :
    (A,c,h)∈shortPred T e ↔ HM A c T e h := by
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
    exact List.mem_filterMap.mpr ⟨(c,h),shortLabels_complete hm,by simp [candidate_iff.mpr hm]⟩

theorem shortPred_length (T e : Nat) : (shortPred T e).length≤6 := by
  unfold shortPred
  have hh := List.length_filterMap_le
    (fun (c,h) => (candidate T e c h).map (fun A => (A,c,h))) (shortLabels T)
  simpa [shortLabels] using hh

def sigBool (p : Nat×Nat×Nat) : Bool :=
  (p.2.1==1 && p.1%8==0) || (p.2.1==2 && p.1%8==4)

theorem sigBool_iff (A c h : Nat) : sigBool (A,c,h)=true ↔ Signature A c := by
  simp [sigBool,Signature]

def stem (T e : Nat) : Option (Nat×Nat×Nat) :=
  (shortPred T e).find? sigBool

theorem stem_sound {A c T e h : Nat} (hs : stem T e=some (A,c,h)) :
    HM A c T e h ∧ Signature A c := by
  exact ⟨shortPred_iff.mp (List.mem_of_find?_eq_some hs), (sigBool_iff A c h).mp (List.find?_some hs)⟩

theorem stem_complete {A c T e h : Nat} (hT : 76≤T)
    (hr : HM A c T e h) (hs : Signature A c) :
    stem T e=some (A,c,h) := by
  cases hx : stem T e with
  | none =>
    have hn := List.find?_eq_none.mp hx (A,c,h) (shortPred_iff.mpr hr)
    exact False.elim (hn ((sigBool_iff A c h).mpr hs))
  | some p =>
    rcases p with ⟨B,d,j⟩
    obtain ⟨hr',hs'⟩ := stem_sound hx
    obtain ⟨he,hc,hj⟩ := hm_signature_pred_unique hT hr hr' hs hs'
    simp [he,hc,hj]

/-- Every legal predecessor is retained as a possible entry. Only the
    signature-compatible one can itself have a direct-HM predecessor. -/
def frontier : Nat → Nat → Nat → List (Nat×Nat)
  | 0,T,e => [(T,e)]
  | n+1,T,e => (T,e) :: ((shortPred T e).map (fun p => (p.1,p.2.1)) ++
      match stem T e with
      | none => []
      | some (A,c,_) => frontier n A c)

theorem frontier_length (n T e : Nat) : (frontier n T e).length≤7*n+1 := by
  induction n generalizing T e with
  | zero => simp [frontier]
  | succ n ih =>
    simp only [frontier,List.length_cons,List.length_append,List.length_map]
    have hb := shortPred_length T e
    split
    · simp; omega
    · rename_i A c h heq
      have hh := ih A c
      omega

theorem frontier_self (n T e : Nat) : (T,e)∈frontier n T e := by
  cases n <;> simp [frontier]

theorem hm_quarter {A c T e h : Nat} (hr : HM A c T e h) : T≤4*A := by
  rcases hr with ⟨_,_,_,u,hT,_,_,hb,_⟩
  have hh := scale_ge_offset c h
  omega

theorem Back_quarter {w T e A c} (hr : Back w T e A c) : T≤4^w.length*A := by
  induction hr with
  | nil => simp
  | @cons w A c T e Z z h hm ht ih =>
    have hq := hm_quarter hm
    simp only [List.length_cons,Nat.pow_succ,Nat.mul_assoc]
    have hM := Nat.mul_le_mul_right 4 ih
    rw [show (4^w.length*Z)*4 = 4^w.length*(4*Z) by ac_rfl] at hM
    omega

private theorem floor_step {n A c T e h : Nat} (hf : 76*4^(n+1)≤T)
    (hm : HM A c T e h) : 76*4^n≤A := by
  have hq := hm_quarter hm
  rw [Nat.pow_succ,←Nat.mul_assoc] at hf
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans hf (by simpa [Nat.mul_comm] using hq)) (by decide)

/-- The finite list is exact for every bounded reverse history, provided
    the target has sufficient scale that no internal node falls below 76. -/
theorem frontier_iff {n T e Z z : Nat} (hf : 76*4^n≤T) :
    (Z,z)∈frontier n T e ↔ ∃ w, Back w T e Z z ∧ w.length≤n := by
  induction n generalizing T e Z z with
  | zero =>
    simp only [frontier,List.mem_singleton]
    constructor
    · intro he
      cases he
      exact ⟨[],Back.nil _ _,by simp⟩
    · rintro ⟨w,hr,hl⟩
      cases hr with
      | nil => rfl
      | cons => simp at hl
  | succ n ih =>
    have hT : 76≤T := by
      have hp : 0<4^(n+1) := Nat.pow_pos (by decide)
      have hh := Nat.mul_le_mul_left 76 (show 1≤4^(n+1) by omega)
      omega
    constructor
    · intro hm
      simp only [frontier,List.mem_cons,List.mem_append,List.mem_map] at hm
      rcases hm with he | ⟨p,hp,he⟩ | hm
      · cases he
        exact ⟨[],Back.nil _ _,by simp⟩
      · rcases p with ⟨A,c,h⟩
        simp only [Prod.mk.injEq] at he
        rcases he with ⟨rfl,rfl⟩
        exact ⟨[(c,h)],Back.cons (shortPred_iff.mp hp) (Back.nil _ _),by simp⟩
      · cases hx : stem T e with
        | none => simp [hx] at hm
        | some p =>
          rcases p with ⟨A,c,h⟩
          simp only [hx] at hm
          have hh := (stem_sound hx).1
          obtain ⟨w,hr,hl⟩ := (ih (floor_step hf hh)).mp hm
          exact ⟨(c,h)::w,Back.cons hh hr,by simp; omega⟩
    · rintro ⟨w,hr,hl⟩
      cases hr with
      | nil => exact frontier_self _ _ _
      | @cons w A c T e Z z h hm ht =>
        cases ht with
        | nil =>
          simp only [frontier,List.mem_cons,List.mem_append,List.mem_map]
          exact Or.inr (Or.inl ⟨(Z,z,h),shortPred_iff.mpr hm,rfl⟩)
        | @cons w B d A c Z z j hm' ht' =>
          have hs := hm_signature hm'
          have hx := stem_complete hT hm hs
          have hw : w.length+1≤n := by simp at hl; omega
          have hmem := (ih (floor_step hf hm)).mpr ⟨(d,j)::w,Back.cons hm' ht',by simp; omega⟩
          simp only [frontier,List.mem_cons,List.mem_append,hx]
          exact Or.inr (Or.inr hmem)

private theorem danger_scale_floor (k : Nat) :
    7*(76*4^(k+8))+initialLow k≤initialHigh k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have he : initialHigh (k+1)=16777216*initialHigh k := by
      unfold initialHigh scaleExp
      rw [show 24*(k+1)+21+6=(24*k+21+6)+24 by omega,Nat.pow_add,show (2:Nat)^24=16777216 by decide]
      ac_rfl
    have hf : 4^(k+1+8)=4^(k+8)*4 := by rw [show k+1+8=(k+8)+1 by omega,Nat.pow_succ]
    rw [he,hf]
    unfold initialLow at ih ⊢
    omega

theorem danger_frontier_floor {k T : Nat} (hd : Danger k T) :
    76*4^(horizon k+5)≤T := by
  have hh := (horizon_properties k).2
  have hp := Nat.pow_le_pow_right (by decide : 0<4) (show horizon k+5≤k+8 by omega)
  have hb := danger_scale_floor k
  unfold Danger at hd
  omega

def dangerFrontier (k T e : Nat) : List (Nat×Nat) :=
  frontier (horizon k+5) T e

/-- Every possible beginning of a direct-HM suffix is listed, and every
    listed anchor has a genuine direct-HM path to the target. The output
    contains O(log k) entries for the whole infinite dangerous family. -/
theorem dangerFrontier_iff {k T e A c : Nat} (hd : Danger k T) :
    (A,c)∈dangerFrontier k T e ↔ ∃ w, Back w T e A c := by
  unfold dangerFrontier
  rw [frontier_iff (danger_frontier_floor hd)]
  constructor
  · rintro ⟨w,hr,_⟩
    exact ⟨w,hr⟩
  · rintro ⟨w,hr⟩
    exact ⟨w,hr,danger_log_bound hd hr⟩

theorem dangerFrontier_length (k T e : Nat) :
    (dangerFrontier k T e).length≤7*(horizon k+5)+1 :=
  frontier_length _ _ _

theorem dangerFrontier_large {k T e A c : Nat} (hd : Danger k T)
    (hm : (A,c)∈dangerFrontier k T e) : 76≤A := by
  obtain ⟨w,hr⟩ := (dangerFrontier_iff hd).mp hm
  have hq := Back_quarter hr
  have hl := danger_log_bound hd hr
  have hf := danger_frontier_floor hd
  have hp := Nat.pow_le_pow_right (by decide : 0<4) hl
  have h1 := Nat.mul_le_mul_left 76 hp
  have h2 := Nat.le_trans h1 hf
  have h3 := Nat.le_trans h2 hq
  exact Nat.le_of_mul_le_mul_left (by simpa [Nat.mul_comm] using h3) (Nat.pow_pos (by decide))

#print axioms shortLabels_complete
#print axioms shortPred_iff
#print axioms stem_complete
#print axioms frontier_iff
#print axioms dangerFrontier_iff
#print axioms dangerFrontier_length
#print axioms dangerFrontier_large

end BB6.Agent2F321DirectMiddleFrontier
