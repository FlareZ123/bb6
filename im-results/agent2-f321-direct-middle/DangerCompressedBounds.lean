import DangerCompressed
import Lean.Elab.Tactic.Omega
set_option maxHeartbeats 300000
namespace BB6.Agent2F321DirectMiddleCompressed
open BB6.Agent2F321DirectMiddle
open BB6.Agent2F321DirectMiddleDanger
open BB6.Agent2F321DirectMiddleFrontier

private theorem ready_large_local {n s T} (hr : Ready n s T) : 76≤T := by
  have hp : 0<4^n := Nat.pow_pos (by decide)
  have hh := Nat.mul_le_mul_left 76 (show 1≤4^n by omega)
  have hf := hr.2.1
  omega

/-- Small record bounds after at most i inverse epochs. -/
def Bounded (m i : Nat) (s : Small) : Prop :=
  s.j≤m ∧ m≤s.j+i ∧ s.p≤m+6 ∧ m≤s.p+2*i ∧ s.low≤28*(m+5)

theorem bounded_mono {m i j s} (hb : Bounded m i s) (hij : i≤j) :
    Bounded m j s := by
  unfold Bounded at hb ⊢
  omega

theorem bounded_pull {m i s T A c h} (hb : Bounded m i s)
    (hl : LabelBound s T) (hm : HM A c T s.phase h) :
    Bounded m (i+1) (pull s c h) := by
  obtain ⟨hh,hh'⟩ := hl A c h hm
  have hc : c≤2 := by rcases hm.1 with rfl | rfl <;> decide
  unfold Bounded at hb ⊢
  change h≤m ∧ m≤h+(i+1) ∧ min (s.p-2) h≤m+6 ∧
    m≤min (s.p-2) h+2*(i+1) ∧ s.low/4+7*(c+3+h)≤28*(m+5)
  omega

theorem smallFrontier_bounded {m d n s T} (hr : Ready n s T)
    (hb : Bounded m d s) {t : Small} (ht : t∈smallFrontier n s) :
    Bounded m (d+n) t := by
  induction n generalizing d s T with
  | zero =>
    simp [smallFrontier] at ht
    subst t
    simpa using hb
  | succ n ih =>
    have hp : 3≤s.p := by have h := hr.2.2.1; omega
    have hT := ready_large_local hr
    simp only [smallFrontier,List.mem_cons,List.mem_append] at ht
    rcases ht with rfl | hm | hm
    · exact bounded_mono hb (by omega)
    · obtain ⟨A,hrep,hh,he⟩ := smallPred_sound hr.1 hp hT hm
      rw [he]
      exact bounded_mono (bounded_pull hb hr.2.2.2.2 hh) (by omega)
    · cases hx : smallStem s with
      | none => simp [hx] at hm
      | some b =>
        simp only [hx] at hm
        obtain ⟨B,hrep,hb',he⟩ := smallPred_sound hr.1 hp hT (List.mem_of_find?_eq_some hx)
        have hR : Ready n b B := by rw [he]; exact ready_pull hr hb'
        have hbound : Bounded m (d+1) b := by rw [he]; exact bounded_pull hb hr.2.2.2.2 hb'
        have hh := ih hR hbound hm
        exact bounded_mono hh (by omega)

theorem init_bounded (k e : Nat) : Bounded (scaleExp k) 0 (init k e) := by
  unfold Bounded init scaleExp initialLow
  dsimp
  omega

theorem compressed_bounded {k T e : Nat} (hd : Danger k T)
    {t : Small} (ht : t∈compressed k e) :
    Bounded (scaleExp k) (horizon k+5) t := by
  have hh := smallFrontier_bounded (init_ready (e:=e) hd) (init_bounded k e) ht
  simpa using hh

private theorem scale_low_bound (k : Nat) : 28*(scaleExp k+5)≤initialHigh k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have he : initialHigh (k+1)=16777216*initialHigh k := by
      unfold initialHigh scaleExp
      rw [show 24*(k+1)+21+6=(24*k+21+6)+24 by omega,Nat.pow_add,show (2:Nat)^24=16777216 by decide]
      ac_rfl
    rw [he]
    unfold scaleExp at ih ⊢
    omega

theorem smallPred_length (s : Small) : (smallPred s).length≤4 := by
  unfold smallPred
  have hh := List.length_filterMap_le
    (fun (c,h) => if smallGuard s c h then some (pull s c h) else none) (labels s)
  simpa [labels] using hh

theorem smallFrontier_length (n : Nat) (s : Small) :
    (smallFrontier n s).length≤5*n+1 := by
  induction n generalizing s with
  | zero => simp [smallFrontier]
  | succ n ih =>
    simp only [smallFrontier,List.length_cons,List.length_append]
    have hb := smallPred_length s
    split
    · simp; omega
    · rename_i t he
      have hh := ih t
      omega

theorem compressed_length (k e : Nat) :
    (compressed k e).length≤5*(horizon k+5)+1 := smallFrontier_length _ _

#print axioms compressed_bounded
#print axioms compressed_length

end BB6.Agent2F321DirectMiddleCompressed
