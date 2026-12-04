import GapSpan

namespace BB6Coverage.Agent46Gap
open BB6Coverage Agent31Pump

def HaltsIn (v : Variant) (n : Nat) (z : Z0) : Prop :=
  (run0 (table v) n z).isSome = true ∧ run0 (table v) (n+1) z = none

theorem exec_then_halt {v n k a b} (h : Exec v n a b) (g : HaltsIn v k b) :
    HaltsIn v (n+k) a := by
  obtain ⟨z,hz,hzb⟩ := h
  rcases g with ⟨hg,hh⟩
  cases hb : run0 (table v) k b with
  | none => simp [hb] at hg
  | some t =>
    obtain ⟨u,hu,htu⟩ := run_congr (table v) k (zeq_symm hzb) hb
    have hrun := join0 hz hu
    rw [run0_add,hb] at hh
    change run0 (table v) 1 t = none at hh
    have hs : step0 (table v) t = none := by
      cases he : step0 (table v) t with
      | none => rfl
      | some x => rw [run0,he] at hh; contradiction
    have hsu := step_none_congr (table v) htu hs
    constructor
    · rw [hrun]; rfl
    · rw [run0_add,hrun]
      change run0 (table v) 1 u = none
      rw [run0,hsu]; rfl

def addReturn (n : Nat) : ReturnResult → ReturnResult
  | .halted k => .halted (n+k)
  | .live k G => .live (n+k) G

def iterate (v : Variant) : Nat → List Nat → ReturnResult
  | 0,G => .live 0 G
  | k+1,G =>
    match canonical v G with
    | .halted n => .halted n
    | .live n H => addReturn n (iterate v k H)

def resultSound (v : Variant) (G : List Nat) : ReturnResult → Prop
  | .halted n => HaltsIn v n (C G)
  | .live n H => Exec v n (C G) (C H)

theorem iterate_sound (v : Variant) (k : Nat) (G : List Nat) :
    resultSound v G (iterate v k G) := by
  induction k generalizing G with
  | zero => exact exec_refl _ _
  | succ k ih =>
    rw [iterate]
    cases he : canonical v G with
    | halted n => exact canonical_halt v G n he
    | live n H =>
      change resultSound v G (addReturn n (iterate v k H))
      have hs := canonical_live v G H n he
      have hi := ih H
      cases hh : iterate v k H with
      | halted m =>
        rw [hh] at hi
        exact exec_then_halt hs hi
      | live m J =>
        rw [hh] at hi
        exact exec_join hs hi

theorem decode_positive (a : First) (G : List Nat) (T : List Bool) :
    0 < (decode a G T).1 := by
  fun_induction decode a G T <;> simp [First.val] <;> omega

theorem canonical_positive (v : Variant) (G H : List Nat) (n : Nat)
    (h : canonical v G = .live n H) : 0 < n := by
  unfold canonical at h
  cases hs : scan v .a G [false] with
  | mk k stop =>
    rw [hs] at h
    cases stop with
    | halt J T => simp at h
    | exit J a T =>
      simp only [ReturnResult.live.injEq] at h
      have hp := decode_positive a J T
      omega

theorem iterate_live_bound (v : Variant) (k n : Nat) (G H : List Nat)
    (h : iterate v k G = .live n H) :
    k ≤ n ∧ span G + k*(4-loss v) ≤ span H := by
  induction k generalizing n G H with
  | zero =>
    simp [iterate] at h
    rcases h with ⟨rfl,rfl⟩
    simp
  | succ k ih =>
    rw [iterate] at h
    cases he : canonical v G with
    | halted m => rw [he] at h; contradiction
    | live m J =>
      rw [he] at h
      change addReturn m (iterate v k J) = .live n H at h
      cases hj : iterate v k J with
      | halted t => rw [hj] at h; contradiction
      | live t K =>
        rw [hj] at h
        simp only [addReturn,ReturnResult.live.injEq] at h
        rcases h with ⟨rfl,rfl⟩
        have hp := canonical_positive v G J m he
        have hs := canonical_span v G J m he
        obtain ⟨ht,hk⟩ := ih t J K hj
        rw [Nat.succ_mul]
        omega

theorem root_exec (v : Variant) : Exec v 32 ⟨0,[],[]⟩ (C [2,0,2]) :=
  exact_exec (root v)

theorem root_iterate_live (v : Variant) (k n : Nat) (G : List Nat)
    (h : iterate v k [2,0,2] = .live n G) :
    Exec v (32+n) ⟨0,[],[]⟩ (C G) := by
  have hi := iterate_sound v k [2,0,2]
  rw [h] at hi
  exact exec_join (root_exec v) hi

theorem root_iterate_halt (v : Variant) (k n : Nat)
    (h : iterate v k [2,0,2] = .halted n) :
    HaltsIn v (32+n) ⟨0,[],[]⟩ := by
  have hi := iterate_sound v k [2,0,2]
  rw [h] at hi
  exact exec_then_halt (root_exec v) hi

/-- All future successful boundaries stay beyond an already reached
    finite target fence; the bound is independent of the future duration. -/
theorem finite_fence (v : Variant) (G H : List Nat) (k n B : Nat)
    (h : iterate v k G = .live n H) (hG : B < span G) :
    B < span H := by
  have hs := (iterate_live_bound v k n G H h).2
  omega

#print axioms iterate_sound
#print axioms iterate_live_bound
#print axioms root_iterate_live
#print axioms root_iterate_halt
#print axioms finite_fence
end BB6Coverage.Agent46Gap
