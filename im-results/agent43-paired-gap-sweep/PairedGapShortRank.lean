import PairedGapDrift
set_option autoImplicit false
namespace BB6.Agent43.PairedGapSweep
open Q

def prependAlts (a : Nat) (c : CarryCode) : CarryCode :=
  match a with
  | 0 => c
  | a+1 => .alt (prependAlts a c)

theorem prependAlts_input (a : Nat) (c : CarryCode) :
    (prependAlts a c).input = xs a++c.input := by
  induction a with
  | zero => rfl
  | succ a ih => simp only [prependAlts,CarryCode.input,ih,xs,List.cons_append,List.nil_append]

theorem prependAlts_rank (a : Nat) (c : CarryCode) :
    (prependAlts a c).crossCount = c.crossCount := by
  induction a with
  | zero => rfl
  | succ a ih => exact ih

theorem prependAlts_ending (a : Nat) (c : CarryCode) :
    (prependAlts a c).ending = c.ending := by
  induction a with
  | zero => rfl
  | succ a ih => exact ih

def shortCode (a : Nat) (gs : List Nat) : CarryCode :=
  match gs with
  | [] => prependAlts a .one
  | g::gs => prependAlts a (.cross (shortCode g gs))

/-- The terminal separator is not another crossing in the recursive
    code: exactly one unit of separator rank is removed. -/
theorem shortCode_spec (a : Nat) (gs : List Nat) :
    (shortCode a gs).input = sepWord a gs 0 ∧
    (shortCode a gs).crossCount = gs.length ∧
    (shortCode a gs).ending = .one := by
  induction gs generalizing a with
  | nil =>
    simp only [shortCode,prependAlts_input,prependAlts_rank,prependAlts_ending,
      CarryCode.input,CarryCode.crossCount,CarryCode.ending,sepWord,sepBody,xs,List.length_nil, and_self]
  | cons g gs ih =>
    obtain ⟨hi,hr,he⟩ := ih g
    simp only [shortCode,prependAlts_input,prependAlts_rank,prependAlts_ending,
      CarryCode.input,CarryCode.crossCount,CarryCode.ending,hi,hr,he,
      List.length_cons,true_and]
    simp [sepWord,sepBody,j_eq,xs,List.cons_append]

/-- Short B0 calls are strictly lower-rank terminal calls, rather than
    recursive calls on a longer word of the original rank. -/
theorem short_B0_reentry (a : Nat) (gs : List Nat) :
    ∃ c : CarryCode, c.input = false::gapWord a gs 0 ∧
      c.ending = .one ∧ c.crossCount < gs.length+1 := by
  obtain ⟨hi,hr,he⟩ := shortCode_spec (a+1) gs
  exact ⟨shortCode (a+1) gs,hi,he,by omega⟩

/-- B-X with exactly one remaining X reaches C1 on a terminal
    code of strictly smaller rank after its first counted exit. -/
theorem short_X_reentry (v : Variant) (a : Nat) (gs : List Nat) :
    ∃ c : CarryCode, c.input = sepWord (a+3) gs 0 ∧
      c.ending = .one ∧ c.crossCount < gs.length+1 ∧
      Scan v B (gapWord a gs 1) [false] C c.input := by
  obtain ⟨hi,hr,he⟩ := shortCode_spec (a+3) gs
  refine ⟨shortCode (a+3) gs,hi,he,by omega,?_⟩
  rw [hi]
  exact gap_B0 v a gs 0

#print axioms shortCode_spec
#print axioms short_B0_reentry
#print axioms short_X_reentry
end BB6.Agent43.PairedGapSweep
