import GapExtendedDecoder
set_option linter.unusedSimpArgs false
namespace BB6Coverage.Agent46GapExt

def tailSpan : Tail → Nat
  | [] => 0
  | (d,r)::T => d.val+r.val+tailSpan T

def phaseBase : Phase → Nat
  | .a => 2
  | .b h extra => (if extra then 3 else 2)+h.val
  | .f h => 1+h.val

def budget (p : Phase) (G : List Nat) (T : Tail) : Nat := span G + phaseBase p + tailSpan T

def boundedExit (b : Nat) (s : ScanEnd) : Prop :=
  match s with
  | .exit G a T => b ≤ span G + a.val + tailSpan T + 1
  | .halt .. => True

theorem bound_transfer {a b s} (h : boundedExit a s) (he : b ≤ a) : boundedExit b s := by
  cases s <;> simp [boundedExit] at * <;> omega

set_option maxHeartbeats 2000000 in
theorem scan_budget (v : Variant) (p : Phase) (G : List Nat) (T : Tail) :
    boundedExit (budget p G T) (scan v p G T).stop := by
  fun_induction scan v p G T
  all_goals try subst v
  all_goals simp only [bump]
  all_goals first
    | (rename_i ih; refine bound_transfer ih ?_; simp [budget,phaseBase,span,tailSpan,u,t1,t2,bt,bh,bm,Sep.val,Run.val,Small.val,Small.run,Small.inc,First.val] <;> try omega)
    | (simp [boundedExit,budget,phaseBase,span,tailSpan,u,t1,t2,bt,bh,bm,Sep.val,Run.val,Small.val,Small.run,Small.inc,First.val] <;> try omega)
  all_goals try (rename_i h extra T; cases h <;> cases extra <;> simp [budget,phaseBase,span,tailSpan,u,t1,t2,bt,bh,bm,Sep.val,Run.val,Small.val,Small.run,Small.inc,First.val,boundedExit] <;> omega)
  all_goals try (rename_i h G T; cases h <;> simp [budget,phaseBase,span,tailSpan,u,t1,t2,bt,bh,bm,Sep.val,Run.val,Small.val,Small.run,Small.inc,First.val,boundedExit] <;> omega)
  all_goals try (rename_i h T; cases h <;> simp [budget,phaseBase,span,tailSpan,u,t1,t2,bt,bh,bm,Sep.val,Run.val,Small.val,Small.run,Small.inc,First.val,boundedExit] <;> omega)
  all_goals try (rename_i h n G T; cases h <;> simp [budget,phaseBase,span,tailSpan,u,t1,t2,bt,bh,bm,Sep.val,Run.val,Small.val,Small.run,Small.inc,First.val,boundedExit] <;> omega)
  all_goals try (rename_i h extra G T; cases h <;> cases extra <;> simp [budget,phaseBase,span,tailSpan,u,t1,t2,bt,bh,bm,Sep.val,Run.val,Small.val,Small.run,Small.inc,First.val,boundedExit] <;> omega)
  all_goals try (rename_i h extra n G T; cases h <;> cases extra <;> simp [budget,phaseBase,span,tailSpan,u,t1,t2,bt,bh,bm,Sep.val,Run.val,Small.val,Small.run,Small.inc,First.val,boundedExit] <;> omega)

def nonemptyExit (s : ScanEnd) : Prop :=
  match s with
  | .exit _ _ T => T ≠ []
  | .halt .. => True

theorem scan_nonempty (v : Variant) (p : Phase) (G : List Nat) (T : Tail)
    (ht : T ≠ []) : nonemptyExit (scan v p G T).stop := by
  fun_induction scan v p G T
  all_goals try subst v
  all_goals simp only [bump]
  all_goals first
    | (rename_i ih; exact ih (by first | assumption | simp [bt,bm] <;> split <;> simp))
    | (simp [nonemptyExit,ht,bt,bm] <;> split <;> simp)

/-- The extra separator contributes one extra cell; all pair rewrites
    transport the physical mass exactly, including the synthetic run. -/
theorem push_span (a : First) (d : Sep) (b : Run) (G : List Nat)
    (h : decValid a [(d,b)]) : span (pushPair a d b G) = span G+a.val+d.val+b.val := by
  cases a <;> cases d <;> cases b <;> first | contradiction | simp [pushPair,span,First.val,Sep.val,Run.val] <;> omega

def extraSpan (a : First) (T : Tail) : Nat := if a = .one ∧ T = [] then 1 else 0

theorem decode_span (a : First) (G : List Nat) (T : Tail) (h : decValid a T) :
    span G + a.val + tailSpan T ≤ span (decode a G T).2 + extraSpan a T := by
  fun_induction decode a G T
  case case1 => rename_i a G; cases a <;> simp [extraSpan,endWord,span,First.val,tailSpan] <;> omega
  case case2 =>
    rename_i a G d b
    have hp := push_span a d b G h
    simp [extraSpan,tailSpan] at *
    omega
  case case3 =>
    rename_i a G d b c T z ih
    have hp := push_span a d b G (by cases a <;> cases d <;> first | exact h | trivial)
    have hv : decValid (First.after c) T := by cases c <;> cases T <;> trivial
    have hh := ih hv
    dsimp [z]
    cases c <;> simp [extraSpan,tailSpan,First.after,First.val,Sep.val,Run.val] at * <;> omega
  case case4 =>
    rename_i a G d b c T z ih
    have hp := push_span a d b G (by cases a <;> cases d <;> first | exact h | trivial)
    have hh := ih (by trivial)
    dsimp [z]
    simp [extraSpan,tailSpan,First.val,Sep.val,t1] at *
    omega

theorem canonical_span (v : Variant) (G H : List Nat) (n : Nat)
    (h : canonical v G = .live n H) : span G+3 ≤ span H := by
  unfold canonical at h
  have hb := scan_budget v .a G [u]
  have ht := scan_nonempty v .a G [u] (by simp)
  have hv := scan_valid v .a G [u]
  generalize he : scan v .a G [u] = s at hb ht hv h
  cases s with
  | mk k stop =>
    cases stop with
    | halt J b T => simp at h
    | exit J a T =>
      simp only [ReturnResult.live.injEq] at h
      rcases h with ⟨_,hH⟩
      have hd := decode_span a J T hv
      change T ≠ [] at ht
      simp [extraSpan,ht] at hd
      simp [boundedExit,budget,phaseBase,tailSpan,u,t1,Run.val,Sep.val] at hb
      rw [← hH]
      omega

#print axioms scan_budget
#print axioms scan_nonempty
#print axioms decode_span
#print axioms canonical_span
end BB6Coverage.Agent46GapExt
