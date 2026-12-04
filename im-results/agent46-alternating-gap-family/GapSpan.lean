import GapKernel

namespace BB6Coverage.Agent46Gap

/-- Left span counts all cells through the farthest one. -/
def span : List Nat → Nat
  | [] => 0
  | g::G => g+1+span G

def tailSpan : List Bool → Nat
  | [] => 0
  | b::T => (if b then 3 else 2)+tailSpan T

def phaseBase : Phase → Nat
  | .a => 2
  | .b => 3
  | .f => 4

def loss : Variant → Nat
  | .lb1 => 4
  | .rb0 => 2
  | _ => 1

def budget (p : Phase) (G : List Nat) (T : List Bool) : Nat :=
  span G + phaseBase p + tailSpan T

def boundedExit (v : Variant) (b : Nat) (s : ScanEnd) : Prop :=
  match s with
  | .exit G a T => b ≤ span G + a.val + tailSpan T + loss v
  | .halt _ _ => True

theorem bound_transfer {v a b s} (h : boundedExit v a s) (he : a=b) : boundedExit v b s := he ▸ h

/-- All scanner continuations preserve the budget exactly.  The exit loss
    is at most four, with the larger losses confined to the two variants. -/
theorem scan_budget (v : Variant) (p : Phase) (G : List Nat) (T : List Bool) :
    boundedExit v (budget p G T) (scan v p G T).stop := by
  fun_induction scan v p G T
  all_goals try subst v
  all_goals simp only [bump] 
  all_goals first
    | (rename_i ih; refine bound_transfer ih ?_; simp [budget,phaseBase,span,tailSpan] <;> omega)
    | (cases v <;> simp [boundedExit,budget,phaseBase,span,tailSpan,First.val,loss] <;> omega)
    | (simp [boundedExit,budget,phaseBase,span,tailSpan,First.val,loss] <;> omega)

def nonemptyExit (s : ScanEnd) : Prop :=
  match s with
  | .exit _ _ T => T ≠ []
  | .halt _ _ => True

theorem scan_nonempty (v : Variant) (p : Phase) (G : List Nat) (T : List Bool)
    (ht : T ≠ []) : nonemptyExit (scan v p G T).stop := by
  fun_induction scan v p G T
  all_goals try subst v
  all_goals simp only [bump]
  all_goals first
    | (rename_i ih; exact ih (by first | assumption | simp))
    | (simp [nonemptyExit,ht])

def bonus (a : First) (T : List Bool) : Nat :=
  if a = .one ∧ T = [] then 0
  else a.val + tailSpan T + (if T.length % 2 = 0 then 2 else 0)

theorem decode_span (a : First) (G : List Nat) (T : List Bool) :
    span (decode a G T).2 = span G + bonus a T := by
  fun_induction decode a G T
  case case1 => rfl
  case case2 => simp [span,bonus,First.val,tailSpan] <;> omega
  case case3 => simp [span,bonus,First.val,tailSpan] <;> omega
  case case4 => rename_i a G; cases a <;> simp [span,bonus,First.val,tailSpan] <;> omega
  case case5 => rename_i a G; cases a <;> simp [span,bonus,First.val,tailSpan] <;> omega
  case case6 =>
    rename_i a G b T d ih
    rw [ih]
    have hp : (T.length+1+1)%2=T.length%2 := by omega
    cases a <;> cases b <;> simp [span,bonus,First.val,tailSpan,afterFirst,hp] <;> omega
  case case7 =>
    rename_i a G b T d ih
    rw [ih]
    have hp : (T.length+1+1)%2=T.length%2 := by omega
    cases a <;> cases b <;> simp [span,bonus,First.val,tailSpan,afterFirst,hp] <;> omega

theorem loss_le_four (v : Variant) : loss v ≤ 4 := by cases v <;> decide

/-- Exact, nondecreasing left span for every successful return, with an
    extra two cells of growth when the decoder tail has even length. -/
theorem canonical_span (v : Variant) (G H : List Nat) (n : Nat)
    (h : canonical v G = .live n H) :
    span G + (4-loss v) ≤ span H := by
  unfold canonical at h
  have hb := scan_budget v .a G [false]
  have ht := scan_nonempty v .a G [false] (by simp)
  generalize he : scan v .a G [false] = s at hb ht h
  cases s with
  | mk k stop =>
    cases stop with
    | halt J T => simp at h
    | exit J a T =>
      simp only [ReturnResult.live.injEq] at h
      rcases h with ⟨_,hH⟩
      rw [← hH,decode_span]
      simp only [nonemptyExit] at ht
      simp [boundedExit,budget,phaseBase,tailSpan] at hb
      have hl := loss_le_four v
      simp [bonus,ht]
      omega

theorem canonical_even_span (v : Variant) (G H J : List Nat) (n k : Nat)
    (a : First) (T : List Bool)
    (hs : scan v .a G [false] = ⟨k,.exit J a T⟩)
    (he : T.length % 2 = 0)
    (h : canonical v G = .live n H) :
    span G + (6-loss v) ≤ span H := by
  unfold canonical at h
  rw [hs] at h
  simp only [ReturnResult.live.injEq] at h
  rcases h with ⟨_,hH⟩
  have hb := scan_budget v .a G [false]
  have ht := scan_nonempty v .a G [false] (by simp)
  rw [hs] at hb ht
  simp only [nonemptyExit] at ht
  simp [boundedExit,budget,phaseBase,tailSpan] at hb
  rw [← hH,decode_span]
  have hl := loss_le_four v
  simp [bonus,ht,he]
  omega

#print axioms scan_budget
#print axioms decode_span
#print axioms canonical_span
#print axioms canonical_even_span
end BB6Coverage.Agent46Gap
