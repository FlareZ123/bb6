import GapExtendedKernel

namespace BB6Coverage.Agent46GapExt
open BB6Coverage Agent31Pump
open BB6Coverage.Agent46Gap (ZEq zeq_symm step_none_congr)

def pairCost (a : First) (d : Sep) (b : Run) : Nat :=
  match d,b with
  | .one,.one => a.val+4
  | .one,_ => a.val+9*b.val-5
  | .two,_ => a.val+9*b.val+10

def pushPair (a : First) (d : Sep) (b : Run) (G : List Nat) : List Nat :=
  match d,b with
  | .one,.one => (a.val+1)::G
  | .one,_ => 2::(List.replicate (b.val-2) 0 ++ ((a.val-1)::G))
  | .two,_ => 2::(List.replicate b.val 0 ++ ((a.val-2)::G))

set_option maxHeartbeats 2000000 in
theorem pair_end (v : Variant) (a : First) (d : Sep) (b : Run) (G : List Nat)
    (h : decValid a [(d,b)]) :
    Exec v (pairCost a d b) (A0 G a [(d,b)]) (A0 (pushPair a d b G) .one []) := by
  cases a <;> cases d <;> cases b <;> cases v <;> first | contradiction | exact exactE rfl

set_option maxHeartbeats 2000000 in
theorem pair_one (v : Variant) (a : First) (d : Sep) (b c : Run) (G : List Nat) (T : Tail)
    (h : decValid a ((d,b)::t1 c::T)) :
    Exec v (pairCost a d b) (A0 G a ((d,b)::t1 c::T))
      (A0 (pushPair a d b G) (First.after c) T) := by
  cases a <;> cases d <;> cases b <;> cases c <;> cases v <;> first | contradiction | exact exactE rfl

set_option maxHeartbeats 2000000 in
theorem pair_two (v : Variant) (a : First) (d : Sep) (b c : Run) (G : List Nat) (T : Tail)
    (h : decValid a ((d,b)::t2 c::T)) :
    Exec v (pairCost a d b) (A0 G a ((d,b)::t2 c::T))
      (A0 (pushPair a d b G) .one (t1 c::T)) := by
  cases a <;> cases d <;> cases b <;> cases c <;> cases v <;> first | contradiction | exact exactE rfl

def endCost (a : First) : Nat := if a = .one then 6 else a.val+16
def endWord (a : First) (G : List Nat) : List Nat := if a = .one then G else 2::(a.val-2)::G

theorem finish (v : Variant) (a : First) (G : List Nat) :
    Exec v (endCost a) (A0 G a []) (C (endWord a G)) := by
  cases a <;> cases v <;> exact exactE rfl

def decode : First → List Nat → Tail → Nat × List Nat
  | a,G,[] => (endCost a,endWord a G)
  | a,G,[(d,b)] => (pairCost a d b+6,pushPair a d b G)
  | a,G,(d,b)::(.one,c)::T =>
    let z := decode (First.after c) (pushPair a d b G) T
    (pairCost a d b+z.1,z.2)
  | a,G,(d,b)::(.two,c)::T =>
    let z := decode .one (pushPair a d b G) (t1 c::T)
    (pairCost a d b+z.1,z.2)
termination_by _ _ T => T.length

theorem decode_sound (v : Variant) (a : First) (G : List Nat) (T : Tail) :
    decValid a T → Exec v (decode a G T).1 (A0 G a T) (C (decode a G T).2) := by
  fun_induction decode a G T
  all_goals intro h
  case case1 => exact finish _ _ _
  case case2 => exact joinE (pair_end _ _ _ _ _ h) (finish _ .one _)
  case case3 =>
    apply joinE (pair_one _ _ _ _ _ _ _ h)
    apply_assumption
    rename_i c G T _
    cases c <;> cases T <;> trivial
  case case4 =>
    apply joinE (pair_two _ _ _ _ _ _ _ h)
    apply_assumption
    trivial

inductive ReturnResult where
  | halted (cost : Nat)
  | live (cost : Nat) (G : List Nat)
  deriving DecidableEq, Repr

def canonical (v : Variant) (G : List Nat) : ReturnResult :=
  let s := scan v .a G [u]
  match s.stop with
  | .halt .. => .halted s.cost
  | .exit H a T =>
    let d := decode a H T
    .live (s.cost+d.1) d.2

theorem canonical_live (v : Variant) (G H : List Nat) (n : Nat)
    (h : canonical v G = .live n H) : Exec v n (C G) (C H) := by
  unfold canonical at h
  have hs := scan_sound v .a G [u]
  have hv := scan_valid v .a G [u]
  change Exec v _ (C G) _ at hs
  generalize he : scan v .a G [u] = s at hs hv h
  cases s with
  | mk k stop =>
    cases stop with
    | halt J b T => simp at h
    | exit J a T =>
      simp only [ScanEnd.cfg] at hs
      change decValid a T at hv
      have hd := decode_sound v a J T hv
      have hr := joinE hs hd
      simp only [ReturnResult.live.injEq] at h
      rcases h with ⟨hn,hH⟩
      rw [← hn,← hH]
      exact hr

theorem canonical_halt (v : Variant) (G : List Nat) (n : Nat)
    (h : canonical v G = .halted n) :
    (run0 (table v) n (C G)).isSome = true ∧
    run0 (table v) (n+1) (C G) = none := by
  unfold canonical at h
  have hs := scan_sound v .a G [u]
  change Exec v _ (C G) _ at hs
  generalize he : scan v .a G [u] = s at hs h
  cases s with
  | mk k stop =>
    cases stop with
    | exit J a T => simp at h
    | halt J b T =>
      simp only [ReturnResult.halted.injEq] at h
      subst n
      simp only [ScanEnd.cfg] at hs
      obtain ⟨z,hz,hze⟩ := hs
      have hh := step_none_congr (table v) (zeq_symm hze) (f_halt v b J T)
      constructor
      · rw [hz]; rfl
      · rw [run0_add,hz]
        change (run0 (table v) 1 z) = none
        rw [run0,hh]; rfl

theorem scan_a_positive (v : Variant) (G : List Nat) (T : Tail) :
    3 ≤ (scan v .a G T).cost := by
  cases G with
  | nil => rw [scan.eq_1]; change 3 ≤ 4; omega
  | cons g G =>
    match g with
    | 0 => rw [scan.eq_2]; change 3 ≤ 3; omega
    | 1 => rw [scan.eq_3]; simp [bump]
    | 2 => rw [scan.eq_4]; simp [bump]; omega
    | 3 => rw [scan.eq_5]; simp [bump]; omega
    | n+4 => rw [scan.eq_6]; change 3 ≤ 4; omega

theorem canonical_positive (v : Variant) (G H : List Nat) (n : Nat)
    (h : canonical v G = .live n H) : 0 < n := by
  unfold canonical at h
  have hp := scan_a_positive v G [u]
  generalize he : scan v .a G [u] = s at hp h
  cases s with
  | mk k stop =>
    cases stop with
    | halt J b T => simp at h
    | exit J a T =>
      simp only [ReturnResult.live.injEq] at h
      rcases h with ⟨hn,hH⟩
      change 3 ≤ k at hp
      omega

#print axioms root
#print axioms scan_sound
#print axioms scan_valid
#print axioms decode_sound
#print axioms canonical_live
#print axioms canonical_halt
#print axioms canonical_positive
end BB6Coverage.Agent46GapExt
