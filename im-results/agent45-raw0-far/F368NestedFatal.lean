import F368BlockScan
namespace F368
namespace NestedFatal

-- These are physical nearest-first words, not binary data codes.
def U : List Bool := [false,true,false,true,false,true]
def V : List Bool := [false,true,false,false,false,true]
def X : List Bool := [true,false,true,false,true,true]
def Y : List Bool := [false,true,true,true,false,true]
def Z : List Bool := [false,true,false,true,false,false]
def A : List Bool := [false,true]
def B : List Bool := [false,true,false,true,false,false,false,true]
def C : List Bool := [false,true,false,true,true]
def word (w : List Bool) (l : Tape) : Tape := pairs (bitWords w) l

theorem word_cons (b : Bool) (w : List Bool) (l : Tape) :
    word (b::w) l = pre (if b then V else U) (word w l) := by
  unfold word bitWords
  rw [List.flatMap_cons,pairs_append]
  cases b <;> rfl

theorem pre_repeat_succ (w : List Bool) (k : Nat) (l : Tape) :
    pre (repeats w (k+1)) l = pre w (pre (repeats w k) l) := by
  simp only [repeats,List.replicate_succ,List.flatten_cons,pre_append]

theorem pre_repeat_succ_right (w : List Bool) (k : Nat) (l : Tape) :
    pre (repeats w k) (pre w l) = pre (repeats w (k+1)) l := by
  rw [← pre_append,repeats_comm,pre_append,pre_repeat_succ]

theorem extraBlock (b : Bool) (l r : Tape) :
    run (if b then 10 else 8) (d (pre A (pre (if b then V else U) l)) r) =
      some (d (pre A l) (pre Y r)) := by cases b <;> rfl

theorem extraScan (w : List Bool) (l r : Tape) :
    ∃ n, run n (d (pre A (word w l)) r) =
      some (d (pre A l) (pre (repeats Y w.length) r)) := by
  induction w generalizing l r with
  | nil => exact ⟨0,rfl⟩
  | cons b w ih =>
    obtain ⟨n,hn⟩ := ih l (pre Y r)
    refine ⟨(if b then 10 else 8)+n,?_⟩
    rw [word_cons]
    have h := run_comp (extraBlock b (word w l) r) hn
    rw [pre_repeat_succ_right] at h
    exact h

theorem beginB (l r : Tape) : run 10 (d (pre B l) r) =
    some (d (pre A l) (pre Y r)) := rfl
theorem extraC (l r : Tape) : run 8 (d (pre A (pre C l)) r) =
    some (d (cons true l) (pre Y r)) := rfl

theorem markedU (l r : Tape) : run 8 (d (cons true (pre U l)) r) =
    some (d (cons true l) (pre X r)) := rfl

theorem markedV_begin (l r : Tape) : run 14 (d (cons true (pre V l)) r) =
    some (a (pre U (cons true l)) (cons true r)) := rfl

theorem AX (l r : Tape) : run 6 (a l (cons true (pre X r))) =
    some (a (pre Z l) (cons true r)) := rfl

theorem AX_scan (k : Nat) (l r : Tape) :
    run (6*k) (a l (cons true (pre (repeats X k) r))) =
      some (a (pre (repeats Z k) l) (cons true r)) := by
  induction k generalizing l r with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm (6*k) 6,pre_repeat_succ]
    have h := run_comp (AX l (pre (repeats X k) r)) (ih (pre Z l) r)
    rw [pre_repeat_succ_right] at h
    exact h

theorem AY (l r : Tape) : run 2 (a l (cons true (pre Y r))) =
    some (d l (pre Y r)) := rfl

theorem DZ (l r : Tape) : run 10 (d (pre Z l) r) =
    some (d l (pre Y r)) := rfl

theorem DU (l r : Tape) : run 8 (d (pre U l) r) =
    some (d l (pre Y r)) := rfl

theorem DZ_scan (k : Nat) (l r : Tape) :
    run (10*k) (d (pre (repeats Z k) l) r) =
      some (d l (pre (repeats Y k) r)) := by
  induction k generalizing l r with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm (10*k) 10,pre_repeat_succ]
    have h := run_comp (DZ (pre (repeats Z k) l) r) (ih l (pre Y r))
    rw [pre_repeat_succ_right] at h
    exact h

theorem markedV_flush (k : Nat) (l r : Tape) :
    run (14+6*k+2+10*k+8)
      (d (cons true (pre V l)) (pre (repeats X k) (pre Y r))) =
    some (d (cons true l) (pre Y (pre (repeats Y k) (pre Y r)))) := by
  exact run_comp (run_comp (run_comp (run_comp
    (markedV_begin l (pre (repeats X k) (pre Y r)))
    (AX_scan k (pre U (cons true l)) (pre Y r)))
    (AY (pre (repeats Z k) (pre U (cons true l))) r))
    (DZ_scan k (pre U (cons true l)) (pre Y r)))
    (DU (cons true l) (pre (repeats Y k) (pre Y r)))

/-- The single physical marker survives an arbitrary word of U/V blocks.
    The right buffer may contain raw X blocks, but always has a Y sentinel.
    All tails are arbitrary, so this is an exact source transition. -/
theorem markedScan (w : List Bool) (k : Nat) (l r : Tape) :
    ∃ n j r', run n (d (cons true (word w l)) (pre (repeats X k) (pre Y r))) =
      some (d (cons true l) (pre (repeats X j) (pre Y r'))) := by
  induction w generalizing k l r with
  | nil => exact ⟨0,k,r,rfl⟩
  | cons b w ih =>
    rw [word_cons]
    cases b with
    | false =>
      obtain ⟨n,j,r',h⟩ := ih (k+1) l r
      refine ⟨8+n,j,r',?_⟩
      rw [pre_repeat_succ] at h
      exact run_comp (markedU (word w l) (pre (repeats X k) (pre Y r))) h
    | true =>
      obtain ⟨n,j,r',h⟩ := ih 0 l (pre (repeats Y k) (pre Y r))
      exact ⟨(14+6*k+2+10*k+8)+n,j,r',run_comp (markedV_flush k (word w l) r) h⟩

theorem markedC_fatal (l r : Tape) : run 9 (d (cons true (pre C l)) r) = none := rfl

/-- A B-separated prefix with two consecutive C separators below it is
    genuinely fatal in clean phase, for all intervening block words. -/
theorem BCC_fatal (w v : List Bool) (l r : Tape) :
    ∃ n, run n (d (pre B (word w (pre C (word v (pre C l))))) r) = none := by
  obtain ⟨t,ht⟩ := extraScan w (pre C (word v (pre C l))) (pre Y r)
  have h := run_comp (run_comp (beginB (word w (pre C (word v (pre C l)))) r) ht)
    (extraC (word v (pre C l)) (pre (repeats Y w.length) (pre Y r)))
  obtain ⟨n,j,r',hn⟩ := markedScan v 0 (pre C l) (pre (repeats Y w.length) (pre Y r))
  have h' := run_comp h hn
  refine ⟨10+t+8+n+9,?_⟩
  rw [run_add,h']
  exact markedC_fatal l (pre (repeats X j) (pre Y r'))

/-- Pending V followed by B embeds a complete D-to-A return of the
    arbitrary inner tape. The emitted prefix is U followed by B. -/
theorem pendingB_embed (l l' : Tape) (n : Nat)
    (h : ∀ r, run n (d l r) = some (a l' r)) (r : Tape) :
    run (56+n+14) (d (pre V (pre B l)) r) = some (a (pre U (pre B l')) r) := by
  have h0 := Dcarry 3 l r
  change run 56 (d (pre V (pre B l)) r) = some (d l (emit [true,true,true,true,true,false,true] r)) at h0
  exact run_comp (run_comp h0 (h (emit [true,true,true,true,true,false,true] r)))
    (Aemit [true,true,true,true,true,false,true] l' r)

#print axioms markedScan
#print axioms BCC_fatal
#print axioms pendingB_embed
end NestedFatal
end F368
