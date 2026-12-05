import H013Ripple

namespace H013Separator
open Mode

private theorem good_zero_delim {L : List Nat} (hi : GoodWord L) :
    GoodWord (0::L) := good_append (L := [0]) (by simp [GoodWord,allowed]) hi

private theorem zero_pairs_succ_tail (n : Nat) (L : List Nat) :
    pairs 0 0 n++0::0::L=0::0::(pairs 0 0 n++L) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pairs,ih]

/-- At the maximum, all but the final three zeros are an inert width
parameter: a C normalization of those three zeros lifts to F. -/
theorem counterBlock_max_C (n : Nat) {k L M}
    (h : OpenRun k ⟨D,0::0::0::L,[]⟩ ⟨C,M,[]⟩) (hi : GoodWord L) :
    OpenRun (18+10*n+k) ⟨D,counterBlock (List.replicate n true) L,[]⟩
      ⟨F,1::(List.replicate n 4++M),[]⟩ := by
  have hg := good_pairs_zero n _ (good_zero_delim hi)
  have h1 := binary_carry 0 (pairs 0 0 n++0::L) hg
  have h2 := D_zero_power_C n k h (good_zero_delim (good_zero_delim (good_zero_delim hi)))
  rw [zero_pairs_succ_tail] at h2
  have H := one_two_carries h1 h2
    (good_append (L := [4]) (by simp [GoodWord,allowed]) hg)
    (good_zero_delim (good_zero_delim hg))
  rw [show 18+10*n+k=13+(5+10*0)+(10*n+k) by omega]
  simpa [counterBlock,bits_ones,pairs] using H

/-- An E normalization of the final three zeros lifts to a pending C0.
All large width-dependent work is accounted for by exactly 10*n. -/
theorem counterBlock_max_E (n : Nat) {k L M}
    (h : OpenRun k ⟨D,0::0::0::L,[]⟩ ⟨E,M,[]⟩) (hi : GoodWord L) :
    OpenRun (15+10*n+k) ⟨D,counterBlock (List.replicate n true) L,[]⟩
      ⟨C,4::(List.replicate n 4++M),[0]⟩ := by
  have hg := good_pairs_zero n _ (good_zero_delim hi)
  have h1 := binary_carry 0 (pairs 0 0 n++0::L) hg
  have h2 := D_zero_power_E n k h (good_zero_delim (good_zero_delim (good_zero_delim hi)))
  rw [zero_pairs_succ_tail] at h2
  have H := one_second_overflow h1 h2
    (good_append (L := [4]) (by simp [GoodWord,allowed]) hg)
    (good_zero_delim (good_zero_delim hg))
  rw [show 15+10*n+k=10+(5+10*0)+(10*n+k) by omega]
  simpa [counterBlock,bits_ones,pairs] using H

/-- Valid for any mixed oracle trace for the three zeros, not just
the listed useful branches. -/
theorem counterBlock_max_ctx_C (n : Nat) {h k rs P L M}
    (hc : CtxRun h ⟨D,[0,0,0],[]⟩ rs ⟨C,P,[]⟩)
    (ht : TailRun rs k L M) (hi : GoodWord L) :
    OpenRun (18+10*n+h+k) ⟨D,counterBlock (List.replicate n true) L,[]⟩
      ⟨F,1::(List.replicate n 4++P++M),[]⟩ := by
  have H := hc.sound (inv_D _ (by simp [GoodWord,allowed])) ht hi
  have H' := counterBlock_max_C n (by simpa [frame] using H :
    OpenRun (h+k) ⟨D,0::0::0::L,[]⟩ ⟨C,P++M,[]⟩) hi
  rw [show 18+10*n+h+k=18+10*n+(h+k) by omega]
  simpa [List.append_assoc] using H'

theorem counterBlock_max_ctx_E (n : Nat) {h k rs P L M}
    (hc : CtxRun h ⟨D,[0,0,0],[]⟩ rs ⟨E,P,[]⟩)
    (ht : TailRun rs k L M) (hi : GoodWord L) :
    OpenRun (15+10*n+h+k) ⟨D,counterBlock (List.replicate n true) L,[]⟩
      ⟨C,4::(List.replicate n 4++P++M),[0]⟩ := by
  have H := hc.sound (inv_D _ (by simp [GoodWord,allowed])) ht hi
  have H' := counterBlock_max_E n (by simpa [frame] using H :
    OpenRun (h+k) ⟨D,0::0::0::L,[]⟩ ⟨E,P++M,[]⟩) hi
  rw [show 15+10*n+h+k=15+10*n+(h+k) by omega]
  simpa [List.append_assoc] using H'

structure TriCarry where
  replies : List Reply
  overhead : Nat
  returnsC : Bool
  outWord : List Nat

def TriCarry.out (c : TriCarry) : State :=
  if c.returnsC then ⟨C,c.outWord,[]⟩ else ⟨E,c.outWord,[]⟩

def triCarryTable : List TriCarry :=
  [⟨[Reply.c],16,false,[4]⟩,
   ⟨[Reply.e],14,true,[4,4]⟩,
   ⟨[Reply.f],14,true,[4,0]⟩,
   ⟨[Reply.f2],17,true,[4,5]⟩,
   ⟨[Reply.c0,Reply.f],16,false,[5]⟩,
   ⟨[Reply.c0,Reply.e],16,false,[4,1]⟩,
   ⟨[Reply.c0,Reply.f2],19,false,[4,2]⟩,
   ⟨[Reply.c0,Reply.c0,Reply.f,Reply.f],23,false,[0,2]⟩,
   ⟨[Reply.c0,Reply.c,Reply.f,Reply.f,Reply.f],35,true,[0,1,0]⟩]

theorem triCarryTable_checked :
    triCarryTable.all (fun c =>
      decide (ctxEval 100 ⟨D,[0,0,0],[]⟩ c.replies = some (c.overhead,c.out))) = true := by
  decide +kernel

/-- Each row gives the entire exact wrap at every local counter width.
The tail computations remain explicit hypotheses, with their own clock. -/
theorem TriCarry.sound {c : TriCarry} (hc : c ∈ triCarryTable)
    (n : Nat) {k L M} (ht : TailRun c.replies k L M) (hi : GoodWord L) :
    OpenRun ((if c.returnsC then 18 else 15)+10*n+c.overhead+k)
      ⟨D,counterBlock (List.replicate n true) L,[]⟩
      (if c.returnsC then ⟨F,1::(List.replicate n 4++c.outWord++M),[]⟩
        else ⟨C,4::(List.replicate n 4++c.outWord++M),[0]⟩) := by
  have H := (List.all_eq_true.mp triCarryTable_checked) c hc
  have hh : ctxEval 100 ⟨D,[0,0,0],[]⟩ c.replies = some (c.overhead,c.out) :=
    of_decide_eq_true H
  have hctx := ctxEval_sound hh
  cases h : c.returnsC with
  | false =>
    simp [TriCarry.out,h] at hctx
    simpa [h] using counterBlock_max_ctx_E n hctx ht hi
  | true =>
    simp [TriCarry.out,h] at hctx
    simpa [h] using counterBlock_max_ctx_C n hctx ht hi

#print axioms counterBlock_max_ctx_C
#print axioms counterBlock_max_ctx_E
#print axioms TriCarry.sound
end H013Separator
