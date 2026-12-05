import H013Descent

namespace H013Separator
open Mode

/-- A freshly overflowed bottom of width n+2 always supplies the two C
normalizations required by the first recovery token. -/
theorem fresh_two_C (n : Nat) :
    TailRun [Reply.c,Reply.c] 20 (List.replicate (n+2) 4)
      (4::0::0::List.replicate n 4) := by
  have hg : GoodWord (List.replicate n 4) := by
    intro d hd
    have H := List.eq_of_mem_replicate hd
    subst d
    simp [allowed]
  have h1 : OpenRun 5 ⟨D,List.replicate (n+2) 4,[]⟩
      ⟨C,0::0::4::List.replicate n 4,[]⟩ := by
    simpa [pairs,List.replicate_succ] using binary_carry 0 (4::List.replicate n 4)
      (good_append (L := [4]) (by simp [GoodWord,allowed]) hg)
  have h2 : OpenRun 15 ⟨D,0::0::4::List.replicate n 4,[]⟩
      ⟨C,4::0::0::List.replicate n 4,[]⟩ := by
    simpa [pairs] using binary_carry 1 (List.replicate n 4) hg
  exact .cons (r := Reply.c) h1 (.cons (r := Reply.c) h2 (.nil _))

private theorem fresh_good (n : Nat) : GoodWord (List.replicate n 4) := by
  intro d hd
  have H := List.eq_of_mem_replicate hd
  subst d
  simp [allowed]

theorem fresh_recover_ones (n j : Nat) :
    Feed (33+6*j) ⟨C,List.replicate (n+2) 4,[0]⟩
      (pairs 1 1 (j+1)++[0])
      ⟨C,List.replicate j 4++0::1::4::0::0::List.replicate n 4,[0]⟩ := by
  have H := C0_recover_ones j (fresh_two_C n) (fresh_good (n+2))
  rw [show 13+6*j+20=33+6*j by omega] at H
  exact H

theorem fresh_recover_first (n : Nat) :
    Feed 31 ⟨C,List.replicate (n+2) 4,[0]⟩ [1,2]
      ⟨F,1::4::0::0::List.replicate n 4,[2]⟩ :=
  C0_recover_first (fresh_two_C n) (fresh_good (n+2))

/-- The newly created 01 separator is a stable C->C two-call marker. -/
theorem C01_typed : TypedMarker [0,1] Reply.c Reply.c 2 17 := by
  apply TypedMarker.of_context (by simp [GoodWord,allowed])
  exact ctxEval_sound (fuel := 50) (by decide +kernel)

/-- A new recovery layer is a binary counter with a trailing 01 marker.
Every local wrap resets its bits and requests two farther C calls. -/
theorem C_layer_wrap (n : Nat) {k L M} (h : NormIter Reply.c 2 k L M)
    (hi : GoodWord L) :
    OpenRun (17+10*n+k) ⟨D,pairs 0 0 n++0::1::L,[]⟩
      ⟨C,List.replicate n 4++0::1::M,[]⟩ := by
  have H := C01_typed h hi
  have H' : OpenRun (17+k) ⟨D,0::1::L,[]⟩ ⟨C,0::1::M,[]⟩ := H
  have H'' := D_zero_power_C n (17+k) H'
    (good_append (L := [0,1]) (by simp [GoodWord,allowed]) hi)
  rw [show 17+10*n+k=10*n+(17+k) by omega]
  exact H''

#print axioms fresh_recover_ones
#print axioms fresh_recover_first
#print axioms C_layer_wrap
end H013Separator
