import H013RecoveryMixed
import H013TransientDescent

namespace H013Separator
open Mode

private theorem ones_rotate (n : Nat) :
    pairs 1 1 n++[1,0]=1::(pairs 1 1 n++[0]) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pairs,List.cons_append]; rw [ih]

/-- At E an even run of ones installs a binary block, not a radix
delimiter. This is the source of the transient 1-separated marker. -/
theorem E_recover_ones (n : Nat) (L : List Nat) (hi : GoodWord L) :
    Feed (7+6*n) ⟨E,L,[]⟩ (pairs 1 1 (n+1)++[0])
      ⟨F,1::(List.replicate (n+1) 4++L),[]⟩ := by
  have H := C_odd_ones_F n (4::L)
  rw [ones_rotate] at H
  have hl : List.replicate n 4++4::L=List.replicate (n+1) 4++L := by
    rw [List.replicate_succ',List.append_assoc]; rfl
  rw [hl] at H
  have h : OpenRun (2+(5+6*n)) ⟨E,L,pairs 1 1 (n+1)++[0]⟩
      ⟨F,1::(List.replicate (n+1) 4++L),[]⟩ :=
    .step (k := 2) (by simp [Frontier,pairs]) rfl H
  rw [show 2+(5+6*n)=7+6*n by omega] at h
  exact Feed.complete (by simpa [offer] using h) ⟨by simp,hi⟩ (by simp) (Or.inl (by simp [Frontier]))

theorem E_recover_first (L : List Nat) (hi : GoodWord L) :
    Feed 17 ⟨E,L,[]⟩ [1,2] ⟨F,1::0::0::L,[]⟩ := by
  have hc : CtxRun 17 ⟨E,[],[1,2]⟩ [] ⟨F,[1,0,0],[]⟩ :=
    ctxEval_sound (fuel := 50) (by decide +kernel)
  have H : OpenRun 17 (offer ⟨E,L,[]⟩ [1,2]) ⟨F,1::0::0::L,[]⟩ := by
    simpa [frame,offer] using hc.sound (by simp [Inv,GoodWord]) (TailRun.nil L) hi
  exact Feed.complete H ⟨by simp,hi⟩ (by simp) (Or.inl (by simp [Frontier]))

theorem E_recover_pass (L : List Nat) (hi : GoodWord L) :
    Feed 20 ⟨E,L,[]⟩ ExtendedToken.pass.word ⟨F,1::0::0::1::L,[]⟩ := by
  have hc : CtxRun 20 ⟨E,[],[2,1,2]⟩ [] ⟨F,[1,0,0,1],[]⟩ :=
    ctxEval_sound (fuel := 50) (by decide +kernel)
  have H : OpenRun 20 (offer ⟨E,L,[]⟩ ExtendedToken.pass.word) ⟨F,1::0::0::1::L,[]⟩ := by
    simpa [frame,offer,ExtendedToken.word] using hc.sound (by simp [Inv,GoodWord]) (TailRun.nil L) hi
  exact Feed.complete H ⟨by simp,hi⟩ (by simp) (Or.inl (by simp [Frontier]))

private theorem pairs_ones_count' (n : Nat) : pairs 1 1 n=List.replicate (2*n) 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pairs,ih,Nat.mul_succ,List.replicate_succ]

theorem E_recover_sealed (n : Nat) (L : List Nat) (hi : GoodWord L) :
    Feed (10+6*n) ⟨E,L,[]⟩ (ExtendedToken.sealed n).word
      ⟨F,1::(List.replicate (n+1) 4++1::L),[]⟩ := by
  have he : OpenRun 3 ⟨E,L,[2]⟩ ⟨E,1::L,[]⟩ :=
    .step (by simp [Frontier]) rfl (.stop (Or.inl (by simp [Frontier])))
  have h : Feed 3 ⟨E,L,[]⟩ [2] ⟨E,1::L,[]⟩ :=
    .cons he (.nil _)
  have h' := E_recover_ones n (1::L) (good_append (L := [1]) (by simp [GoodWord,allowed]) hi)
  rw [show 10+6*n=3+(7+6*n) by omega]
  simpa [ExtendedToken.word,pairs_ones_count',Nat.mul_add] using h.append h'

/-- The scan of a 2 delimiter is E with a new zero separator. -/
theorem D_two_E (L : List Nat) :
    OpenRun 7 ⟨D,2::L,[]⟩ ⟨E,0::L,[]⟩ :=
  .step (by simp [Frontier]) rfl (.stop (Or.inl (by simp [Frontier])))

/-- A leading 1 over an E-returning normalization preserves that reply. -/
theorem D_one_E {k L M} (h : OpenRun k ⟨D,L,[]⟩ ⟨E,M,[]⟩)
    (hi : GoodWord L) : OpenRun (6+k) ⟨D,1::L,[]⟩ ⟨E,1::M,[]⟩ := by
  have hc : CtxRun 6 ⟨D,[1],[]⟩ [Reply.e] ⟨E,[1],[]⟩ :=
    ctxEval_sound (fuel := 20) (by decide +kernel)
  simpa [frame] using hc.sound (by simp [Inv,GoodWord,allowed]) (one_tail (r := .e) h) hi

/-- Two zeros over an F reply produce E and a single zero separator.
This changes mode, unlike the usual C/E lifts. -/
theorem D00_lift_F {k L M} (h : OpenRun k ⟨D,L,[]⟩ ⟨F,M,[]⟩)
    (hi : GoodWord L) : OpenRun (10+k) ⟨D,0::0::L,[]⟩ ⟨E,0::M,[]⟩ := by
  have hc : CtxRun 10 ⟨D,[0,0],[]⟩ [Reply.f] ⟨E,[0],[]⟩ :=
    ctxEval_sound (fuel := 20) (by decide +kernel)
  simpa [frame] using hc.sound (by simp [Inv,GoodWord,allowed]) (one_tail (r := .f) h) hi

theorem D_zero_power_F (n : Nat) {k L M} (h : OpenRun k ⟨D,L,[]⟩ ⟨F,M,[]⟩)
    (hi : GoodWord L) :
    OpenRun (10*(n+1)+k) ⟨D,pairs 0 0 (n+1)++L,[]⟩
      ⟨E,List.replicate n 4++0::M,[]⟩ := by
  have H := D_zero_power_E n (10+k) (D00_lift_F h hi)
    (good_append (L := [0,0]) (by simp [GoodWord,allowed]) hi)
  have he : pairs 0 0 n++0::0::L=pairs 0 0 (n+1)++L := by
    clear H
    induction n with
    | zero => rfl
    | succ n ih =>
      change 0::0::(pairs 0 0 n++0::0::L)=0::0::(pairs 0 0 (n+1)++L)
      rw [ih]
  rw [he,show 10*n+(10+k)=10*(n+1)+k by omega] at H
  exact H

/-- Full even wrap at delimiter 2. A new C layer is installed when
the suffix is 1 followed by an existing C-chain. -/
theorem even_wrap_two (n : Nat) (L : List Nat) (hi : GoodWord L) :
    OpenRun (32+10*n) ⟨D,1::4::(pairs 0 0 n++2::L),[]⟩
      ⟨C,List.replicate (n+2) 4++0::L,[0]⟩ := by
  have H := even_carry_across_E n 7 (D_two_E L)
    (good_append (L := [2]) (by simp [GoodWord,allowed]) hi)
  rw [show 32+10*n=25+10*n+7 by omega]
  exact H

theorem odd_wrap_two (n : Nat) (L : List Nat) (hi : GoodWord L) :
    OpenRun (13+10*n) ⟨D,1::(pairs 0 0 n++2::L),[]⟩
      ⟨E,1::(List.replicate n 4++0::L),[]⟩ := by
  have hg : GoodWord (2::L) := good_append (L := [2]) (by simp [GoodWord,allowed]) hi
  have H := D_one_E (D_zero_power_E n 7 (D_two_E L) hg) (good_pairs_zero n _ hg)
  simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using H

/-- A delimiter 1 over a C-chain is serviced by two C calls.
The maximal even block then becomes a new C layer of the same width. -/
theorem even_wrap_one (n : Nat) {k L M} (ht : TailRun [Reply.c,Reply.c] k L M)
    (hi : GoodWord L) :
    OpenRun (38+10*n+k) ⟨D,1::4::(pairs 0 0 n++1::L),[]⟩
      ⟨C,List.replicate (n+1) 4++0::1::M,[0]⟩ := by
  have hc : CtxRun 13 ⟨D,[1],[]⟩ [Reply.c,Reply.c] ⟨F,[1],[]⟩ :=
    ctxEval_sound (fuel := 40) (by decide +kernel)
  have h : OpenRun (13+k) ⟨D,1::L,[]⟩ ⟨F,1::M,[]⟩ := by
    simpa [frame] using hc.sound (by simp [Inv,GoodWord,allowed]) ht hi
  have hg : GoodWord (1::L) := good_append (L := [1]) (by simp [GoodWord,allowed]) hi
  have h1 := binary_carry 0 (pairs 0 0 n++1::L) (good_pairs_zero n _ hg)
  have h2 := D_zero_power_F n h hg
  have h3 : GoodWord (4::(pairs 0 0 n++1::L)) :=
    good_append (L := [4]) (by simp [GoodWord,allowed]) (good_pairs_zero n _ hg)
  have H := one_second_overflow h1 h2 h3 (good_pairs_zero (n+1) _ hg)
  rw [show 38+10*n+k=10+(5+10*0)+(10*(n+1)+(13+k)) by omega]
  simpa [pairs,List.replicate_succ] using H

theorem odd_wrap_one (n : Nat) {k L M} (ht : TailRun [Reply.c,Reply.c] k L M)
    (hi : GoodWord L) :
    OpenRun (29+10*n+k) ⟨D,1::(pairs 0 0 (n+1)++1::L),[]⟩
      ⟨E,1::(List.replicate n 4++0::1::M),[]⟩ := by
  have hc : CtxRun 13 ⟨D,[1],[]⟩ [Reply.c,Reply.c] ⟨F,[1],[]⟩ :=
    ctxEval_sound (fuel := 40) (by decide +kernel)
  have h : OpenRun (13+k) ⟨D,1::L,[]⟩ ⟨F,1::M,[]⟩ := by
    simpa [frame] using hc.sound (by simp [Inv,GoodWord,allowed]) ht hi
  have hg : GoodWord (1::L) := good_append (L := [1]) (by simp [GoodWord,allowed]) hi
  have H := D_one_E (D_zero_power_F n h hg) (good_pairs_zero (n+1) _ hg)
  rw [show 29+10*n+k=6+(10*(n+1)+(13+k)) by omega]
  exact H

#print axioms E_recover_ones
#print axioms E_recover_first
#print axioms E_recover_pass
#print axioms E_recover_sealed
#print axioms even_wrap_two
#print axioms odd_wrap_two
#print axioms even_wrap_one
#print axioms odd_wrap_one

end H013Separator
