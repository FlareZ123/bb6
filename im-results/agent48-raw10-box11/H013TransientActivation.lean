import H013HalfService

namespace H013Separator
open Mode

/-- The extra 1 delimiter consumes one F call and returns F2, rather
than the two-C stable branch used by even_wrap_one. -/
theorem D1_lift_F2 {k L M} (h : OpenRun k ⟨D,L,[]⟩ ⟨F,M,[]⟩)
    (hi : GoodWord L) :
    OpenRun (3+k) ⟨D,1::L,[]⟩ ⟨F,M,[2]⟩ := by
  have hc : CtxRun 3 ⟨D,[1],[]⟩ [Reply.f] ⟨F,[],[2]⟩ :=
    ctxEval_sound (fuel := 20) (by decide +kernel)
  simpa [frame] using hc.sound (inv_D _ (by simp [GoodWord,allowed])) (one_tail (r := .f) h) hi

theorem D00_lift_F2 {k L M} (h : OpenRun k ⟨D,L,[]⟩ ⟨F,M,[2]⟩)
    (hi : GoodWord L) :
    OpenRun (13+k) ⟨D,0::0::L,[]⟩ ⟨E,5::M,[]⟩ := by
  have hc : CtxRun 13 ⟨D,[0,0],[]⟩ [Reply.f2] ⟨E,[5],[]⟩ :=
    ctxEval_sound (fuel := 40) (by decide +kernel)
  simpa [frame] using hc.sound (inv_D _ (by simp [GoodWord,allowed])) (one_tail (r := .f2) h) hi

theorem D_zero_power_F2 (n : Nat) {k L M}
    (h : OpenRun k ⟨D,L,[]⟩ ⟨F,M,[2]⟩) (hi : GoodWord L) :
    OpenRun (13+10*n+k) ⟨D,pairs 0 0 (n+1)++L,[]⟩
      ⟨E,List.replicate n 4++5::M,[]⟩ := by
  have H := D_zero_power_E n (13+k) (D00_lift_F2 h hi)
    (good_append (L := [0,0]) (by simp [GoodWord,allowed]) hi)
  have he : pairs 0 0 n++0::0::L=pairs 0 0 (n+1)++L := by
    clear H
    induction n with
    | zero => rfl
    | succ n ih =>
      change 0::0::(pairs 0 0 n++0::0::L)=0::0::(pairs 0 0 (n+1)++L)
      rw [ih]
  rw [he,show 10*n+(13+k)=13+10*n+k by omega] at H
  exact H

theorem even_wrap_bare_F (n : Nat) {k L M}
    (h : OpenRun k ⟨D,L,[]⟩ ⟨F,M,[]⟩) (hi : GoodWord L) :
    OpenRun (25+10*n+k) ⟨D,1::4::(pairs 0 0 n++L),[]⟩
      ⟨C,List.replicate (n+1) 4++0::M,[0]⟩ := by
  have hg := good_pairs_zero n _ hi
  have h1 := binary_carry 0 (pairs 0 0 n++L) hg
  have h2 := D_zero_power_F n h hi
  have H := one_second_overflow h1 h2
    (good_append (L := [4]) (by simp [GoodWord,allowed]) hg)
    (good_pairs_zero (n+1) _ hi)
  rw [show 25+10*n+k=10+(5+10*0)+(10*(n+1)+k) by omega]
  simpa [pairs,List.replicate_succ] using H

theorem odd_wrap_bare_F (n : Nat) {k L M}
    (h : OpenRun k ⟨D,L,[]⟩ ⟨F,M,[]⟩) (hi : GoodWord L) :
    OpenRun (16+10*n+k) ⟨D,1::(pairs 0 0 (n+1)++L),[]⟩
      ⟨E,1::(List.replicate n 4++0::M),[]⟩ := by
  have H := D_one_E (D_zero_power_F n h hi) (good_pairs_zero (n+1) _ hi)
  rw [show 16+10*n+k=6+(10*(n+1)+k) by omega]
  exact H

theorem even_wrap_one_F (n : Nat) {k L M}
    (h : OpenRun k ⟨D,L,[]⟩ ⟨F,M,[]⟩) (hi : GoodWord L) :
    OpenRun (31+10*n+k) ⟨D,1::4::(pairs 0 0 n++1::L),[]⟩
      ⟨C,List.replicate (n+1) 4++5::M,[0]⟩ := by
  have hg := good_one hi
  have h1 := binary_carry 0 (pairs 0 0 n++1::L) (good_pairs_zero n _ hg)
  have h2 := D_zero_power_F2 n (D1_lift_F2 h hi) hg
  have H := one_second_overflow h1 h2
    (good_append (L := [4]) (by simp [GoodWord,allowed]) (good_pairs_zero n _ hg))
    (good_pairs_zero (n+1) _ hg)
  rw [show 31+10*n+k=10+(5+10*0)+(13+10*n+(3+k)) by omega]
  simpa [pairs,List.replicate_succ] using H

theorem odd_wrap_one_F (n : Nat) {k L M}
    (h : OpenRun k ⟨D,L,[]⟩ ⟨F,M,[]⟩) (hi : GoodWord L) :
    OpenRun (22+10*n+k) ⟨D,1::(pairs 0 0 (n+1)++1::L),[]⟩
      ⟨E,1::(List.replicate n 4++5::M),[]⟩ := by
  have hg := good_one hi
  have H := D_one_E (D_zero_power_F2 n (D1_lift_F2 h hi) hg)
    (good_pairs_zero (n+1) _ hg)
  rw [show 22+10*n+k=6+(13+10*n+(3+k)) by omega]
  exact H

/-- Exactly the three delimiter forms of the transient counters created
by E and F2 recovery, with the low bit included in the transient width. -/
inductive ActivationKind where
  | bare
  | one
  | two
  deriving DecidableEq, Repr

def ActivationKind.delimiter : ActivationKind → List Nat
  | .bare => []
  | .one => [1]
  | .two => [2]

def ActivationKind.demand : ActivationKind → Nat
  | .bare | .one => 1
  | .two => 0

def ActivationKind.evenFrame (d : ActivationKind) (n : Nat) : ExtendedFrame :=
  match d with
  | .bare => .counter (List.replicate n false)
  | .one => .sealed (List.replicate (n+1) false)
  | .two => .counter (List.replicate (n+1) false)

def ActivationKind.oddFrame (d : ActivationKind) (n : Nat) : ExtendedFrame :=
  match d with
  | .bare => match n with
    | 0 => .double
    | n+1 => .counter (List.replicate n false)
  | .one => .sealed (List.replicate n false)
  | .two => .counter (List.replicate n false)

theorem ActivationKind.good (d : ActivationKind) {L : List Nat} (hi : GoodWord L) :
    GoodWord (d.delimiter++L) := by
  cases d
  · exact hi
  · exact good_one hi
  · exact good_append (L := [2]) (by simp [GoodWord,allowed]) hi

/-- Complete local activation table for even phase, with the actual
post-activation ordinary frame expressed in the stable grammar. -/
theorem activation_even (d : ActivationKind) (n : Nat) {k L M}
    (ht : FIter d.demand k L M) (hi : GoodWord L) :
    ∃ K, 0<K ∧
      OpenRun K ⟨D,1::4::(pairs 0 0 n++d.delimiter++L),[]⟩
        ⟨C,(extendedWord [d.evenFrame n] M).tail,[0]⟩ := by
  cases d with
  | bare =>
    exact ⟨25+10*n+k,by omega,by simpa [ActivationKind.delimiter,ActivationKind.evenFrame,
      extendedWord,counterBlock_zero_word] using even_wrap_bare_F n ht.one hi⟩
  | one =>
    exact ⟨31+10*n+k,by omega,by simpa [ActivationKind.delimiter,ActivationKind.evenFrame,
      extendedWord,sealBlock_zero_word] using even_wrap_one_F n ht.one hi⟩
  | two =>
    change FIter 0 k L M at ht
    cases ht
    exact ⟨32+10*n,by omega,by simpa [ActivationKind.delimiter,ActivationKind.evenFrame,
      extendedWord,counterBlock_zero_word] using even_wrap_two n L hi⟩

/-- Complete local activation table for odd phase. A width-one bare
register really becomes a doubler, not a zero-width counter. -/
theorem activation_odd (d : ActivationKind) (n : Nat) {k L M}
    (ht : FIter d.demand k L M) (hi : GoodWord L) :
    ∃ K, 0<K ∧
      OpenRun K ⟨D,1::(pairs 0 0 (n+1)++d.delimiter++L),[]⟩
        ⟨E,extendedWord [d.oddFrame n] M,[]⟩ := by
  cases d with
  | bare =>
    have H := odd_wrap_bare_F n ht.one hi
    cases n with
    | zero =>
      exact ⟨16+k,by omega,by simpa [ActivationKind.delimiter,ActivationKind.oddFrame,
        extendedWord] using H⟩
    | succ n =>
      exact ⟨16+10*(n+1)+k,by omega,by simpa [ActivationKind.delimiter,ActivationKind.oddFrame,
        extendedWord,counterBlock_zero_word] using H⟩
  | one =>
    exact ⟨22+10*n+k,by omega,by simpa [ActivationKind.delimiter,ActivationKind.oddFrame,
      extendedWord,sealBlock_zero_word] using odd_wrap_one_F n ht.one hi⟩
  | two =>
    change FIter 0 k L M at ht
    cases ht
    exact ⟨13+10*(n+1),by omega,by simpa [ActivationKind.delimiter,ActivationKind.oddFrame,
      extendedWord,counterBlock_zero_word] using odd_wrap_two (n+1) L hi⟩

def ActivationKind.frame (d : ActivationKind) (bs : List Bool) : ExtendedFrame :=
  if bval bs%2=0 then d.evenFrame (bs.length-1) else d.oddFrame (bs.length-1)

def activationState (d : ActivationKind) (bs : List Bool) (M U : List Nat) : State :=
  if bval bs%2=0 then ⟨C,(extendedWord [d.frame bs] M).tail,0::U⟩
  else ⟨E,extendedWord [d.frame bs] M,U⟩

/-- This covers every saturated positive-width binary phase, not just
a collection of concrete register words. -/
theorem activation_saturated (d : ActivationKind) (bs : List Bool) {k L M}
    (hp : 0<bs.length) (hmax : 2^bs.length≤bval bs+2)
    (ht : FIter d.demand k L M) (hi : GoodWord L) :
    ∃ K, 0<K ∧ OpenRun K ⟨D,1::bitsL bs++d.delimiter++L,[]⟩
      (activationState d bs M []) := by
  cases bs with
  | nil => simp at hp
  | cons b xs =>
    have hbound := bval_bound xs
    have hm : bval xs+1=2^xs.length := by
      cases b <;> simp [bval,Nat.pow_succ] at hmax <;> omega
    have hx : xs=List.replicate xs.length true := bval_injective_length
      (by simp) (by have H := bval_ones xs.length; omega)
    have hbits : bitsL xs=pairs 0 0 xs.length := by
      calc
        bitsL xs = bitsL (List.replicate xs.length true) := congrArg bitsL hx
        _ = _ := bits_ones _
    cases b
    · obtain ⟨K,hK,H⟩ := activation_even d xs.length ht hi
      refine ⟨K,hK,?_⟩
      have he : bval (false::xs)%2=0 := by simp [bval]
      simpa [activationState,ActivationKind.frame,he,bitsL,hbits,List.append_assoc] using H
    · obtain ⟨K,hK,H⟩ := activation_odd d xs.length ht hi
      refine ⟨K,hK,?_⟩
      have he : bval (true::xs)%2≠0 := by simp [bval]
      simpa [activationState,ActivationKind.frame,he,bitsL,hbits,pairs,List.append_assoc] using H

private theorem startB_pos {k L U t} (h : Path k ⟨D,L,U⟩ t)
    (hk : 0<k) : Path k ⟨B,L,U⟩ t := by
  cases h with
  | nil => omega
  | cons hs hr => exact .cons hs hr

/-- Follow the exact failed F request through any outer extended
network. At its local transient (not the far bottom), activation takes
place and the output is a stable extended frame over the updated tail.
All pending continuation tokens retain their original frame kinds. -/
theorem extended_activation (frames : List ExtendedFrame) (bs : List Bool)
    (d : ActivationKind) (U : List Nat) {k L M}
    (hp : 0<bs.length) (hbad : 2^bs.length≤bval bs+2*extendedDemand frames 1)
    (ht : FIter d.demand k L M) (hi : GoodWord L) :
    ∃ (ts : List ExtendedToken) (K : Nat), (ts.map ExtendedToken.kind).reverse=frames.map ExtendedFrame.kind ∧
      0<K ∧ Path K ⟨D,extendedWord frames (1::bitsL bs++d.delimiter++L),U⟩
        (activationState d bs M ((ts.map ExtendedToken.word).flatten++U)) := by
  have hg := d.good hi
  obtain ⟨ts,ds,j,q,hkind,hl,hpar,hmax,hq,hdesc⟩ :=
    extended_descent frames bs (d.delimiter++L) U hg hbad
  obtain ⟨i,hip,hact⟩ := activation_saturated d ds (by omega) hmax ht hi
  have hgood : GoodWord (1::bitsL ds++d.delimiter++L) :=
    good_one (by simpa [List.append_assoc] using good_append (bits_good ds) hg)
  let V := (ts.map ExtendedToken.word).flatten++U
  have hp0 := (hact.sound (inv_D _ hgood) V).2
  have heq : activationState d ds M V=activationState d bs M V := by
    simp [activationState,ActivationKind.frame,hpar,hl]
  have hpath : Path i ⟨D,1::bitsL ds++d.delimiter++L,V⟩ (activationState d bs M V) := by
    by_cases h : bval ds%2=0
    · have h' : bval bs%2=0 := by omega
      simpa [offer,activationState,h,h',ActivationKind.frame,hl] using hp0
    · have h' : bval bs%2≠0 := by omega
      simpa [offer,activationState,h,h',ActivationKind.frame,hl] using hp0
  have hpath' : Path i ⟨q,1::bitsL ds++d.delimiter++L,V⟩ (activationState d bs M V) := by
    rcases hq with rfl|rfl
    · exact hpath
    · exact startB_pos hpath hip
  have hpath'' : Path i ⟨q,1::bitsL ds++(d.delimiter++L),V⟩ (activationState d bs M V) := by
    simpa [List.append_assoc] using hpath'
  exact ⟨ts,j+i,hkind,by omega,by simpa [V,List.append_assoc] using path_append hdesc hpath''⟩

#print axioms activation_even
#print axioms activation_odd
#print axioms activation_saturated
#print axioms extended_activation

end H013Separator
