import H013Extended

namespace H013Separator
open Mode

/-- B and D have the same left-scan transition. A path reaching C from
D cannot be empty, so its first transition can instead start in B. -/
theorem Path.startB_of_C {k L U M V}
    (h : Path k ⟨D,L,U⟩ ⟨C,M,V⟩) :
    Path k ⟨B,L,U⟩ ⟨C,M,V⟩ := by
  cases h with
  | cons hs hr => exact .cons hs hr

private theorem seal_pairs_zeros (n : Nat) :
    pairs 0 0 n=List.replicate (2*n) 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pairs,ih,Nat.mul_succ,List.replicate_succ]

/-- At a sealed maximum the real scan exposes the suffix in B with
a leading 2 followed by an even run of ones and a zero. -/
theorem sealBlock_enter (n : Nat) (L U : List Nat) :
    Path (18+4*n) ⟨D,sealBlock (List.replicate n true) L,U⟩
      ⟨B,L,2::(List.replicate (2*n+2) 1++[0]++U)⟩ := by
  have hp : Path 13 ⟨D,sealBlock (List.replicate n true) L,U⟩
      ⟨D,List.replicate (2*n+1) 0++1::L,1::0::U⟩ := by
    cases n with
    | zero =>
      exact .cons (k := 3) (t := ⟨B,5::L,2::U⟩) rfl
        (.cons (k := 5) (t := ⟨C,0::1::L,2::U⟩) rfl
          (.cons (k := 5) rfl (.nil _)))
    | succ n =>
      have ho := sealBits_ones n
      simp only [List.replicate_succ,sealBlock] at ⊢
      rw [← List.replicate_succ] at ⊢
      rw [ho]
      let T := pairs 0 0 n++[0,1]++L
      have h : Path 13 ⟨D,1::4::T,U⟩ ⟨D,0::0::T,1::0::U⟩ :=
        .cons (k := 3) (t := ⟨B,4::T,2::U⟩) rfl
          (.cons (k := 5) (t := ⟨C,0::0::T,2::U⟩) rfl
            (.cons (k := 5) rfl (.nil _)))
      have e : 0::0::T=List.replicate (2*(n+1)+1) 0++1::L := by
        have hrep : List.replicate (2*n) 0++0::1::L=0::(List.replicate (2*n) 0++1::L) := by
          calc
            List.replicate (2*n) 0++0::1::L = (List.replicate (2*n) 0++[0])++1::L := by simp
            _ = List.replicate (2*n+1) 0++1::L := by rw [List.replicate_succ']
            _ = 0::(List.replicate (2*n) 0++1::L) := by simp [List.replicate_succ]
        rw [show 2*(n+1)+1=2*n+1+1+1 by omega]
        simp only [T,seal_pairs_zeros,List.append_assoc,List.cons_append,List.nil_append]
        rw [hrep]
        rfl
      rw [e] at h
      simpa only [T,List.append_assoc,List.cons_append,List.nil_append,List.replicate_succ] using h
  have hs := zero_scan_count (2*n+1) (1::L) (1::0::U)
  have he : List.replicate (2*n+1) 1++1::0::U =
      List.replicate (2*n+2) 1++[0]++U := by
    rw [show 2*n+2=(2*n+1)+1 by omega]
    rw [@List.replicate_succ' (2*n+1) Nat 1]
    simp
  rw [he] at hs
  have hb : Path 3 ⟨D,1::L,List.replicate (2*n+2) 1++[0]++U⟩
      ⟨B,L,2::(List.replicate (2*n+2) 1++[0]++U)⟩ :=
    .cons (k := 3) rfl (.nil _)
  have H := path_append (path_append hp hs) hb
  rw [show 13+2*(2*n+1)+3=18+4*n by omega] at H
  exact H

theorem pass_enter (L U : List Nat) :
    Path 8 ⟨D,1::0::1::L,U⟩ ⟨B,L,2::1::2::U⟩ := by
  exact .cons (k := 3) (t := ⟨B,0::1::L,2::U⟩) rfl
    (.cons (k := 2) (t := ⟨D,1::L,1::2::U⟩) rfl
      (.cons (k := 3) rfl (.nil _)))

inductive ExtendedToken where
  | counter (n : Nat)
  | sealed (n : Nat)
  | first
  | second
  | pass
  deriving DecidableEq, Repr

def ExtendedToken.word : ExtendedToken → List Nat
  | .counter n => List.replicate (2*n+3) 1++[1,0]
  | .sealed n => 2::(List.replicate (2*n+2) 1++[0])
  | .first => [1,2]
  | .second => [1,1,0]
  | .pass => [2,1,2]

/-- The arithmetic phase is deliberately forgotten here: a successful
first child of a doubler changes phases, but never changes frame kind or
width. This is the exact structural correspondence of pending tokens. -/
inductive FrameKind where
  | counter (n : Nat)
  | sealed (n : Nat)
  | double
  | pass
  deriving DecidableEq, Repr

def ExtendedFrame.kind : ExtendedFrame → FrameKind
  | .counter bs => .counter bs.length
  | .sealed bs => .sealed bs.length
  | .double => .double
  | .pass => .pass

def ExtendedToken.kind : ExtendedToken → FrameKind
  | .counter n => .counter n
  | .sealed n => .sealed n
  | .first => .double
  | .second => .double
  | .pass => .pass

theorem ExtendedUpdate.same_kind {frames frames' r} (h : ExtendedUpdate frames r frames') :
    frames'.map ExtendedFrame.kind=frames.map ExtendedFrame.kind := by
  induction h <;> simp_all [ExtendedFrame.kind]

/-- A positive-width even bottom at its last pair really grows by one
bit; the initial pending right word is untouched. -/
theorem even_bottom_exception (bs : List Bool) (U : List Nat)
    (hpos : 0<bs.length) (heven : bval bs%2=0)
    (hbad : 2^bs.length≤bval bs+2) :
    ∃ K, Path K ⟨D,1::bitsL bs,U⟩ ⟨C,List.replicate (bs.length+1) 4,0::U⟩ := by
  cases bs with
  | nil => simp at hpos
  | cons b tail =>
    cases b with
    | true => simp [bval] at heven
    | false =>
      have hlt := bval_bound tail
      have hmax : bval tail+1=2^tail.length := by
        simp [bval,Nat.pow_succ] at hbad
        omega
      have ht : tail=List.replicate tail.length true := bval_injective_length
        (by simp) (by have H := bval_ones tail.length; omega)
      have hg := good_append (L := [1]) (by simp [GoodWord,allowed]) (bits_good (false::tail))
      have H : OpenRun (30+10*tail.length) ⟨D,1::bitsL (false::tail),[]⟩
          ⟨C,List.replicate (tail.length+2) 4,[0]⟩ := by
        have H := even_overflow tail.length
        have he : bitsL (false::tail)=4::pairs 0 0 tail.length := by
          change 4::bitsL tail = _
          have hbits := congrArg bitsL ht
          rw [bits_ones] at hbits
          rw [hbits]
        simpa [he] using H
      exact ⟨_,by simpa [offer,List.length_cons,Nat.add_assoc] using (H.sound (inv_D _ hg) U).2⟩

/-- Exact descent of the first exceptional request through all four
types of frame. Normal children are skipped by the arithmetic range.
The resulting real continuation is a token for each frame in reverse
order, and the fresh even bottom is explicitly exhibited. -/
theorem extended_even_exception_aux (n : Nat) (frames : List ExtendedFrame)
    (bs : List Bool) (U : List Nat) (hn : frames.length≤n)
    (hpos : 0<bs.length) (heven : bval bs%2=0)
    (hbad : 2^bs.length≤bval bs+2*extendedDemand frames 1) :
    ∃ (ts : List ExtendedToken) (K : Nat), (ts.map ExtendedToken.kind).reverse=frames.map ExtendedFrame.kind ∧
      Path K ⟨D,extendedWord frames (1::bitsL bs),U⟩
        ⟨C,List.replicate (bs.length+1) 4,0::((ts.map ExtendedToken.word).flatten++U)⟩ := by
  induction n generalizing frames bs U with
  | zero =>
    have he : frames=[] := List.length_eq_zero_iff.mp (by omega)
    subst frames
    obtain ⟨K,hp⟩ := even_bottom_exception bs U hpos heven (by simpa [extendedDemand,extendedRadix,radixDemand] using hbad)
    exact ⟨[],K,rfl,hp⟩
  | succ n ih =>
    cases frames with
    | nil =>
      obtain ⟨K,hp⟩ := even_bottom_exception bs U hpos heven (by simpa [extendedDemand,extendedRadix,radixDemand] using hbad)
      exact ⟨[],K,rfl,hp⟩
    | cons f rest =>
      have hr : rest.length≤n := by simpa using hn
      cases f with
      | counter xs =>
        have hx := bval_bound xs
        have hp : 0<2^xs.length := Nat.pow_pos (by decide)
        by_cases hfit : bval xs+1<2^xs.length
        · change 2^bs.length≤bval bs+2*extendedDemand rest ((bval xs+1)/2^xs.length) at hbad
          rw [Nat.div_eq_of_lt hfit,extendedDemand_zero] at hbad
          have hb := bval_bound bs
          omega
        · have hm : bval xs+1=2^xs.length := by omega
          have he : xs=List.replicate xs.length true := bval_injective_length
            (by simp) (by have H := bval_ones xs.length; omega)
          have hbad' : 2^bs.length≤bval bs+2*extendedDemand rest 1 := by
            change 2^bs.length≤bval bs+2*extendedDemand rest ((bval xs+1)/2^xs.length) at hbad
            simpa [hm,Nat.div_self hp] using hbad
          let tok := ExtendedToken.counter xs.length
          obtain ⟨ts,K,hk,hpath⟩ := ih rest bs (tok.word++U) hr hpos heven hbad'
          have henter : Path (19+4*xs.length)
              ⟨D,counterBlock xs (extendedWord rest (1::bitsL bs)),U⟩
              ⟨D,extendedWord rest (1::bitsL bs),tok.word++U⟩ := by
            rw [he]
            simpa [tok,ExtendedToken.word,List.append_assoc] using counterBlock_enter xs.length (extendedWord rest (1::bitsL bs)) U
          refine ⟨ts++[tok],19+4*xs.length+K,?_,?_⟩
          · simp [tok,ExtendedToken.kind,ExtendedFrame.kind,hk]
          · simpa [extendedWord,List.append_assoc] using path_append henter hpath
      | sealed xs =>
        have hx := bval_bound xs
        have hp : 0<2^xs.length := Nat.pow_pos (by decide)
        by_cases hfit : bval xs+1<2^xs.length
        · change 2^bs.length≤bval bs+2*extendedDemand rest ((bval xs+1)/2^xs.length) at hbad
          rw [Nat.div_eq_of_lt hfit,extendedDemand_zero] at hbad
          have hb := bval_bound bs
          omega
        · have hm : bval xs+1=2^xs.length := by omega
          have he : xs=List.replicate xs.length true := bval_injective_length
            (by simp) (by have H := bval_ones xs.length; omega)
          have hbad' : 2^bs.length≤bval bs+2*extendedDemand rest 1 := by
            change 2^bs.length≤bval bs+2*extendedDemand rest ((bval xs+1)/2^xs.length) at hbad
            simpa [hm,Nat.div_self hp] using hbad
          let tok := ExtendedToken.sealed xs.length
          obtain ⟨ts,K,hk,hpath⟩ := ih rest bs (tok.word++U) hr hpos heven hbad'
          have henter : Path (18+4*xs.length)
              ⟨D,sealBlock xs (extendedWord rest (1::bitsL bs)),U⟩
              ⟨B,extendedWord rest (1::bitsL bs),tok.word++U⟩ := by
            rw [he]
            simpa [tok,ExtendedToken.word,List.append_assoc] using sealBlock_enter xs.length (extendedWord rest (1::bitsL bs)) U
          refine ⟨ts++[tok],18+4*xs.length+K,?_,?_⟩
          · simp [tok,ExtendedToken.kind,ExtendedFrame.kind,hk]
          · simpa [extendedWord,List.append_assoc] using path_append henter hpath.startB_of_C
      | pass =>
        have hbad' : 2^bs.length≤bval bs+2*extendedDemand rest 1 := hbad
        let tok := ExtendedToken.pass
        obtain ⟨ts,K,hk,hpath⟩ := ih rest bs (tok.word++U) hr hpos heven hbad'
        have henter : Path 8 ⟨D,1::0::1::extendedWord rest (1::bitsL bs),U⟩
            ⟨B,extendedWord rest (1::bitsL bs),tok.word++U⟩ := pass_enter _ _
        refine ⟨ts++[tok],8+K,?_,?_⟩
        · simp [tok,ExtendedToken.kind,ExtendedFrame.kind,hk]
        · simpa [extendedWord,List.append_assoc] using path_append henter hpath.startB_of_C
      | double =>
        let L := extendedWord rest (1::bitsL bs)
        have henter : Path 5 ⟨D,1::0::L,U⟩ ⟨D,L,1::2::U⟩ := by
          simpa [pairs] using pair_scan 1 L U
        by_cases hf : bval bs+2*extendedDemand rest 1<2^bs.length
        · obtain ⟨rest',cs,k,hu,hl,hv,hk,hiter⟩ :=
            extended_binary_range rest 1 bs [] (by simp [GoodWord]) hf
          simp only [List.append_nil] at hiter
          have hgood : GoodWord (1::bitsL bs) :=
            good_append (L := [1]) (by simp [GoodWord,allowed]) (bits_good bs)
          have hrun := (hiter.one.sound (inv_D _ (extended_good rest hgood)) (1::2::U)).2
          let M := extendedWord rest' (1::bitsL cs)
          have hp : Path k ⟨D,L,1::2::U⟩ ⟨F,M,1::2::U⟩ := by
            simpa [L,M,offer] using hrun
          have hs := hu.demand_add 1
          have hb' : 2^cs.length≤bval cs+2*extendedDemand rest' 1 := by
            rw [hl,hv]
            change 2^bs.length≤bval bs+2*extendedDemand rest (2*1) at hbad
            rw [show 2*1=1+1 by decide,hs] at hbad
            omega
          have hr' : rest'.length≤n := by rw [hu.same_length]; exact hr
          obtain ⟨ts,K,hkind,hpath⟩ := ih rest' cs (1::1::0::U) hr' (by omega) (by omega) hb'
          have H := path_append (path_append (path_append henter hp) (F12_enter M U)) hpath
          rw [hl] at H
          refine ⟨ts++[.second],5+k+9+K,?_,?_⟩
          · simp [ExtendedToken.kind,ExtendedFrame.kind,hkind,hu.same_kind]
          · simpa [extendedWord,ExtendedToken.word,List.append_assoc,L] using H
        · obtain ⟨ts,K,hkind,hpath⟩ := ih rest bs (1::2::U) hr hpos heven (by omega)
          refine ⟨ts++[.first],5+K,?_,?_⟩
          · simp [ExtendedToken.kind,ExtendedFrame.kind,hkind]
          · simpa [extendedWord,ExtendedToken.word,List.append_assoc,L] using path_append henter hpath

theorem extended_even_exception (frames : List ExtendedFrame)
    (bs : List Bool) (U : List Nat)
    (hpos : 0<bs.length) (heven : bval bs%2=0)
    (hbad : 2^bs.length≤bval bs+2*extendedDemand frames 1) :
    ∃ (ts : List ExtendedToken) (K : Nat), (ts.map ExtendedToken.kind).reverse=frames.map ExtendedFrame.kind ∧
      Path K ⟨D,extendedWord frames (1::bitsL bs),U⟩
        ⟨C,List.replicate (bs.length+1) 4,0::((ts.map ExtendedToken.word).flatten++U)⟩ :=
  extended_even_exception_aux frames.length frames bs U (Nat.le_refl _) hpos heven hbad

#print axioms sealBlock_enter
#print axioms pass_enter
#print axioms extended_even_exception

end H013Separator
