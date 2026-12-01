import F126Length

namespace BB6.Agent26F126HeadLift
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent26F126GapDrain
open BB6.Agent26F126RightPass BB6.Agent26F126LeftPass
open BB6.Agent26F126Section BB6.Agent26F126Normalized BB6.Agent26F126FreshBlocks

/-- Add cells to the oldest buffer atom, leaving every younger atom fixed. -/
def growLast (d : Nat) : List Nat → List Nat
  | [] => []
  | [n] => [n+d]
  | n::m::ns => n::growLast d (m::ns)

private theorem ones_add (a b : Nat) : ones (a+b) = ones a++ones b := by
  induction a with
  | zero => simp [ones,rep]
  | succ a ih =>
    rw [Nat.succ_add]
    change true::ones (a+b) = (true::ones a)++ones b
    rw [ih]
    rfl

private theorem pair_ones (k : Nat) : rep pair k = ones (2*k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rep,ih,show 2*(k+1)=2*k+2 by omega]
    rfl

private theorem lead_ones' (n : Nat) (L : List Bool) :
    lead (ones n++L) = n+lead L := by
  induction n with
  | zero => simp [ones,rep]
  | succ n ih =>
    change lead (true::(ones n++L)) = n+1+lead L
    rw [lead,ih]
    omega

private theorem lead_reset (k : Nat) (L : List Bool) (hk : 0<k) :
    lead (one3++zeros k++true::L) = 3 := by
  cases k with
  | zero => omega
  | succ k => rfl

/-- The left scan never inspects the oldest buffer size. Only a singleton
    A-turn may bump it, which commutes with the extension. -/
theorem left_grow {m : Bool} {L : List Bool} {ns : List Nat}
    {phase : Bool} {base : List Bool} {buf : List Nat}
    (h : BB6.Agent26F126LeftPass.Pass m L ns phase base buf) (d : Nat) :
    BB6.Agent26F126LeftPass.Pass m L (growLast d ns) phase base (growLast d buf) := by
  induction h with
  | aTurn L n ns =>
    cases ns with
    | nil =>
      simpa only [growLast,show n+1+d=n+d+1 by omega] using
        BB6.Agent26F126LeftPass.Pass.aTurn L (n+d) []
    | cons a as =>
      simpa only [growLast] using
        BB6.Agent26F126LeftPass.Pass.aTurn L n (growLast d (a::as))
  | fTurn L ns => exact .fTurn L _
  | aBlank n ns =>
    cases ns with
    | nil =>
      simpa only [growLast,show n+1+d=n+d+1 by omega] using
        BB6.Agent26F126LeftPass.Pass.aBlank (n+d) []
    | cons a as =>
      simpa only [growLast] using
        BB6.Agent26F126LeftPass.Pass.aBlank n (growLast d (a::as))
  | fBlank ns => exact .fBlank _
  | fOne L ns => exact .fOne L _
  | step g k odd L n ns phase out buf h ih =>
    have H : growLast d ((2*k+g.base)::(g.extra++n::ns)) =
        (2*k+g.base)::(g.extra++growLast d (n::ns)) := by
      cases g <;> simp [Gap.extra,growLast]
    rw [H] at ih
    cases ns with
    | nil =>
      simpa only [growLast] using
        BB6.Agent26F126LeftPass.Pass.step g k odd L (n+d) [] phase out (growLast d buf) ih
    | cons a as =>
      simpa only [growLast] using
        BB6.Agent26F126LeftPass.Pass.step g k odd L n (growLast d (a::as)) phase out (growLast d buf) ih

/-- Exactly two possible effects on the output: prepend ones to the
    leading block, or extend the positive gap emitted by the oldest B atom. -/
inductive ShapeGrow (d : Nat) : List Bool → List Bool → Prop where
  | direct (out : List Bool) (hg : 6≤lead out) :
      ShapeGrow d out (ones d++out)
  | reset (k : Nat) (L : List Bool) (hk : 0<k) :
      ShapeGrow d (one3++zeros k++true::L) (one3++zeros (k+d)++true::L)

theorem right_grow {phase : Bool} {ns : List Nat} {L out : List Bool}
    (h : BB6.Agent26F126RightPass.Pass phase ns L out)
    (n d : Nat) (hn : ns.getLast? = some n) (hn3 : 3≤n) (hb : 3≤lead L) :
    ∃ v, BB6.Agent26F126RightPass.Pass phase (growLast d ns) L v ∧ ShapeGrow d out v := by
  induction h with
  | aNil L => simp at hn
  | bNil L => simp at hn
  | aCons a as L out h ih =>
    cases as with
    | nil =>
      simp at hn
      subst n
      cases h
      refine ⟨ones d++(ones a++true::L),?_,.direct _ ?_⟩
      · change BB6.Agent26F126RightPass.Pass false [a+d] (true::L) _
        rw [←List.append_assoc,←ones_add,Nat.add_comm d a]
        exact .aCons (a+d) [] L _ (.bNil _)
      · rw [lead_ones']
        omega
    | cons b bs =>
      have Hb : 3≤lead (ones a++true::L) := by rw [lead_ones']; omega
      obtain ⟨v,hv,hg⟩ := ih (by simpa only [List.getLast?_cons_cons] using hn) Hb
      exact ⟨v,by simpa only [growLast] using
        BB6.Agent26F126RightPass.Pass.aCons a (growLast d (b::bs)) L v hv,hg⟩
  | bCons k ns L out h ih =>
    cases ns with
    | nil =>
      simp at hn
      subst n
      cases h
      refine ⟨one3++zeros (k+d)++true::L,?_,.reset k L (by omega)⟩
      change BB6.Agent26F126RightPass.Pass true [k+2+d] L _
      rw [show k+2+d=k+d+2 by omega]
      exact .bCons (k+d) [] L _ (.aNil _)
    | cons b bs =>
      have Hb : 3≤lead (one3++zeros k++true::L) := by
        change 3≤lead (ones 3++zeros k++true::L)
        rw [List.append_assoc,lead_ones']
        omega
      obtain ⟨v,hv,hg⟩ := ih (by simpa only [List.getLast?_cons_cons] using hn) Hb
      exact ⟨v,by simpa only [growLast] using
        BB6.Agent26F126RightPass.Pass.bCons k (growLast d (b::bs)) L v hv,hg⟩

private theorem left_base_lead {m : Bool} {L : List Bool} {ns : List Nat}
    {phase : Bool} {base : List Bool} {buf : List Nat}
    (h : BB6.Agent26F126LeftPass.Pass m L ns phase base buf) : 3≤lead base := by
  obtain ⟨T,ht,hb⟩ := left_residue h
  obtain ⟨y,rest,hy,hw,ha⟩ := hb
  rw [hw,lead_ones']
  cases phase <;> simp at hy <;> omega

private theorem prefix_grow (a k d : Nat) (L : List Bool) :
    ones (2*d)++(ones a++rep pair k++L) = ones a++rep pair (k+d)++L := by
  simp only [pair_ones,←List.append_assoc,←ones_add]
  rw [show 2*d+(a+2*k)=a+2*(k+d) by omega]

/-- Every checked section at a small head lifts uniformly to any larger
    head of the same parity. No giant unary tape needs to be evaluated. -/
theorem section_grow {w out : List Bool} (h : Section w out) (d : Nat) :
    ∃ v, Section (ones (2*d)++w) v ∧ ShapeGrow (2*d) out v := by
  cases h with
  | even k L phase base out buf hl hr =>
    obtain ⟨n,hn,hle⟩ := left_last hl (2*k+3) rfl
    obtain ⟨v,hv,hg⟩ := right_grow hr n (2*d) hn (by omega) (left_base_lead hl)
    have hl' := left_grow hl (2*d)
    change BB6.Agent26F126LeftPass.Pass false L [2*k+3+2*d] phase base (growLast (2*d) buf) at hl'
    rw [show 2*k+3+2*d=2*(k+d)+3 by omega] at hl'
    refine ⟨v,?_,hg⟩
    change Section (ones (2*d)++(ones 4++rep pair k++L)) v
    rw [prefix_grow]
    exact .even (k+d) L phase base v _ hl' hv
  | odd k L phase base out buf hl hr =>
    obtain ⟨n,hn,hle⟩ := left_last hl (2*k+3) rfl
    obtain ⟨v,hv,hg⟩ := right_grow hr n (2*d) hn (by omega) (left_base_lead hl)
    have hl' := left_grow hl (2*d)
    change BB6.Agent26F126LeftPass.Pass true L [2*k+3+2*d] phase base (growLast (2*d) buf) at hl'
    rw [show 2*k+3+2*d=2*(k+d)+3 by omega] at hl'
    refine ⟨v,?_,hg⟩
    change Section (ones (2*d)++(ones 3++rep pair k++L)) v
    rw [prefix_grow]
    exact .odd (k+d) L phase base v _ hl' hv

theorem grow_direct {w out : List Bool} (h : Section w out) (hg : 6≤lead out) (d : Nat) :
    Section (ones (2*d)++w) (ones (2*d)++out) := by
  obtain ⟨v,hv,hs⟩ := section_grow h d
  cases hs with
  | direct => exact hv
  | reset k L hk =>
    have H := lead_reset k L hk
    omega

private theorem zeros_inj {k j : Nat} {L R : List Bool}
    (h : zeros k++true::L = zeros j++true::R) : k=j ∧ L=R := by
  induction k generalizing j with
  | zero =>
    cases j with
    | zero =>
      have H : L=R := by simpa [zeros,rep] using h
      exact ⟨rfl,H⟩
    | succ j => simp [zeros,rep] at h
  | succ k ih =>
    cases j with
    | zero => simp [zeros,rep] at h
    | succ j =>
      have H : zeros k++true::L = zeros j++true::R := by simpa [zeros,rep] using h
      obtain ⟨rfl,rfl⟩ := ih H
      exact ⟨rfl,rfl⟩

theorem grow_reset {w out : List Bool} (h : Section w out)
    (k : Nat) (L : List Bool) (hk : 0<k) (he : out=one3++zeros k++true::L) (d : Nat) :
    Section (ones (2*d)++w) (one3++zeros (k+2*d)++true::L) := by
  obtain ⟨v,hv,hs⟩ := section_grow h d
  cases hs with
  | direct out hlarge =>
    rw [he,lead_reset k L hk] at hlarge
    omega
  | reset j T hj =>
    have H : zeros j++true::T = zeros k++true::L := by
      simpa [one3,List.append_assoc] using he
    obtain ⟨rfl,rfl⟩ := zeros_inj H
    exact hv

#print axioms left_grow
#print axioms right_grow
#print axioms section_grow
#print axioms grow_direct
#print axioms grow_reset
end BB6.Agent26F126HeadLift
