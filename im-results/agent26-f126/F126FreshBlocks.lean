import F126Normalized

namespace BB6.Agent26F126FreshBlocks
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent26F126GapDrain BB6.Agent26F126SweepTransducer
open BB6.Agent26F126RightPass BB6.Agent26F126LeftPass BB6.Agent26F126Section BB6.Agent26F126Normalized

private theorem ones_add (a b : Nat) : ones (a+b) = ones a++ones b := by
  induction a with
  | zero => simp [ones,rep]
  | succ a ih =>
    rw [Nat.succ_add]
    change true::ones (a+b) = (true::ones a)++ones b
    rw [ih]
    rfl

/-- All fresh interior blocks inserted before the residual input tail are
    separated by a positive gap and contain at least six ones. -/
inductive Added (T : List Bool) : List Bool → Prop where
  | nil : Added T T
  | block (g x : Nat) (L : List Bool) (hg : 0<g) (hx : 6≤x)
      (h : Added T L) : Added T (zeros g++ones x++L)

def Ready (phase : Bool) (T w : List Bool) : Prop :=
  ∃ y rest, (if phase then 5 else 3) ≤ y ∧
    w = ones y++rest ∧ Added T rest

def Fresh (T w : List Bool) : Prop :=
  ∃ y rest, 3≤y ∧ w=ones y++rest ∧ Added T rest

/-- The arithmetic right pass cannot make a short interior run from scratch.
    The weaker bound three for the open A tip is sufficient: the next A atom
    has at least two cells, so the subsequent B closure has at least six. -/
theorem right_fresh {phase : Bool} {ns : List Nat} {L out T : List Bool}
    (h : BB6.Agent26F126RightPass.Pass phase ns L out)
    (hns : ∀ n ∈ ns, 2≤n) (hg : Ready phase T L) :
    Fresh T out := by
  induction h with
  | aNil L =>
    obtain ⟨y,rest,hy,hw,ha⟩ := hg
    exact ⟨y,rest,hy,hw,ha⟩
  | bNil L =>
    obtain ⟨y,rest,hy,hw,ha⟩ := hg
    exact ⟨y,rest,by simp at hy; omega,hw,ha⟩
  | aCons n ns L out h ih =>
    have hn : 2≤n := hns n (by simp)
    obtain ⟨y,rest,hy,hw,ha⟩ := hg
    apply ih
    · intro m hm
      exact hns m (by simp [hm])
    · refine ⟨n+y,rest,?_,?_,ha⟩
      · simp at hy ⊢
        omega
      · rw [← List.append_assoc,← ones_add] at *
        rw [hw]
  | bCons k ns L out h ih =>
    obtain ⟨y,rest,hy,hw,ha⟩ := hg
    have Hns : ∀ m ∈ ns, 2≤m := by
      intro m hm
      exact hns m (by simp [hm])
    apply ih Hns
    cases k with
    | zero =>
      refine ⟨4+y,rest,by simp; omega,?_,ha⟩
      rw [hw,ones_add]
      rfl
    | succ k =>
      refine ⟨3,zeros (k+1)++ones (y+1)++rest,by decide,?_,?_⟩
      · rw [hw,show y+1=1+y by omega,ones_add]
        simp only [List.append_assoc]
        rfl
      · exact .block (k+1) (y+1) rest (by omega) (by simp at hy; omega) ha

theorem left_atoms {mode : Bool} {L : List Bool} {ns : List Nat}
    {phase : Bool} {base : List Bool} {buf : List Nat}
    (h : BB6.Agent26F126LeftPass.Pass mode L ns phase base buf)
    (hns : ∀ n ∈ ns, 2≤n) : ∀ n ∈ buf, 2≤n := by
  induction h with
  | aTurn L a as =>
    intro n hn
    simp only [List.mem_cons] at hn
    rcases hn with rfl | hn
    · have ha := hns a (by simp); omega
    · exact hns n (by simp [hn])
  | fTurn L ns => exact hns
  | aBlank a as =>
    intro n hn
    simp only [List.mem_cons] at hn
    rcases hn with rfl | hn
    · have ha := hns a (by simp); omega
    · exact hns n (by simp [hn])
  | fBlank ns => exact hns
  | fOne L ns => exact hns
  | step g k odd L a as phase out buf h ih =>
    apply ih
    intro n hn
    cases g <;> simp [Gap.base,Gap.extra] at hn
    all_goals
      rcases hn with rfl | hn
      · omega
      · first
        | exact hns n hn
        | rcases hn with rfl | hn
          · omega
          · exact hns n hn

/-- The residual suffix records the exact source cut. A wide turn consumes
    four zeros; F1 keeps its zero but removes exactly one one. No other
    alteration is made to the old unprocessed suffix. -/
inductive Residue : List Bool → List Bool → Prop where
  | wide (L : List Bool) : Residue (zero4++L) L
  | blank : Residue [] []
  | one (L : List Bool) : Residue ([false,true]++L) (false::L)
  | cross (g : Gap) (k : Nat) (odd : Bool) {L T : List Bool}
      (h : Residue L T) :
      Residue (g.prefix++rep pair k++(if odd then [true] else [])++L) T

theorem left_residue {mode : Bool} {L : List Bool} {ns : List Nat}
    {phase : Bool} {base : List Bool} {buf : List Nat}
    (h : BB6.Agent26F126LeftPass.Pass mode L ns phase base buf) :
    ∃ T, Residue L T ∧ Ready phase T base := by
  induction h with
  | aTurn L n ns => exact ⟨L,.wide L,6,L,by decide,rfl,.nil⟩
  | fTurn L ns => exact ⟨L,.wide L,5,L,by decide,rfl,.nil⟩
  | aBlank n ns => exact ⟨[],.blank,6,[],by decide,rfl,.nil⟩
  | fBlank ns => exact ⟨[],.blank,5,[],by decide,rfl,.nil⟩
  | fOne L ns => exact ⟨false::L,.one L,3,false::L,by decide,rfl,.nil⟩
  | step g k odd L n ns phase out buf h ih =>
    obtain ⟨T,ht,hb⟩ := ih
    exact ⟨T,.cross g k odd ht,hb⟩

/-- Every source section has an exact residual input suffix, preceded by
    a fresh prefix of long interior runs. In particular the only source
    rule capable of shortening a surviving interior run is Residue.one. -/
theorem section_fresh {w out : List Bool} (h : Section w out) :
    ∃ L T, (∃ pre, w=pre++L) ∧ Residue L T ∧ Fresh T out := by
  cases h with
  | even k L phase base out buf hl hr =>
    obtain ⟨T,hT,hb⟩ := left_residue hl
    have ha := left_atoms hl (by intro n hn; simp at hn; omega)
    exact ⟨L,T,⟨one4++rep pair k,rfl⟩,hT,right_fresh hr ha hb⟩
  | odd k L phase base out buf hl hr =>
    obtain ⟨T,hT,hb⟩ := left_residue hl
    have ha := left_atoms hl (by intro n hn; simp at hn; omega)
    exact ⟨L,T,⟨one3++rep pair k,rfl⟩,hT,right_fresh hr ha hb⟩

#print axioms right_fresh
#print axioms left_atoms
#print axioms left_residue
#print axioms section_fresh
end BB6.Agent26F126FreshBlocks
