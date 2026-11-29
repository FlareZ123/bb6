import F368GrammarRules
namespace F368.Grammar.InnerExcursion
open NestedFatal (U V B C A X Y)

def Returns (p : Scan) (w g : List Tok) : Prop :=
  ∃ n, ∀ r, run n (entry p w r) = some (a (gTape g) r)

def Halts (p : Scan) (w : List Tok) : Prop :=
  ∃ n, ∀ r, run n (entry p w r) = none

inductive Mark where
  | capB
  | b

def Mark.tok : Mark → Tok
  | .capB => .capB
  | .b => .b

theorem pending_return (m : Mark) {w g : List Tok} (h : Returns .D w g) :
    Returns .P (m.tok::w) (.u::m.tok::g) := by
  obtain ⟨n,hn⟩ := h
  cases m with
  | capB =>
    exact ⟨56+n+14,fun r => run_comp (run_comp (pB (gTape w) r)
      (hn (pre rawUB r))) (restoreUB (gTape g) r)⟩
  | b =>
    exact ⟨32+n+10,fun r => run_comp (run_comp (pb (gTape w) r)
      (hn (pre rawUb r))) (restoreUb (gTape g) r)⟩

theorem pending_halt (m : Mark) {w : List Tok} (h : Halts .D w) :
    Halts .P (m.tok::w) := by
  obtain ⟨n,hn⟩ := h
  cases m with
  | capB =>
    refine ⟨56+n,?_⟩
    intro r
    rw [run_add]
    change (run 56 (d (pre V (pre B (gTape w))) r)).bind (run n) = none
    rw [pB (gTape w) r]
    exact hn (pre rawUB r)
  | b =>
    refine ⟨32+n,?_⟩
    intro r
    rw [run_add]
    change (run 32 (d (pre V (pre bBits (gTape w))) r)).bind (run n) = none
    rw [pb (gTape w) r]
    exact hn (pre rawUb r)

theorem pending_total (m : Mark) (w : List Tok) :
    (Halts .D w ∧ Halts .P (m.tok::w)) ∨
    ∃ g, Returns .D w g ∧ Returns .P (m.tok::w) (.u::m.tok::g) := by
  rcases certify .D w with ⟨n,hn⟩ | ⟨g,n,_,hn⟩
  · exact Or.inl ⟨⟨n,hn⟩,pending_halt m ⟨n,hn⟩⟩
  · exact Or.inr ⟨g,⟨n,hn⟩,pending_return m ⟨n,hn⟩⟩

theorem pending_split (m : Mark) (g : List Tok) :
    splitBlocks (.u::m.tok::g) = ([false],m.tok::g) := by
  cases m <;> rfl

theorem clean_B_return {w g : List Tok} (h : Returns .E w g) :
    Returns .D (.capB::w) (.v::g) := by
  obtain ⟨n,hn⟩ := h
  exact ⟨10+n+6,fun r => run_comp (run_comp (dB (gTape w) r)
    (hn (pre Y r))) (restoreV (gTape g) r)⟩

theorem clean_B_halt {w : List Tok} (h : Halts .E w) :
    Halts .D (.capB::w) := by
  obtain ⟨n,hn⟩ := h
  refine ⟨10+n,?_⟩
  intro r
  rw [run_add]
  change (run 10 (d (pre B (gTape w)) r)).bind (run n) = none
  rw [dB (gTape w) r]
  exact hn (pre Y r)

theorem clean_b_return (w : List Tok) :
    Returns .D (.b::w) (.c::w) :=
  ⟨7,fun r => db (gTape w) r⟩

/-- A merged inner trajectory only needs root transitions strictly earlier
    than the enclosing pending section. No bound on the valuation is used. -/
theorem causal_pending (m : Mark) (root : Nat → List Tok) (n offset b j : Nat)
    (hbound : b ≤ n+offset)
    (h : ∀ i, i < n+offset+j+1 → Returns .D (root i) (root (i+1))) :
    Returns .P (m.tok::root (b+j)) (.u::m.tok::root (b+j+1)) :=
  pending_return m (h (b+j) (by omega))

#print axioms pending_return
#print axioms pending_halt
#print axioms pending_total
#print axioms clean_B_return
#print axioms clean_B_halt
#print axioms clean_b_return
#print axioms causal_pending
end F368.Grammar.InnerExcursion
