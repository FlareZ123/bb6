import Std

namespace BB6.ProofRosterReduction

abbrev Bound := Nat → String → Prop

def BoundedList (P : Bound) (B : Nat) (xs : List String) : Prop :=
  ∀ s ∈ xs, P B s

/-- An edge contains the actual all-bound transfer theorem, not just an ID. -/
structure Edge (P : Bound) where
  first : String
  second : String
  transfer : ∀ B, P B second → P B first

def add (P : Bound) (known : List String) (e : Edge P) : List String :=
  if e.second ∈ known then e.first :: known else known

theorem add_sound (P : Bound) (B : Nat) (known : List String) (e : Edge P)
    (h : BoundedList P B known) : BoundedList P B (add P known e) := by
  unfold add
  split
  · rename_i hmem
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact e.transfer B (h _ hmem)
    · exact h _ hs
  · exact h

def expand (P : Bound) (known : List String) (edges : List (Edge P)) : List String :=
  edges.foldl (add P) known

theorem expand_sound (P : Bound) (B : Nat) (known : List String) (edges : List (Edge P))
    (h : BoundedList P B known) : BoundedList P B (expand P known edges) := by
  induction edges generalizing known with
  | nil => exact h
  | cons e es ih =>
    exact ih (add P known e) (add_sound P B known e h)

/-- A closed finite group reduction, parametrized by the same bound. -/
structure GroupReduction (P : Bound) where
  original : List String
  selected : List String
  sound : ∀ B, BoundedList P B selected → BoundedList P B original

def byEdges (P : Bound) (original selected : List String) (edges : List (Edge P))
    (he : (expand P selected edges).mergeSort = original.mergeSort) : GroupReduction P where
  original := original
  selected := selected
  sound := by
    intro B h s hs
    apply expand_sound P B selected edges h s
    apply List.mem_mergeSort.mp
    rw [he]
    exact List.mem_mergeSort.mpr hs

def identity (P : Bound) (xs : List String) : GroupReduction P where
  original := xs
  selected := xs
  sound := fun _ h => h

def original (P : Bound) (gs : List (GroupReduction P)) : List String :=
  gs.flatMap (·.original)

def selected (P : Bound) (gs : List (GroupReduction P)) : List String :=
  gs.flatMap (·.selected)

theorem reduce (P : Bound) (gs : List (GroupReduction P)) (B : Nat)
    (h : BoundedList P B (selected P gs)) : BoundedList P B (original P gs) := by
  intro s hs
  rcases List.mem_flatMap.mp hs with ⟨g,hg,hs⟩
  exact g.sound B (fun t ht => h t (List.mem_flatMap.mpr ⟨g,hg,ht⟩)) s hs

#print axioms reduce
#print axioms byEdges
end BB6.ProofRosterReduction
