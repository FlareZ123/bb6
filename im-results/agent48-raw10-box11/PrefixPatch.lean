import Std

/-! Clock-preserving calculus for composable two-stack prefix patches.
    No simulator, search algorithm or machine-specific semantics is assumed. -/
namespace BB6.PrefixPatch

structure StackPatch (α : Type) where
  input : List α
  output : List α
  closed : Bool
  deriving Repr, DecidableEq

def StackPatch.Allows (p : StackPatch α) (tail : List α) : Prop :=
  p.closed = true → tail = []

/-- Strip a specified prefix, refusing mismatches. -/
def strip [DecidableEq α] : List α → List α → Option (List α)
  | [], ys => some ys
  | _::_, [] => none
  | x::xs, y::ys => if x = y then strip xs ys else none

theorem strip_sound [DecidableEq α] {xs ys tail : List α}
    (h : strip xs ys = some tail) : ys = xs ++ tail := by
  induction xs generalizing ys tail with
  | nil => simpa [strip] using h
  | cons x xs ih =>
    cases ys with
    | nil => simp [strip] at h
    | cons y ys =>
      by_cases he : x = y
      · subst y
        simp [strip] at h
        have hh := ih h
        simp [hh]
      · simp [strip,he] at h

theorem strip_complete [DecidableEq α] (xs tail : List α) :
    strip xs (xs++tail) = some tail := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [strip,ih]

/-- Compose two patches, allowing either one's interface to be the longer
prefix. A closed end cannot be matched with a nonempty intermediate suffix. -/
def StackPatch.compose [DecidableEq α] (p q : StackPatch α) : Option (StackPatch α) :=
  match strip q.input p.output with
  | some rest =>
    if q.closed && !rest.isEmpty then none
    else some ⟨p.input,q.output++rest,p.closed || q.closed⟩
  | none =>
    match strip p.output q.input with
    | some rest =>
      if p.closed && !rest.isEmpty then none
      else some ⟨p.input++rest,q.output,p.closed || q.closed⟩
    | none => none

/-- Composition is not merely a syntactic merge: every allowed concrete tail
factors through a common intermediate stack and both original tail guards. -/
theorem StackPatch.compose_sound [DecidableEq α] {p q r : StackPatch α}
    (h : p.compose q = some r) (tail : List α) (ht : r.Allows tail) :
    ∃ t u, p.Allows t ∧ q.Allows u ∧
      r.input++tail = p.input++t ∧
      p.output++t = q.input++u ∧
      q.output++u = r.output++tail := by
  unfold StackPatch.compose at h
  split at h
  next rest hs =>
    have he := strip_sound hs
    split at h
    · contradiction
    next hc =>
      injection h with hr
      subst r
      refine ⟨tail,rest++tail,?_,?_,rfl,?_,?_⟩
      · intro hp
        exact ht (by simp [hp])
      · intro hq
        have hrest : rest = [] := by simpa [hq] using hc
        have htail : tail = [] := ht (by simp [hq])
        simp [hrest,htail]
      · simp [he,List.append_assoc]
      · simp [List.append_assoc]
  next hs =>
    split at h
    next rest hs' =>
      have he := strip_sound hs'
      split at h
      · contradiction
      next hc =>
        injection h with hr
        subst r
        refine ⟨rest++tail,tail,?_,?_,?_,?_,rfl⟩
        · intro hp
          have hrest : rest = [] := by simpa [hp] using hc
          have htail : tail = [] := ht (by simp [hp])
          simp [hrest,htail]
        · intro hq
          exact ht (by simp [hq])
        · simp [List.append_assoc]
        · simp [he,List.append_assoc]
    · contradiction

theorem prefixes_comparable {a b t u : List α} (h : a++t = b++u) :
    (∃ r, a = b++r ∧ u = r++t) ∨
    (∃ r, b = a++r ∧ t = r++u) := by
  induction a generalizing b with
  | nil =>
    exact Or.inr ⟨b,by simp,by simpa using h⟩
  | cons x xs ih =>
    cases b with
    | nil => exact Or.inl ⟨x::xs,by simp,by simpa using h.symm⟩
    | cons y ys =>
      have hc : x = y ∧ xs++t = ys++u := by simpa using h
      have heq := hc.1
      subst y
      rcases ih hc.2 with ⟨r,hr,hu⟩|⟨r,hr,ht⟩
      · exact Or.inl ⟨r,by simp [hr],hu⟩
      · exact Or.inr ⟨r,by simp [hr],ht⟩

/-- Whenever both concrete patches can apply consecutively, their merge
exists and admits the actual input tail. -/
theorem StackPatch.compose_complete [DecidableEq α] {p q : StackPatch α}
    (t u : List α) (hp : p.Allows t) (hq : q.Allows u)
    (he : p.output++t = q.input++u) :
    ∃ r v, p.compose q = some r ∧ r.Allows v ∧
      p.input++t = r.input++v ∧ q.output++u = r.output++v := by
  unfold StackPatch.compose
  split
  next rest hs =>
    have hh := strip_sound hs
    have hu : u = rest++t := by
      rw [hh,List.append_assoc] at he
      simpa using he.symm
    have hc : (q.closed && !rest.isEmpty) = false := by
      cases hq' : q.closed
      · simp [hq']
      · have hh' := hq hq'
        rw [hu] at hh'
        have hrest : rest = [] := (List.append_eq_nil_iff.mp hh').1
        simp [hrest,hq']
    simp only [hc,Bool.false_eq_true,ite_false]
    refine ⟨_,t,rfl,?_,rfl,?_⟩
    · intro h
      simp only [Bool.or_eq_true] at h
      rcases h with h|h
      · exact hp h
      · have hh' := hq h
        rw [hu] at hh'
        exact (List.append_eq_nil_iff.mp hh').2
    · simp [hu,List.append_assoc]
  next hs =>
    rcases prefixes_comparable he with ⟨r,hr,_⟩|⟨r,hr,ht⟩
    · rw [hr,strip_complete] at hs
      contradiction
    · have hstrip : strip p.output q.input = some r := by rw [hr,strip_complete]
      rw [hstrip]
      have hc : (p.closed && !r.isEmpty) = false := by
        cases hp' : p.closed
        · simp [hp']
        · have hh' := hp hp'
          rw [ht] at hh'
          have hr' : r = [] := (List.append_eq_nil_iff.mp hh').1
          simp [hr',hp']
      simp only [hc,Bool.false_eq_true,ite_false]
      refine ⟨_,u,rfl,?_,?_,rfl⟩
      · intro h
        simp only [Bool.or_eq_true] at h
        rcases h with h|h
        · have hh' := hp h
          rw [ht] at hh'
          exact (List.append_eq_nil_iff.mp hh').2
        · exact hq h
      · simp [ht,List.append_assoc]

structure Config (μ α : Type) where
  mode : μ
  left : List α
  right : List α
  deriving Repr, DecidableEq

structure Patch (μ α : Type) where
  src : μ
  dst : μ
  left : StackPatch α
  right : StackPatch α
  cost : Nat
  deriving Repr, DecidableEq

def Patch.Valid (path : Nat → Config μ α → Config μ α → Prop) (p : Patch μ α) : Prop :=
  ∀ l u, p.left.Allows l → p.right.Allows u →
    path p.cost ⟨p.src,p.left.input++l,p.right.input++u⟩
      ⟨p.dst,p.left.output++l,p.right.output++u⟩

def Patch.compose [DecidableEq μ] [DecidableEq α] (p q : Patch μ α) : Option (Patch μ α) :=
  if p.dst = q.src then do
    let l ← p.left.compose q.left
    let u ← p.right.compose q.right
    return ⟨p.src,q.dst,l,u,p.cost+q.cost⟩
  else none

theorem Patch.compose_sound [DecidableEq μ] [DecidableEq α]
    {path : Nat → Config μ α → Config μ α → Prop}
    (trans : ∀ {a b s t v}, path a s t → path b t v → path (a+b) s v)
    {p q r : Patch μ α} (hp : p.Valid path) (hq : q.Valid path)
    (h : p.compose q = some r) : r.Valid path := by
  unfold Patch.compose at h
  split at h
  next hm =>
    cases hl : p.left.compose q.left with
    | none => simp [hl] at h
    | some l =>
      cases hu : p.right.compose q.right with
      | none => simp [hl,hu] at h
      | some u =>
        simp [hl,hu] at h
        subst r
        intro tl tu htl htu
        obtain ⟨l1,l2,hl1,hl2,hiL,hmL,hoL⟩ := StackPatch.compose_sound hl tl htl
        obtain ⟨u1,u2,hu1,hu2,hiU,hmU,hoU⟩ := StackPatch.compose_sound hu tu htu
        have hf := hp l1 u1 hl1 hu1
        have hg := hq l2 u2 hl2 hu2
        rw [hm,hmL,hmU] at hf
        have hc := trans hf hg
        simpa [← hiL,← hiU,hoL,hoU] using hc
  · contradiction

#print axioms StackPatch.compose_sound
#print axioms StackPatch.compose_complete
#print axioms Patch.compose_sound
end BB6.PrefixPatch
