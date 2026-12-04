import PrefixPatch

namespace BB6.PrefixPatch

variable {μ α : Type} [DecidableEq μ] [DecidableEq α]

/-- A proof DAG node is either a checked finite base patch or the composition
of earlier nodes. The indices are into the already accepted bank. -/
inductive Instr (μ α : Type) where
  | base (steps : Nat) (patch : Patch μ α)
  | seq (indices : List Nat)
  deriving Repr

def Good (path : Nat → Config μ α → Config μ α → Prop)
    (bank : Array (Patch μ α)) : Prop :=
  ∀ (i : Nat) (p : Patch μ α), bank[i]? = some p → Patch.Valid path p

def evalSeq (bank : Array (Patch μ α)) : Patch μ α → List Nat → Option (Patch μ α)
  | p, [] => some p
  | p, i::is => do
    let q ← bank[i]?
    let r ← p.compose q
    evalSeq bank r is

def derive (baseCheck : Nat → Patch μ α → Bool) (bank : Array (Patch μ α)) :
    Instr μ α → Option (Patch μ α)
  | .base n p => if baseCheck n p then some p else none
  | .seq [] => none
  | .seq (i::is) => do
    let p ← bank[i]?
    evalSeq bank p is

def validate (baseCheck : Nat → Patch μ α → Bool) :
    Array (Patch μ α) → List (Instr μ α) → Option (Array (Patch μ α))
  | bank, [] => some bank
  | bank, a::as => do
    let p ← derive baseCheck bank a
    validate baseCheck (bank.push p) as

variable {path : Nat → Config μ α → Config μ α → Prop}

theorem evalSeq_sound
    (trans : ∀ {a b s t v}, path a s t → path b t v → path (a+b) s v)
    {bank : Array (Patch μ α)} (hg : Good path bank)
    (is : List Nat) {p r : Patch μ α} (hp : p.Valid path)
    (h : evalSeq bank p is = some r) : r.Valid path := by
  induction is generalizing p with
  | nil =>
    simp [evalSeq] at h
    subst r
    exact hp
  | cons i is ih =>
    simp only [evalSeq] at h
    cases he : bank[i]? with
    | none => simp [he] at h
    | some q =>
      simp only [he,Option.bind_some] at h
      cases hc : p.compose q with
      | none => simp [hc] at h
      | some v =>
        have hh : evalSeq bank v is = some r := by simpa [hc] using h
        exact ih (Patch.compose_sound trans hp (hg i q he) hc) hh

theorem derive_sound
    (trans : ∀ {a b s t v}, path a s t → path b t v → path (a+b) s v)
    {baseCheck : Nat → Patch μ α → Bool}
    (baseSound : ∀ n p, baseCheck n p = true → p.Valid path)
    {bank : Array (Patch μ α)} (hg : Good path bank)
    (a : Instr μ α) {p : Patch μ α} (h : derive baseCheck bank a = some p) :
    p.Valid path := by
  cases a with
  | base n q =>
    simp only [derive] at h
    split at h
    next hc =>
      injection h with he
      subst p
      exact baseSound n q hc
    · contradiction
  | seq is =>
    cases is with
    | nil => simp [derive] at h
    | cons i is =>
      simp only [derive] at h
      cases he : bank[i]? with
      | none => simp [he] at h
      | some q =>
        simp only [he,Option.bind_some] at h
        exact evalSeq_sound trans hg is (hg i q he) h

theorem good_push {bank : Array (Patch μ α)} {p : Patch μ α}
    (hg : Good path bank) (hp : p.Valid path) : Good path (bank.push p) := by
  intro i q h
  rw [Array.getElem?_push] at h
  split at h
  next hi =>
    injection h with hq
    subst q
    exact hp
  next hi => exact hg i q h

theorem validate_sound
    (trans : ∀ {a b s t v}, path a s t → path b t v → path (a+b) s v)
    {baseCheck : Nat → Patch μ α → Bool}
    (baseSound : ∀ n p, baseCheck n p = true → p.Valid path)
    (code : List (Instr μ α)) {bank out : Array (Patch μ α)}
    (hg : Good path bank) (h : validate baseCheck bank code = some out) :
    Good path out := by
  induction code generalizing bank with
  | nil =>
    simp [validate] at h
    subst out
    exact hg
  | cons a as ih =>
    simp only [validate] at h
    cases he : derive baseCheck bank a with
    | none => simp [he] at h
    | some p =>
      simp only [he,Option.bind_some] at h
      exact ih (good_push hg (derive_sound trans baseSound hg a he)) h

theorem empty_good : Good path (#[] : Array (Patch μ α)) := by
  intro i p h
  simp at h

/-- An accepted output node is a universal exact-clock theorem, not just
a numerical simulator result. -/
theorem checked_node
    (trans : ∀ {a b s t v}, path a s t → path b t v → path (a+b) s v)
    {baseCheck : Nat → Patch μ α → Bool}
    (baseSound : ∀ n p, baseCheck n p = true → p.Valid path)
    (code : List (Instr μ α)) {out : Array (Patch μ α)}
    (h : validate baseCheck #[] code = some out)
    (i : Nat) {p : Patch μ α} (hi : out[i]? = some p) :
    p.Valid path :=
  validate_sound trans baseSound code empty_good h i p hi

#print axioms evalSeq_sound
#print axioms validate_sound
#print axioms checked_node
end BB6.PrefixPatch
