import PrefixPatchDag

namespace BB6.PrefixPatch
variable {μ α : Type} [DecidableEq μ] [DecidableEq α]

/-- Apply an accepted patch to a concrete stack; closed ends are exact. -/
def StackPatch.applyTo (p : StackPatch α) (w : List α) : Option (List α) := do
  let tail ← strip p.input w
  if p.closed && !tail.isEmpty then none else some (p.output++tail)

theorem StackPatch.applyTo_sound {p : StackPatch α} {w v : List α}
    (h : p.applyTo w = some v) : ∃ t, p.Allows t ∧ w = p.input++t ∧ v = p.output++t := by
  unfold StackPatch.applyTo at h
  cases hs : strip p.input w with
  | none => simp [hs] at h
  | some t =>
    simp only [hs] at h
    change (if (p.closed && !t.isEmpty) = true then none else some (p.output++t)) = some v at h
    split at h
    · contradiction
    next hc =>
      refine ⟨t,?_,strip_sound hs,?_⟩
      · intro hp
        simpa [hp] using hc
      · exact (Option.some.inj h).symm

def Patch.applyTo (p : Patch μ α) (c : Config μ α) : Option (Config μ α) :=
  if c.mode = p.src then do
    let l ← p.left.applyTo c.left
    let u ← p.right.applyTo c.right
    return ⟨p.dst,l,u⟩
  else none

theorem Patch.applyTo_sound {path : Nat → Config μ α → Config μ α → Prop}
    {p : Patch μ α} {c d : Config μ α} (hp : p.Valid path)
    (h : p.applyTo c = some d) : path p.cost c d := by
  unfold Patch.applyTo at h
  split at h
  next hm =>
    cases hl : p.left.applyTo c.left with
    | none => simp [hl] at h
    | some l =>
      cases hu : p.right.applyTo c.right with
      | none => simp [hl,hu] at h
      | some u =>
        simp [hl,hu] at h
        subst d
        obtain ⟨tl,al,el,ol⟩ := StackPatch.applyTo_sound hl
        obtain ⟨tu,au,eu,ou⟩ := StackPatch.applyTo_sound hu
        have hc : c = ⟨p.src,p.left.input++tl,p.right.input++tu⟩ := by
          cases c
          simp_all
        rw [hc,ol,ou]
        exact hp tl tu al au
  · contradiction

/-- Replay root applications without trusting reported clocks or endpoints. -/
def replay (bank : Array (Patch μ α)) : List Nat → Config μ α → Option (Nat × Config μ α)
  | [], c => some (0,c)
  | i::is, c => do
    let p ← bank[i]?
    let d ← p.applyTo c
    let (n,e) ← replay bank is d
    return (p.cost+n,e)

theorem replay_sound {path : Nat → Config μ α → Config μ α → Prop}
    (trans : ∀ {a b s t v}, path a s t → path b t v → path (a+b) s v)
    (refl : ∀ c, path 0 c c)
    {bank : Array (Patch μ α)} (hg : Good path bank)
    (is : List Nat) {c d : Config μ α} {n : Nat}
    (h : replay bank is c = some (n,d)) : path n c d := by
  induction is generalizing c n d with
  | nil =>
    simp [replay] at h
    rcases h with ⟨rfl,rfl⟩
    exact refl _
  | cons i is ih =>
    simp only [replay] at h
    cases hi : bank[i]? with
    | none => simp [hi] at h
    | some p =>
      cases ha : p.applyTo c with
      | none => simp [hi,ha] at h
      | some t =>
        cases hr : replay bank is t with
        | none => simp [hi,ha,hr] at h
        | some x =>
          obtain ⟨k,v⟩ := x
          simp [hi,ha,hr] at h
          rcases h with ⟨rfl,rfl⟩
          exact trans (Patch.applyTo_sound (hg i p hi) ha) (ih hr)

theorem checked_replay {path : Nat → Config μ α → Config μ α → Prop}
    (trans : ∀ {a b s t v}, path a s t → path b t v → path (a+b) s v)
    (refl : ∀ c, path 0 c c)
    {baseCheck : Nat → Patch μ α → Bool}
    (baseSound : ∀ n p, baseCheck n p = true → p.Valid path)
    (code : List (Instr μ α)) {out : Array (Patch μ α)}
    (h : validate baseCheck #[] code = some out)
    (roots : List Nat) {s t : Config μ α} {n : Nat}
    (hr : replay out roots s = some (n,t)) : path n s t :=
  replay_sound trans refl (validate_sound trans baseSound code empty_good h) roots hr

#print axioms StackPatch.applyTo_sound
#print axioms Patch.applyTo_sound
#print axioms replay_sound
#print axioms checked_replay
end BB6.PrefixPatch
