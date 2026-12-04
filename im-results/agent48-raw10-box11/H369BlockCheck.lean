import H369Frames

namespace H369Separator
open Mode

/-- The Boolean guard for a cache key with independently open/closed tails. -/
def readyOpen (ol ou : Bool) (s : State) : Bool :=
  match s.q with
  | A => !ou
  | B | D => !ol || !s.l.isEmpty
  | C => !ou || (!s.u.isEmpty && s.u != [0])
  | E => !ou || !s.u.isEmpty
  | F => !ou || (!s.u.isEmpty && s.u != [2])

theorem readyOpen_sound {ol ou : Bool} {s : State} (h : readyOpen ol ou s = true) :
    ∀ L U, (ol = false → L = []) → (ou = false → U = []) → Ready s L U := by
  intro L U hL hU
  rcases s with ⟨q,l,u⟩
  cases q <;> cases ol <;> cases ou <;> simp_all [readyOpen,Ready]

/-- Kernel-evaluable base cache checker. Refuses to inspect an opaque tail. -/
def evalFrame (ol ou : Bool) : Nat → State → Option (Nat × State)
  | 0,s => some (0,s)
  | n+1,s => do
    if !readyOpen ol ou s then none else
      let (k,t) ← next s
      let (j,v) ← evalFrame ol ou n t
      return (k+j,v)

theorem evalFrame_sound {ol ou : Bool} (n : Nat) (s t : State) (k : Nat)
    (hi : Inv s) (h : evalFrame ol ou n s = some (k,t)) : Block ol ou s t k := by
  induction n generalizing s t k with
  | zero =>
    simp [evalFrame] at h
    rcases h with ⟨rfl,rfl⟩
    intro L U _ _
    exact Path.nil _
  | succ n ih =>
    simp only [evalFrame] at h
    cases e : readyOpen ol ou s with
    | false => simp [e] at h
    | true =>
      simp only [e,Bool.not_true,Bool.false_eq_true,ite_false] at h
      cases e' : next s with
      | none => simp [e'] at h
      | some x =>
        obtain ⟨j,v⟩ := x
        simp only [e',Option.bind_some] at h
        cases e'' : evalFrame ol ou n v with
        | none => simp [e''] at h
        | some y =>
          obtain ⟨a,b⟩ := y
          simp [e''] at h
          rcases h with ⟨rfl,rfl⟩
          exact block_append (block_one hi e' (readyOpen_sound e))
            (ih v b a (inv_step s v j hi e') e'')

/-- Example: exact reusable 10 -> 12 transfer; both suffixes arbitrary. -/
theorem checked_pair : Block true true ⟨D,[1,0],[]⟩ ⟨D,[],[1,2]⟩ 5 :=
  evalFrame_sound 2 _ _ _ (by simp [Inv,allowed]) (by decide +kernel)

/-- The checker rejects an attempted third move through the open left end. -/
theorem blocked_pair : evalFrame true true 3 ⟨D,[1,0],[]⟩ = none := by decide +kernel

#print axioms evalFrame_sound
#print axioms checked_pair
end H369Separator
