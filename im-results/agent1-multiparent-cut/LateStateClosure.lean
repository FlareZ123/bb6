import Frontier

namespace BB6.Agent9LateStateClosure
open BB6Coverage

def knownPrefix (p : PartialMachine) : Nat → Option Config
  | 0 => some blank
  | n+1 => (knownPrefix p n).bind fun c =>
      (p (readSlot c)).bind fun t => t.map (applyMove c)

theorem prefix_sound (p : PartialMachine) (m : Machine) (hm : compatible p m)
    (n : Nat) (c : Config) (h : knownPrefix p n = some c) : run m n blank = some c := by
  induction n generalizing c with
  | zero => exact h
  | succ n ih =>
    cases hp : knownPrefix p n with
    | none => simp [knownPrefix, hp] at h
    | some d =>
      cases ht : p (readSlot d) with
      | none => simp [knownPrefix, hp, ht] at h
      | some t =>
        have he := hm (readSlot d) t ht
        simpa [knownPrefix, hp, ht, run, ih d hp, rawStep, he] using h

def closedRows (p : PartialMachine) (mask : Nat) : Bool :=
  (List.finRange 6).all fun q =>
    if mask.testBit q.val then [false,true].all fun b =>
      match p (q,b) with
      | some (some mv) => mask.testBit mv.next.val
      | _ => false
    else true

def check (p : PartialMachine) (n mask : Nat) : Bool :=
  match knownPrefix p n with
  | none => false
  | some c => mask.testBit c.state.val && closedRows p mask

/-- An ordinary finite blank prefix into a forward-closed state set
    proves nonhalting for all compatible completions. -/
theorem sound (p : PartialMachine) (n mask : Nat) (h : check p n mask = true) :
    ∀ m, compatible p m → NeverHalts m := by
  cases he : knownPrefix p n with
  | none => simp [check, he] at h
  | some c =>
    have hc : mask.testBit c.state.val = true ∧ closedRows p mask = true := by
      simpa only [check, he, Bool.and_eq_true] using h
    intro m hm
    have hr := prefix_sound p m hm n c he
    have stepClosed : ∀ c : Config, mask.testBit c.state.val = true →
        ∃ d, rawStep m c = some d ∧ mask.testBit d.state.val = true := by
      intro c hq
      have rows := hc.2
      unfold closedRows at rows
      have hh := List.all_eq_true.mp rows c.state (List.mem_finRange c.state)
      simp only [hq, ite_true] at hh
      have hb : c.tape c.head ∈ [false,true] := by cases c.tape c.head <;> simp
      have hrow := List.all_eq_true.mp hh (c.tape c.head) hb
      cases ht : p (readSlot c) with
      | none => simp [ht] at hrow
      | some v =>
        cases v with
        | none => simp [ht] at hrow
        | some mv =>
          have hmv := hm (readSlot c) (some mv) ht
          exact ⟨applyMove c mv, by simp [rawStep, hmv], by
            change mask.testBit mv.next.val = true
            simpa only [ht] using hrow⟩
    have live : ∀ k, ∃ d, run m (n+k) blank = some d ∧ mask.testBit d.state.val = true := by
      intro k
      induction k with
      | zero => exact ⟨c,hr,hc.1⟩
      | succ k ih =>
        obtain ⟨d,hd,hmemb⟩ := ih
        obtain ⟨e,hs,he⟩ := stepClosed d hmemb
        exact ⟨e, by simp [run, hd, hs], he⟩
    intro k
    cases hk : run m k blank with
    | some d => rfl
    | none =>
      obtain ⟨d, hd, _⟩ := live k
      have hn := run_none_add m blank k n hk
      rw [Nat.add_comm] at hn
      rw [hn] at hd
      contradiction

#print axioms sound
end BB6.Agent9LateStateClosure
