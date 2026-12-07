import Raw134LdLateCovers
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6Coverage.Agent1Raw134LfLate
open BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper BB6.Agent13BlankDelay
open BB6Coverage.Agent1Raw134LdLate

/-- Literal LF sibling of the shared LD trace machine, allowing either
    C1 or E1 to be unassigned. -/
def lfTable (a : Move) (c : Option Move) (d : Move) (e : Option Move) (f : Move) : PartialMachine
  | (0,false) => some (some ⟨true,true,1⟩)
  | (0,true) => some (some a)
  | (1,false) => some (some ⟨true,true,2⟩)
  | (1,true) => some (some ⟨false,false,1⟩)
  | (2,false) => some (some ⟨false,true,3⟩)
  | (2,true) => c.map some
  | (3,false) => some (some ⟨true,true,4⟩)
  | (3,true) => some (some d)
  | (4,false) => some (some ⟨false,true,5⟩)
  | (4,true) => e.map some
  | (5,false) => some (some ⟨true,false,5⟩)
  | (5,true) => some (some f)
  | _ => none

theorem sweepLF (a : Move) (c : Option Move) (d : Move) (e : Option Move) (f : Move)
    (n : Nat) (U R : List Bool) :
    run0 (lfTable a c d e f) (n+2) ⟨1,true::(rep [true] n ++ false::U),R⟩ =
      some (cfg ⟨true::U,rep [false] n ++ R⟩) := by
  have h := sweepL (lfTable a c d e f) 1 [true] [] [true] [false] 1
    (by intro L R; rfl) n (false::U) R
  have h' : run0 (lfTable a c d e f) n ⟨1,true::(rep [true] n ++ false::U),R⟩ =
      some ⟨1,true::false::U,rep [false] n ++ R⟩ := by simpa using h
  have g : run0 (lfTable a c d e f) 2 ⟨1,true::false::U,rep [false] n ++ R⟩ =
      some (cfg ⟨true::U,rep [false] n ++ R⟩) := rfl
  exact join0 h' g

/-- The already kernel-checked LD section chain is independent of the
    implementation of the local B/Z/F detours. Replay it in the LF sibling. -/
theorem queryLF (a d : Move) (e : Option Move) (f : Move) (b z h : Nat)
    (kit : Kit (lfTable a none d e f) b z h) :
    run0 (lfTable a none d e f) (2+ticks ⟨92900,97,6450,6652⟩ b z h+(6+h))
      (project padded) = some terminal := by
  have h1 : run0 (lfTable a none d e f) 2 (project padded) = some (cfg s0) := rfl
  have h2 := chain_sound kit c132
  have h3 := kit.gate finalL finalR
  rw [← final_shape] at h3
  exact join0 (join0 h1 h2) h3

theorem assigned_otherC (a d e f : Move) :
    ∀ s, s ≠ (terminal.q,terminal.l.headD false) →
      ∃ mv, lfTable a none d (some e) f s = some (some mv) := by
  rintro ⟨i,b⟩ hs
  have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases hi with h|h|h|h|h|h <;> subst i <;> cases b <;>
    first | exact ⟨_,rfl⟩ | exact False.elim (hs rfl)

theorem assigned_otherE (a c d f : Move) :
    ∀ s : Slot, s ≠ (4,true) → ∃ mv, lfTable a (some c) d none f s = some (some mv) := by
  rintro ⟨i,b⟩ hs
  have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases hi with h|h|h|h|h|h <;> subst i <;> cases b <;>
    first | exact ⟨_,rfl⟩ | exact False.elim (hs rfl)

/-- Extension only of already assigned ordinary transitions. This lets a
    later queried row be filled without replaying the long primitive prefix. -/
theorem run0_extend {p p' : PartialMachine}
    (he : ∀ s mv, p s = some (some mv) → p' s = some (some mv))
    {n : Nat} {z t : Z0} (h : run0 p n z = some t) : run0 p' n z = some t := by
  induction n generalizing z with
  | zero => exact h
  | succ n ih =>
    cases hs : p (z.q,z.l.headD false) with
    | none =>
      rw [run0,step0,hs] at h
      contradiction
    | some op =>
      cases op with
      | none =>
        rw [run0,step0,hs] at h
        contradiction
      | some mv =>
        rw [run0,step0,hs] at h
        change run0 p n (move0 mv z) = some t at h
        have hs' := he _ _ hs
        rw [run0,step0,hs']
        exact ih h

theorem c1_extend (a c d f : Move) (e : Option Move) :
    ∀ s mv, lfTable a none d e f s = some (some mv) →
      lfTable a (some c) d e f s = some (some mv) := by
  rintro ⟨i,b⟩ mv h
  have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases hi with hq|hq|hq|hq|hq|hq <;> subst i <;> cases b <;>
    first | exact h | simp [lfTable] at h

theorem weighted_of_last {p : PartialMachine} {n : Nat} {z : Z0}
    (hr : run0 p n (project padded) = some z)
    (hrest : ∀ s, s ≠ (z.q,z.l.headD false) → ∃ mv, p s = some (some mv))
    (hf : p initialSlot = some (some ⟨true,true,1⟩))
    (hslack : n+6 ≤ 1000000) (m : Machine) (hm : compatible p m) :
    WeightedBound 1000000 m := by
  intro k d' hk hd
  have he := halter_exact p n z hr hrest m hm k hk
  obtain ⟨s,hp⟩ := (mem_delays_iff (firstOne_terminal p hf m hm)).mp hd
  have h5 := terminal_delay_le_five hp
  omega

namespace Parent0
def p : PartialMachine := lfTable ⟨true,false,0⟩ none ⟨true,false,0⟩ none ⟨true,true,0⟩
theorem kit : Kit p 4 10 0 := by
  constructor
  · intro L V; rfl
  · intro L V; rfl
  · exact sweepLF ⟨true,false,0⟩ none ⟨true,false,0⟩ none ⟨true,true,0⟩
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
theorem query : run0 p 157796 (project padded) = some terminal :=
  queryLF ⟨true,false,0⟩ ⟨true,false,0⟩ none ⟨true,true,0⟩ 4 10 0 kit
#print axioms query
end Parent0

namespace Parent1
def p : PartialMachine := lfTable ⟨true,false,0⟩ none ⟨true,false,4⟩ none ⟨true,true,0⟩
theorem kit : Kit p 8 10 0 := by
  constructor
  · intro L V; rfl
  · intro L V; rfl
  · exact sweepLF ⟨true,false,0⟩ none ⟨true,false,4⟩ none ⟨true,true,0⟩
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
theorem query : run0 p 158184 (project padded) = some terminal :=
  queryLF ⟨true,false,0⟩ ⟨true,false,4⟩ none ⟨true,true,0⟩ 8 10 0 kit
#print axioms query
end Parent1

namespace Parent2
def p : PartialMachine := lfTable ⟨true,false,0⟩ none ⟨true,true,0⟩ none ⟨true,false,2⟩
theorem kit : Kit p 6 12 2 := by
  constructor
  · intro L V; rfl
  · intro L V; rfl
  · exact sweepLF ⟨true,false,0⟩ none ⟨true,true,0⟩ none ⟨true,false,2⟩
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
theorem query : run0 p 184196 (project padded) = some terminal :=
  queryLF ⟨true,false,0⟩ ⟨true,true,0⟩ none ⟨true,false,2⟩ 6 12 2 kit
#print axioms query
end Parent2

namespace Parent3
def p : PartialMachine := lfTable ⟨true,false,0⟩ none ⟨true,true,0⟩ none ⟨true,true,0⟩
theorem kit : Kit p 6 10 0 := by
  constructor
  · intro L V; rfl
  · intro L V; rfl
  · exact sweepLF ⟨true,false,0⟩ none ⟨true,true,0⟩ none ⟨true,true,0⟩
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
theorem query : run0 p 157990 (project padded) = some terminal :=
  queryLF ⟨true,false,0⟩ ⟨true,true,0⟩ none ⟨true,true,0⟩ 6 10 0 kit
#print axioms query
end Parent3

namespace Parent4
def p : PartialMachine := lfTable ⟨true,false,3⟩ none ⟨true,false,0⟩ none ⟨true,true,0⟩
theorem kit : Kit p 4 10 0 := by
  constructor
  · intro L V; rfl
  · intro L V; rfl
  · exact sweepLF ⟨true,false,3⟩ none ⟨true,false,0⟩ none ⟨true,true,0⟩
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
theorem query : run0 p 157796 (project padded) = some terminal :=
  queryLF ⟨true,false,3⟩ ⟨true,false,0⟩ none ⟨true,true,0⟩ 4 10 0 kit
#print axioms query
end Parent4

end BB6Coverage.Agent1Raw134LfLate
