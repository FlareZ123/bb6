import H369Separator

namespace H369Separator
open Mode

/-- Extend two known near-head prefixes with untouched far tails. -/
def frame (s : State) (L U : List Nat) : State := ⟨s.q,s.l++L,s.u++U⟩

/-- A suffix may be arbitrary unless this rule tests the corresponding end.
    On an invariant prefix in A the right word must be empty. -/
def Ready (s : State) (L U : List Nat) : Prop :=
  match s.q with
  | A => U = []
  | B | D => s.l = [] → L = []
  | C => (s.u = [] ∨ s.u = [0]) → U = []
  | E => s.u = [] → U = []
  | F => (s.u = [] ∨ s.u = [2]) → U = []

theorem next_frame (s t : State) (k : Nat) (L U : List Nat)
    (hs : Inv s) (hr : Ready s L U) (hn : next s = some (k,t)) :
    next (frame s L U) = some (k,frame t L U) := by
  rcases s with ⟨q,l,u⟩
  rcases hs with ⟨ha,hl⟩
  cases q
  · have hu : u = [] := ha rfl
    subst u
    have hU : U = [] := hr
    subst U
    simp [next] at hn
    rcases hn with ⟨rfl,rfl⟩
    rfl
  all_goals
    simp only [next] at hn
    repeat' first | split at hn | (simp at hn; done)
    all_goals
      simp only [Option.some.injEq, Prod.mk.injEq] at hn
      rcases hn with ⟨rfl,rfl⟩
      simp_all [Ready,frame,next,allowed]

/-- Composition certificates preserve the exact ordinary clock. -/
inductive Path : Nat → State → State → Prop where
  | nil (s) : Path 0 s s
  | cons {s t v k n} : next s = some (k,t) → Path n t v → Path (k+n) s v

theorem path_append {s t v : State} {n m : Nat} (h : Path n s t) (g : Path m t v) : Path (n+m) s v := by
  induction h with
  | nil => simpa using g
  | @cons s t w k n h _ ih =>
    rw [Nat.add_assoc]
    exact .cons h (ih g)

theorem path_sound {s t : State} {n : Nat} (hi : Inv s) (h : Path n s t) :
    Inv t ∧ run n (decode s) = some (decode t) := by
  induction h with
  | nil => exact ⟨hi,rfl⟩
  | @cons s t v k n h _ ih =>
    have hp := next_sound s t k hi h
    have hh := ih (inv_step s t k hi h)
    refine ⟨hh.1,?_⟩
    rw [run_add,hp.2]
    exact hh.2

/-- A reusable proof object for a cached block, parameterized by both tails.
    Closed sides require the corresponding tail to be empty. -/
def Block (ol ou : Bool) (s t : State) (n : Nat) : Prop :=
  ∀ L U, (ol = false → L = []) → (ou = false → U = []) →
    Path n (frame s L U) (frame t L U)

theorem block_one {ol ou : Bool} {s t : State} {n : Nat}
    (hs : Inv s) (hn : next s = some (n,t))
    (hr : ∀ L U, (ol = false → L = []) → (ou = false → U = []) → Ready s L U) :
    Block ol ou s t n := by
  intro L U hL hU
  have h := next_frame s t n L U hs (hr L U hL hU) hn
  simpa using Path.cons h (Path.nil (frame t L U))

theorem block_append {ol ou : Bool} {s t v : State} {n m : Nat}
    (h : Block ol ou s t n) (g : Block ol ou t v m) : Block ol ou s v (n+m) := by
  intro L U hL hU
  exact path_append (h L U hL hU) (g L U hL hU)

theorem block_specialize {ol ou : Bool} {s t : State} {n : Nat}
    (h : Block ol ou s t n) (l u : List Nat)
    (hl : ol = false → l = []) (hu : ou = false → u = []) :
    Path n (frame s l u) (frame t l u) := h l u hl hu

/-- A larger frame can reuse a smaller block, provided it respects closed ends. -/
theorem block_extend {ol ou pl pu : Bool} {s t : State} {n : Nat}
    (h : Block ol ou s t n) (l u : List Nat)
    (hl : ol = false → l = [] ∧ pl = false)
    (hu : ou = false → u = [] ∧ pu = false) :
    Block pl pu (frame s l u) (frame t l u) n := by
  intro L U hL hU
  have hleft : ol = false → l++L = [] := by
    intro e
    obtain ⟨h1,h2⟩ := hl e
    simp [h1,hL h2]
  have hright : ou = false → u++U = [] := by
    intro e
    obtain ⟨h1,h2⟩ := hu e
    simp [h1,hU h2]
  simpa [frame,List.append_assoc] using h (l++L) (u++U) hleft hright

/-- A4T returns to A100T in exactly 13 ordinary instructions. -/
theorem A4_return (T : List Nat) : Path 13 ⟨A,4::T,[]⟩ ⟨A,1::0::0::T,[]⟩ := by
  exact Path.cons (s := ⟨A,4::T,[]⟩) (k := 3) (t := ⟨D,4::T,[1]⟩) rfl
    (Path.cons (k := 5) (t := ⟨C,0::0::T,[1]⟩) rfl
      (Path.cons (k := 4) (t := ⟨E,0::0::T,[]⟩) rfl
        (Path.cons (k := 1) rfl (Path.nil _))))

def pairs (x y : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => x::y::pairs x y n

theorem pairs_append (x y n : Nat) : pairs x y n ++ [x,y] = x::y::pairs x y n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pairs,ih]

/-- The scan transfers each 10 left pair into 12 on the right, with cost five.
    It is universally quantified over both untouched suffixes. -/
theorem pair_scan (n : Nat) (L U : List Nat) :
    Path (5*n) ⟨D,pairs 1 0 n ++ L,U⟩ ⟨D,L,pairs 1 2 n ++ U⟩ := by
  induction n generalizing U with
  | zero => exact Path.nil _
  | succ n ih =>
    have h : Path 5 ⟨D,1::0::(pairs 1 0 n++L),U⟩ ⟨D,pairs 1 0 n++L,1::2::U⟩ :=
      Path.cons (k := 3) (t := ⟨D,0::(pairs 1 0 n++L),2::U⟩) rfl
        (Path.cons (k := 2) rfl (Path.nil _))
    have H := path_append h (ih (1::2::U))
    rw [Nat.mul_succ,Nat.add_comm (5*n) 5]
    have he : pairs 1 2 n ++ (1::2::U) = pairs 1 2 (n+1) ++ U := by
      change pairs 1 2 n ++ ([1,2]++U) = _
      rw [← List.append_assoc,pairs_append]
      rfl
    rw [he] at H
    exact H

/-- The long branch's initial sweep is now exact for every counter length. -/
theorem A100_sweep (n : Nat) (T : List Nat) :
    Path (10+5*n) ⟨A,1::0::0::(pairs 1 0 n++T),[]⟩ ⟨D,T,pairs 1 2 n++[1,1,2,1]⟩ := by
  have h : Path 10 ⟨A,1::0::0::(pairs 1 0 n++T),[]⟩ ⟨D,pairs 1 0 n++T,[1,1,2,1]⟩ :=
    Path.cons (k := 3) (t := ⟨D,1::0::0::(pairs 1 0 n++T),[1]⟩) rfl
      (Path.cons (k := 3) (t := ⟨D,0::0::(pairs 1 0 n++T),[2,1]⟩) rfl
        (Path.cons (k := 2) (t := ⟨D,0::(pairs 1 0 n++T),[1,2,1]⟩) rfl
          (Path.cons (k := 2) rfl (Path.nil _))))
  exact path_append h (pair_scan n T [1,1,2,1])

/-- Finite macro evaluator, returning the ordinary (not macro) clock. -/
def evalMacro : Nat → State → Option (Nat × State)
  | 0,s => some (0,s)
  | n+1,s => do
    let (k,t) ← next s
    let (j,v) ← evalMacro n t
    return (k+j,v)

theorem evalMacro_sound (n : Nat) (s t : State) (k : Nat)
    (h : evalMacro n s = some (k,t)) : Path k s t := by
  induction n generalizing s t k with
  | zero =>
    simp [evalMacro] at h
    rcases h with ⟨rfl,rfl⟩
    exact Path.nil _
  | succ n ih =>
    simp only [evalMacro] at h
    cases e : next s with
    | none => simp [e] at h
    | some x =>
      obtain ⟨j,v⟩ := x
      simp only [e,Option.bind_some] at h
      cases e' : evalMacro n v with
      | none => simp [e'] at h
      | some y =>
        obtain ⟨a,b⟩ := y
        simp [e'] at h
        rcases h with ⟨rfl,rfl⟩
        exact Path.cons e (ih v b a e')

theorem path_halt {s t : State} {n : Nat} (h : Path n s t) (ht : next t = none) : MacroHalt n s := by
  induction h with
  | nil => exact .stop ht
  | cons h _ ih => exact .step h (ih ht)

/-- Counterexample to replacing the authentic orbit by all five-symbol A words.
    Not claimed reachable from blank. -/
def alphabetBad : State := ⟨A,[1,5,4,0,1,4],[]⟩
def alphabetBadEnd : State := ⟨F,[1,4,0,1,4,4,0,0],[0,1]⟩

theorem alphabet_bad_inv : Inv alphabetBad := by simp [alphabetBad,Inv,allowed]
theorem alphabet_bad_halt : RawHalt 275 (decode alphabetBad) := by
  apply macroHalt_sound alphabet_bad_inv
  apply path_halt (t := alphabetBadEnd)
  · exact evalMacro_sound 90 alphabetBad alphabetBadEnd 275 (by decide +kernel)
  · rfl

#print axioms alphabet_bad_halt
#print axioms A100_sweep
#print axioms next_frame
#print axioms path_sound
#print axioms block_extend
end H369Separator
