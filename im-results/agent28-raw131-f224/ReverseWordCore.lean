import Std

namespace BB6.Agent28ReverseWord

/-- A transducer whose recursive rules prepend finite input/output words
    and whose base rules either preserve an arbitrary common suffix or
    replace one exact finite input. -/
structure Rule where
  child : Bool
  parent : Bool
  input : List Bool
  output : List Bool

structure Terminal where
  mode : Bool
  input : List Bool
  output : List Bool
  copyTail : Bool

inductive Rewrite (rules : List Rule) (terminals : List Terminal) : Bool → List Bool → List Bool → Prop
  | terminalCopy (t : Terminal) (ht : t ∈ terminals) (hc : t.copyTail = true) (tail : List Bool) :
      Rewrite rules terminals t.mode (t.input ++ tail) (t.output ++ tail)
  | terminalExact (t : Terminal) (ht : t ∈ terminals) (hc : t.copyTail = false) :
      Rewrite rules terminals t.mode t.input t.output
  | prepend (r : Rule) (hr : r ∈ rules) {u v : List Bool} :
      Rewrite rules terminals r.child u v →
      Rewrite rules terminals r.parent (r.input ++ u) (r.output ++ v)

/-- Bad words are formed by a distinguished forbidden prefix, arbitrary
    common suffix, and any sequence of designated scan-token prefixes. -/
inductive Bad (tokens : List (List Bool)) (stop : List Bool) : List Bool → Prop
  | base (tail : List Bool) : Bad tokens stop (stop ++ tail)
  | prepend (token : List Bool) (ht : token ∈ tokens) {u : List Bool} :
      Bad tokens stop u → Bad tokens stop (token ++ u)

structure DFA (k : Nat) where
  start : Fin k
  delta : Fin k → Bool → Fin k
  accept : Fin k → Bool

def DFA.push (d : DFA k) (w : List Bool) (q : Fin k) : Fin k :=
  w.foldr (fun b t => d.delta t b) q

def DFA.read (d : DFA k) (w : List Bool) : Fin k := d.push w d.start

theorem DFA.push_append (d : DFA k) (u v : List Bool) (q : Fin k) :
    d.push (u ++ v) q = d.push u (d.push v q) := by
  simp [DFA.push,List.foldr_append]

structure Certificate {k : Nat} (d : DFA k)
    (rules : List Rule) (terminals : List Terminal)
    (tokens : List (List Bool)) (stop seed : List Bool) where
  pairs : Bool → Fin k → Fin k → Bool
  bad : Fin k → Bool
  seedAccepted : d.accept (d.read seed) = true
  terminalCopy : ∀ t, t ∈ terminals → t.copyTail = true → ∀ q,
    pairs t.mode (d.push t.input q) (d.push t.output q) = true
  terminalExact : ∀ t, t ∈ terminals → t.copyTail = false →
    pairs t.mode (d.read t.input) (d.read t.output) = true
  prepend : ∀ r, r ∈ rules → ∀ x y, pairs r.child x y = true →
    pairs r.parent (d.push r.input x) (d.push r.output y) = true
  badBase : ∀ q, bad (d.push stop q) = true
  badPrepend : ∀ t, t ∈ tokens → ∀ q, bad q = true → bad (d.push t q) = true
  badRejected : ∀ q, bad q = true → d.accept q = false
  closed : ∀ g x y, pairs g x y = true → d.accept x = true → d.accept y = true

namespace Certificate

variable {d : DFA k} {rules : List Rule} {terminals : List Terminal}
  {tokens : List (List Bool)} {stop seed : List Bool}
  (c : Certificate d rules terminals tokens stop seed)

theorem pair_sound {g u v} (h : Rewrite rules terminals g u v) :
    c.pairs g (d.read u) (d.read v) = true := by
  induction h with
  | terminalCopy t ht hc tail =>
    simp only [DFA.read,DFA.push_append]
    exact c.terminalCopy t ht hc (d.read tail)
  | terminalExact t ht hc => exact c.terminalExact t ht hc
  | prepend r hr h ih =>
    simp only [DFA.read,DFA.push_append]
    exact c.prepend r hr _ _ ih

theorem bad_sound {u} (h : Bad tokens stop u) : c.bad (d.read u) = true := by
  induction h with
  | base tail =>
    simp only [DFA.read,DFA.push_append]
    exact c.badBase (d.read tail)
  | prepend t ht h ih =>
    simp only [DFA.read,DFA.push_append]
    exact c.badPrepend t ht _ ih

theorem safe (c : Certificate d rules terminals tokens stop seed) {u} (hu : d.accept (d.read u) = true) : ¬ Bad tokens stop u := by
  intro hb
  have he := c.badRejected _ (c.bad_sound hb)
  rw [hu] at he
  contradiction

theorem step (c : Certificate d rules terminals tokens stop seed) {g u v} (h : Rewrite rules terminals g u v)
    (hu : d.accept (d.read u) = true) : d.accept (d.read v) = true :=
  c.closed g _ _ (c.pair_sound h) hu

end Certificate

/-- Once a transition table is fixed, acceptance is dispensable during
    search: the seed's graph-reachable set is the least closed set. -/
inductive Closure {k : Nat} (p : Bool → Fin k → Fin k → Bool) (s : Fin k) : Fin k → Prop
  | seed : Closure p s s
  | next {g x y} : Closure p s x → p g x y = true → Closure p s y

theorem closure_least {k : Nat} {p : Bool → Fin k → Fin k → Bool} {s : Fin k}
    (A : Fin k → Prop) (seed : A s) (step : ∀ g x y, A x → p g x y = true → A y)
    {q : Fin k} (h : Closure p s q) : A q := by
  induction h with
  | seed => exact seed
  | next _ hp ih => exact step _ _ _ ih hp

theorem acceptance_iff_no_conflict {k : Nat} (p : Bool → Fin k → Fin k → Bool)
    (s : Fin k) (bad : Fin k → Bool) :
    (∃ A : Fin k → Prop, A s ∧ (∀ g x y, A x → p g x y = true → A y) ∧
      (∀ x, bad x = true → ¬ A x)) ↔ (∀ q, Closure p s q → bad q = false) := by
  constructor
  · rintro ⟨A,hs,hstep,hbad⟩ q hq
    cases hb : bad q with
    | false => rfl
    | true => exact False.elim (hbad q hb (closure_least A hs hstep hq))
  · intro h
    refine ⟨Closure p s, .seed, fun g x y hx he => .next hx he, ?_⟩
    intro q hb hq
    rw [h q hq] at hb
    contradiction

#print axioms Certificate.pair_sound
#print axioms Certificate.bad_sound
#print axioms Certificate.safe
#print axioms Certificate.step
#print axioms acceptance_iff_no_conflict
end BB6.Agent28ReverseWord
