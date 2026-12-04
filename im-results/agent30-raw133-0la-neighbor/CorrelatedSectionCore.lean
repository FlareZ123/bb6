import Std

/-! A finite certificate for a correlated section language.
The proof checks a prefix-context invariant, a suffix language-inclusion
relation, and a suffix dead-state set, once for the whole DFA.  A finite
set of local rewrites can then be checked without repeating product
reachability for each rule. This module is independent of TM semantics. -/
set_option linter.constructorNameAsVariable false

namespace BB6.CorrelatedSection

inductive Sym where
  | zero | one | a | b | stop
  deriving DecidableEq, Repr, Inhabited

def bit : Bool → Sym
  | false => .zero
  | true => .one

structure DFA (n : Nat) where
  start : Fin n
  next : Fin n → Sym → Fin n
  accept : Fin n → Bool

def run {n : Nat} (d : DFA n) (q : Fin n) : List Sym → Fin n
  | [] => q
  | a :: w => run d (d.next q a) w

theorem run_append {n : Nat} (d : DFA n) (q : Fin n) (u v : List Sym) :
    run d q (u ++ v) = run d (run d q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih => exact ih (d.next q a)

def bits (w : List Bool) : List Sym := w.map bit

def accepts {n : Nat} (d : DFA n) (w : List Sym) : Bool :=
  d.accept (run d d.start w)

structure Cert (n : Nat) where
  pre : Fin n → Bool
  dead : Fin n → Bool
  good : Fin n → Fin n → Bool

def both (f : Bool → Bool) : Bool := f false && f true

theorem both_true {f : Bool → Bool} (h : both f = true) (b : Bool) :
    f b = true := by
  cases b
  · exact (Bool.and_eq_true_iff.mp h).1
  · exact (Bool.and_eq_true_iff.mp h).2

def terminal {n : Nat} (d : DFA n) (q : Fin n) : Bool :=
  d.accept (d.next q .stop)

def preOK {n : Nat} (d : DFA n) (c : Cert n) : Bool :=
  c.pre d.start && (List.finRange n).all (fun q =>
    !c.pre q || both (fun b => c.pre (d.next q (bit b))))

def deadOK {n : Nat} (d : DFA n) (c : Cert n) : Bool :=
  (List.finRange n).all (fun q =>
    !c.dead q || (!terminal d q && both (fun b => c.dead (d.next q (bit b)))))

def goodOK {n : Nat} (d : DFA n) (c : Cert n) : Bool :=
  (List.finRange n).all (fun q => (List.finRange n).all (fun r =>
    !c.good q r ||
      ((!terminal d q || terminal d r) &&
       both (fun b => c.good (d.next q (bit b)) (d.next r (bit b))))))

theorem pre_run {n : Nat} (d : DFA n) (c : Cert n)
    (h : preOK d c = true) (w : List Bool) :
    c.pre (run d d.start (bits w)) = true := by
  have hh := Bool.and_eq_true_iff.mp h
  have aux : ∀ q : Fin n, c.pre q = true →
      ∀ w : List Bool, c.pre (run d q (bits w)) = true := by
    intro q hq w
    induction w generalizing q with
    | nil => exact hq
    | cons b w ih =>
      have hrow := List.all_eq_true.mp hh.2 q (List.mem_finRange q)
      have hnext : both (fun b => c.pre (d.next q (bit b))) = true := by
        simpa [hq] using hrow
      exact ih _ (both_true hnext b)
  exact aux _ hh.1 w

theorem dead_sound {n : Nat} (d : DFA n) (c : Cert n)
    (h : deadOK d c = true) (q : Fin n) (hq : c.dead q = true)
    (w : List Bool) : terminal d (run d q (bits w)) = false := by
  have local_step : ∀ q : Fin n, c.dead q = true →
      (!terminal d q && both (fun b => c.dead (d.next q (bit b)))) = true := by
    intro q hq
    have hrow := List.all_eq_true.mp h q (List.mem_finRange q)
    simpa [hq] using hrow
  induction w generalizing q with
  | nil => simpa [bits,run] using (Bool.and_eq_true_iff.mp (local_step q hq)).1
  | cons b w ih => exact ih _ (both_true (Bool.and_eq_true_iff.mp (local_step q hq)).2 b)

theorem good_sound {n : Nat} (d : DFA n) (c : Cert n)
    (h : goodOK d c = true) (q r : Fin n) (hqr : c.good q r = true)
    (w : List Bool) (hw : terminal d (run d q (bits w)) = true) :
    terminal d (run d r (bits w)) = true := by
  have local_step : ∀ q r : Fin n, c.good q r = true →
      ((!terminal d q || terminal d r) &&
       both (fun b => c.good (d.next q (bit b)) (d.next r (bit b)))) = true := by
    intro q r hqr
    have hrow := List.all_eq_true.mp
      (List.all_eq_true.mp h q (List.mem_finRange q)) r (List.mem_finRange r)
    simpa [hqr] using hrow
  induction w generalizing q r with
  | nil =>
    have hterm : terminal d q = true := hw
    simpa [bits,run,hterm] using (Bool.and_eq_true_iff.mp (local_step q r hqr)).1
  | cons b w ih =>
    exact ih _ _ (both_true (Bool.and_eq_true_iff.mp (local_step q r hqr)).2 b) hw

def dead2 {n : Nat} (d : DFA n) (c : Cert n) (q : Fin n) : Bool :=
  both (fun a => both (fun b => c.dead (d.next (d.next q (bit a)) (bit b))))

def good2 {n : Nat} (d : DFA n) (c : Cert n) (q r : Fin n) : Bool :=
  both (fun a => both (fun b =>
    c.good (d.next (d.next q (bit a)) (bit b))
           (d.next (d.next r (bit a)) (bit b))))

theorem dead2_sound {n : Nat} (d : DFA n) (c : Cert n)
    (h : deadOK d c = true) (q : Fin n) (hq : dead2 d c q = true)
    (a b : Bool) (w : List Bool) :
    terminal d (run d q (bits (a :: b :: w))) = false :=
  dead_sound d c h _ (both_true (both_true hq a) b) w

theorem good2_sound {n : Nat} (d : DFA n) (c : Cert n)
    (h : goodOK d c = true) (q r : Fin n) (hq : good2 d c q r = true)
    (a b : Bool) (w : List Bool)
    (hw : terminal d (run d q (bits (a :: b :: w))) = true) :
    terminal d (run d r (bits (a :: b :: w))) = true :=
  good_sound d c h _ _ (both_true (both_true hq a) b) w hw

/-- An exact-end rule consumes the entire remainder; a suffix rule preserves
    at least two untouched bits and the terminal marker. `guard` denotes
    the independently checked machine-specific counter condition. -/
structure Rule where
  src : List Sym
  dst : List Sym
  suffix : Bool
  safe : Bool
  guard : Bool
  deriving Repr

def ruleAt {n : Nat} (d : DFA n) (c : Cert n) (r : Rule) (q : Fin n) : Bool :=
  let x := run d q r.src
  let y := run d q r.dst
  if r.suffix then
    dead2 d c x || (r.safe && r.guard && good2 d c x y)
  else
    !d.accept x || (r.safe && r.guard && d.accept y)

def ruleOK {n : Nat} (d : DFA n) (c : Cert n) (r : Rule) : Bool :=
  (List.finRange n).all (fun q => !c.pre q || ruleAt d c r q)

def rulesOK {n : Nat} (d : DFA n) (c : Cert n) (rs : List Rule) : Bool :=
  preOK d c && deadOK d c && goodOK d c && rs.all (ruleOK d c)

theorem ruleAt_prefix {n : Nat} (d : DFA n) (c : Cert n) (rs : List Rule)
    (h : rulesOK d c rs = true) (r : Rule) (hr : r ∈ rs)
    (p : List Bool) :
    ruleAt d c r (run d d.start (bits p)) = true := by
  have hh := Bool.and_eq_true_iff.mp h
  have hp := pre_run d c (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hh.1).1).1 p
  have hrr := List.all_eq_true.mp hh.2 r hr
  have hx := List.all_eq_true.mp hrr (run d d.start (bits p)) (List.mem_finRange _)
  simpa [hp] using hx

theorem exact_rewrite {n : Nat} (d : DFA n) (c : Cert n) (rs : List Rule)
    (h : rulesOK d c rs = true) (r : Rule) (hr : r ∈ rs)
    (he : r.suffix = false) (p : List Bool)
    (ha : accepts d (bits p ++ r.src) = true) :
    r.safe = true ∧ r.guard = true ∧ accepts d (bits p ++ r.dst) = true := by
  have hx := ruleAt_prefix d c rs h r hr p
  simp only [accepts,run_append] at ha ⊢
  simp [ruleAt,he,ha] at hx
  exact ⟨hx.1.1,hx.1.2,hx.2⟩

theorem suffix_rewrite {n : Nat} (d : DFA n) (c : Cert n) (rs : List Rule)
    (h : rulesOK d c rs = true) (r : Rule) (hr : r ∈ rs)
    (he : r.suffix = true) (p : List Bool) (a b : Bool) (w : List Bool)
    (ha : accepts d (bits p ++ r.src ++ bits (a::b::w) ++ [.stop]) = true) :
    r.safe = true ∧ r.guard = true ∧
      accepts d (bits p ++ r.dst ++ bits (a::b::w) ++ [.stop]) = true := by
  have hx := ruleAt_prefix d c rs h r hr p
  let q := run d d.start (bits p)
  have ha' : terminal d (run d (run d q r.src) (bits (a::b::w))) = true := by
    simpa [accepts,run_append,terminal,run,q] using ha
  have hh := Bool.and_eq_true_iff.mp h
  have hd := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hh.1).1).2
  have hg := (Bool.and_eq_true_iff.mp hh.1).2
  have hn : dead2 d c (run d q r.src) = false := by
    cases hd2 : dead2 d c (run d q r.src)
    · rfl
    · have hbad := dead2_sound d c hd _ hd2 a b w
      rw [ha'] at hbad
      contradiction
  have hgood : (r.safe && r.guard && good2 d c (run d q r.src) (run d q r.dst)) = true := by
    simpa [ruleAt,he,q,hn] using hx
  have hgg := Bool.and_eq_true_iff.mp hgood
  refine ⟨(Bool.and_eq_true_iff.mp hgg.1).1,(Bool.and_eq_true_iff.mp hgg.1).2,?_⟩
  have hout := good2_sound d c hg _ _ hgg.2 a b w ha'
  simpa [accepts,run_append,terminal,run,q] using hout

#print axioms exact_rewrite
#print axioms suffix_rewrite
end BB6.CorrelatedSection
