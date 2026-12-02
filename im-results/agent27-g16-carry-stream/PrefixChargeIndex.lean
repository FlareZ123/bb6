import ChargeGrowth
import G16MassCompressed

namespace Agent27.G16.PrefixChargeIndex
open G16MassWords G16MassBridge G16MassRoot G16MassFinite G16MassCompressed
open Agent27.G16.AppendCharge Agent27.G16.ChargeGrowth

/-- State, pending mass, and number of emitted groups. No output word
is required for a prefix query after the full transfer tree was built. -/
structure Measure where
  y : Nat
  b : Nat
  c : Nat
  deriving Repr, DecidableEq

def measure (x : Nat) (w : List Nat) : Measure :=
  let (y,b,vs) := G16MassWords.run x 0 w
  ⟨y,b,vs.length⟩

def merge (l r : Measure) : Measure :=
  ⟨r.y,if r.c=0 then l.b+r.b else r.b,l.c+r.c⟩

theorem measure_append (x : Nat) (u v : List Nat) :
    measure x (u++v)=merge (measure x u) (measure (measure x u).y v) := by
  rcases hl : G16MassWords.run x 0 u with ⟨y,b,us⟩
  rcases hr : G16MassWords.run y 0 v with ⟨z,c,vs⟩
  have hp := run_pending y b v
  rw [hr] at hp
  unfold measure
  rw [G16MassWords.run_append,hl]
  simp only [hp]
  cases vs <;> simp [addPending,merge,List.length_append]

theorem measure_normalized (x u : Nat) (us : List Nat) :
    measure x (u::us)=measure 0 ((x+u)::us) := by
  have h : step x u=step 0 (x+u) := by simp [step]
  simp only [measure,G16MassWords.run,h]

theorem take_low (u v : List Nat) (n : Nat) (h : n≤u.length) :
    (u++v).take n=u.take n := by
  induction u generalizing n with
  | nil =>
    have hn : n=0 := by simpa using h
    subst n
    rfl
  | cons a u ih =>
    cases n with
    | zero => rfl
    | succ n =>
      have hn : n≤u.length := by simpa using h
      simp only [List.cons_append,List.take_succ_cons,ih n hn]

theorem take_high (u v : List Nat) (n : Nat) (h : u.length≤n) :
    (u++v).take n=u++v.take (n-u.length) := by
  induction u generalizing n with
  | nil => simp
  | cons a u ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      have hn : u.length≤n := by simpa using h
      simp only [List.cons_append,List.take_succ_cons,List.length_cons,
        Nat.succ_sub_succ_eq_sub,ih n hn]

theorem take_whole (u : List Nat) (n : Nat) (h : u.length≤n) :
    u.take n=u := by
  induction u generalizing n with
  | nil => simp
  | cons a u ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      have hn : u.length≤n := by simpa using h
      simp only [List.take_succ_cons,ih n hn]

/-- Cached sizes and exact measures on a concatenation tree. Leaf
words are short. Large denoted lists are used only in semantics. -/
inductive Tree where
  | leaf (x : Nat) (w : List Nat) (m : Measure)
  | join (l r : Tree) (n x : Nat) (m : Measure)

def Tree.word : Tree → List Nat
  | .leaf _ w _ => w
  | .join l r _ _ _ => l.word++r.word

def Tree.size : Tree → Nat
  | .leaf _ w _ => w.length
  | .join _ _ n _ _ => n

def Tree.incoming : Tree → Nat
  | .leaf x _ _ => x
  | .join _ _ _ x _ => x

def Tree.cached : Tree → Measure
  | .leaf _ _ m => m
  | .join _ _ _ _ m => m

inductive Valid : Tree → Prop
  | leaf (x : Nat) (w : List Nat) :
      Valid (.leaf x w (measure x w))
  | join {l r : Tree} {n x : Nat} {m : Measure}
      (hl : Valid l) (hr : Valid r)
      (hn : n=l.size+r.size) (hx : x=l.incoming)
      (hy : r.incoming=l.cached.y)
      (hm : m=merge l.cached r.cached) :
      Valid (.join l r n x m)

theorem Valid.size_eq {t : Tree} (h : Valid t) : t.size=t.word.length := by
  induction h with
  | leaf => rfl
  | join _ _ hn _ _ _ ihl ihr =>
    simp only [Tree.size,Tree.word,List.length_append]
    omega

theorem Valid.cached_eq {t : Tree} (h : Valid t) :
    t.cached=measure t.incoming t.word := by
  induction h with
  | leaf => rfl
  | join _ _ _ hx hy hm ihl ihr =>
    simp only [Tree.cached,Tree.incoming,Tree.word]
    rw [hm,hx,measure_append,←ihl,←hy,←ihr]

def query : Tree → Nat → Measure
  | .leaf x w m,n => if w.length≤n then m else measure x (w.take n)
  | .join l r z _ m,n =>
    if z≤n then m
    else if n≤l.size then query l n
    else merge l.cached (query r (n-l.size))

theorem query_correct {t : Tree} (ht : Valid t) (n : Nat) :
    query t n=measure t.incoming (t.word.take n) := by
  induction ht generalizing n with
  | leaf x w =>
    simp only [query,Tree.incoming,Tree.word]
    by_cases h : w.length≤n
    · simp [h,take_whole w n h]
    · simp [h]
  | @join l r z x m hl hr hz hx hy hm ihl ihr =>
    simp only [query,Tree.incoming,Tree.word]
    by_cases hn : z≤n
    · rw [if_pos hn,take_whole _ _ (by
        simp only [List.length_append]
        have h1 := hl.size_eq
        have h2 := hr.size_eq
        omega)]
      exact (Valid.join hl hr hz hx hy hm).cached_eq
    · rw [if_neg hn]
      by_cases h : n≤l.size
      · rw [if_pos h,ihl,take_low _ _ _ (by simpa [hl.size_eq] using h),hx]
      · rw [if_neg h,ihr,take_high _ _ _ (by rw [←hl.size_eq]; omega),
          hx,measure_append,←hl.cached_eq,←hy,hl.size_eq]

/-- Causality: the output count from a prefix is precisely the cut
position for the next layer of the full word. -/
theorem next_take (w : List Nat) (n : Nat) :
    massNext (w.take n)=(massNext w).take (measure 0 (w.take n)).c := by
  let p := w.take n
  let q := w.drop n
  have hw : w=p++q := (List.take_append_drop n w).symm
  rcases hp : G16MassWords.run 0 0 p with ⟨x,b,us⟩
  rcases hq : G16MassWords.run x b q with ⟨y,c,vs⟩
  have hr : G16MassWords.run 0 0 w=(y,c,us++vs) := by
    rw [hw,G16MassWords.run_append,hp,hq]
  change massNext p=(massNext w).take (measure 0 p).c
  simp only [massNext,measure,hp,hr]
  rw [take_low _ _ _ (by omega),take_whole _ _ (by omega)]

/-- A single valid hierarchy serves all finite prefixes of the same
upper word, without storing any partial-output word per query. -/
inductive TowerValid : List Tree → List Nat → Prop
  | nil : TowerValid [] []
  | cons {t : Tree} {ts : List Tree} {w : List Nat}
      (ht : Valid t) (hx : t.incoming=0) (hw : t.word=w)
      (hn : TowerValid ts (massNext w)) : TowerValid (t::ts) w

def towerQuery : List Tree → Nat → Nat
  | [],_ => 0
  | t::ts,n =>
    let m := query t n
    m.y+2*m.b+2*towerQuery ts m.c

theorem TowerValid.prefix_charge {ts : List Tree} {w : List Nat}
    (h : TowerValid ts w) (n : Nat) :
    towerQuery ts n=AppendCharge.weighted (charges ts.length (w.take n)) := by
  induction h generalizing n with
  | nil => rfl
  | @cons t ts w ht hx hw hn ih =>
    simp only [towerQuery,query_correct ht n,hx,hw,ih,List.length_cons,charges,AppendCharge.weighted]
    rw [←next_take]
    unfold measure oneCharge
    rcases G16MassWords.run 0 0 (w.take n) with ⟨x,b,vs⟩
    rfl

theorem TowerValid.prefix_empty {ts : List Tree} {w : List Nat}
    (h : TowerValid ts w) (n : Nat) :
    liftN ts.length (w.take n)=[] := by
  induction h generalizing n with
  | nil => simp [liftN]
  | cons ht hx hw hn ih =>
    simp only [List.length_cons,liftN]
    rw [next_take]
    exact ih _

theorem minThree_take (w : List Nat) (n : Nat) (h : MinThree w) :
    MinThree (w.take n) := by
  intro u hu
  apply h
  rw [←List.take_append_drop n w]
  simp [hu]

theorem TowerValid.total_prefix_charge {ts : List Tree} {w : List Nat}
    (h : TowerValid ts w) (hw : MinThree w) (n : Nat) :
    towerQuery ts n=totalCharge (w.take n) := by
  rw [h.prefix_charge,totalCharge_at_empty _ _ (minThree_take _ _ hw) (h.prefix_empty n)]

theorem root_take (k K : Nat) (h : k≤K) :
    (rootPrefix K).take (3+k)=rootPrefix k := by
  obtain ⟨v,hv⟩ := root_prefix_le k K h
  rw [hv,←root_length k,take_low _ _ _ (by omega),take_whole _ _ (by omega)]

/-- One hierarchy certifies arbitrary queries, with no safety
assumption on the upper endpoint or on any queried prefix. -/
theorem root_query {ts : List Tree} {K : Nat}
    (h : TowerValid ts (rootPrefix K)) (k : Nat) (hk : k≤K) :
    towerQuery ts (3+k)=rootCharge k := by
  rw [h.total_prefix_charge (good_minThree _ (rootPrefix_good K)),root_take k K hk]
  rfl

/-- A power gap can now be checked via two queries of the same
hierarchy; the conclusion quantifies over every prefix length. -/
theorem query_gap {ts : List Tree} {K : Nat}
    (h : TowerValid ts (rootPrefix K)) (k m : Nat) (hk : k+1≤K)
    (hl : 62+towerQuery ts (3+k)<2^m)
    (hr : 2^m<62+towerQuery ts (3+(k+1))) :
    ∀ j,62+rootCharge j≠2^m := by
  rw [root_query h k (by omega)] at hl
  rw [root_query h (k+1) hk] at hr
  exact root_target_gap k m hl hr

#print axioms measure_append
#print axioms query_correct
#print axioms root_query
#print axioms query_gap
end Agent27.G16.PrefixChargeIndex
