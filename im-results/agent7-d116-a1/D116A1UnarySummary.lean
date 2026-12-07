import D116A1Unary
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BB6.Agent7D116A1UnarySummary
open BB6Coverage BB6.Agent7D116A1RunTokens BB6.Agent7D116A1Gate BB6.Agent7D116A1Unary

/-- Two bottom-up automata and an arbitrary accepting relation.
All unary runs are read character by character, with no numerical clipping. -/
structure Summary (m n : Nat) where
  l0 : Fin m
  r0 : Fin n
  L : Char → Fin m → Fin m
  R : Char → Fin n → Fin n
  ok : Char → Fin m → Fin n → Bool

def scan {n : Nat} (f : Char → Fin n → Fin n) (w : List Char) (q : Fin n) :=
  w.foldr f q

theorem scan_append {n : Nat} (f : Char → Fin n → Fin n) (a b : List Char) (q : Fin n) :
    scan f (a++b) q = scan f a (scan f b q) := by
  induction a with
  | nil => rfl
  | cons a as ih => simp [scan,List.foldr,ih]

def accept (S : Summary m n) (t : UConfig) : Prop :=
  S.ok t.m (scan S.L t.l S.l0) (scan S.R t.r S.r0) = true

def closed (S : Summary m n) : Prop :=
  ∀ t ∈ rules, ∀ (l : Fin m) (r : Fin n),
    S.ok t.m (scan S.L t.a l) (scan S.R t.b r) = true →
    S.ok t.n (scan S.L t.c l) (scan S.R t.d r) = true

def g1 : List Char := ['r','r','r','r','c','r','c','c']
def g2 : List Char := ['r','c','c','r','c','r','r','c']

def safe (S : Summary m n) : Prop :=
  ∀ (l : Fin m) (r : Fin n),
    S.ok 'A' l (scan S.R g1 r) = false ∧
    S.ok 'A' l (scan S.R g2 r) = false

theorem enc_gate {t : Tokens} (h : Gate t) :
    (encode t).m = 'A' ∧
    ∃ r : List Char, (encode t).r = g1++r ∨ (encode t).r = g2++r := by
  rcases t with ⟨m,L,G⟩
  rcases h with ⟨hm,h⟩
  change m = .A at hm
  subst m
  refine ⟨rfl,?_⟩
  change GateWord G at h
  unfold GateWord at h
  rcases h with h | h
  · rcases h with ⟨h1,h2,h3⟩
    cases G with
    | nil => simp at h1
    | cons a G =>
      simp at h1
      subst a
      cases G with
      | nil => simp at h2
      | cons b G =>
        simp at h2
        subst b
        cases G with
        | nil => simp at h3
        | cons c G =>
          simp at h3
          subst c
          exact ⟨encR G,Or.inl rfl⟩
  · rcases h with ⟨h1,h2,h3,h4⟩
    cases G with
    | nil => simp at h1
    | cons a G =>
      simp at h1
      subst a
      cases G with
      | nil => simp at h2
      | cons b G =>
        simp at h2
        subst b
        cases G with
        | nil => simp at h3
        | cons c G =>
          simp at h3
          subst c
          cases G with
          | nil => simp at h4
          | cons d G =>
            simp at h4
            subst d
            exact ⟨encR G,Or.inr rfl⟩

theorem sound_closed (S : Summary m n) (h : closed S) :
    Closed (accept S) := by
  intro t ht L R hh
  unfold accept at hh ⊢
  simp only [scan_append] at hh ⊢
  exact h t ht _ _ hh

theorem sound_safe (S : Summary m n) (h : safe S) :
    ∀ t, accept S (encode t) → ¬ Gate t := by
  intro t ha hg
  obtain ⟨hm,r,hr⟩ := enc_gate hg
  unfold accept at ha
  rw [hm] at ha
  rcases hr with hr | hr
  · rw [hr,scan_append,(h _ _).1] at ha
    contradiction
  · rw [hr,scan_append,(h _ _).2] at ha
    contradiction

/-- An accepted finite unary summary certificate is sufficient for
nonhalting of every completion of the original literal. -/
theorem summary_never (S : Summary m n) (h0 : accept S (encode seed))
    (hc : closed S) (hs : safe S) (M : Machine)
    (hm : compatible table M) : NeverHalts M :=
  unary_never (accept S) h0 (sound_closed S hc) (sound_safe S hs) M hm

#print axioms enc_gate
#print axioms summary_never
end BB6.Agent7D116A1UnarySummary
