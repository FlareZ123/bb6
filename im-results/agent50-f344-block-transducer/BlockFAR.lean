import Lean.Elab.Tactic.Omega

namespace BB6Coverage.BlockFAR

abbrev Node (D : Type) (Q : Nat) := Option (D × Fin Q)

structure Move (Q A : Nat) where
  write : Fin A
  right : Bool
  next : Fin Q
  deriving DecidableEq, Repr

abbrev PartialMachine (Q A : Nat) := Fin Q × Fin A → Option (Move Q A)

structure Config (Q A : Nat) where
  q : Fin Q
  h : Int
  tape : Int → Fin A

def blankConfig {Q A : Nat} (blank : Fin A) (q : Fin Q) : Config Q A :=
  ⟨q, 0, fun _ => blank⟩

def applyMove {Q A : Nat} (c : Config Q A) (t : Move Q A) : Config Q A :=
  ⟨t.next, (if t.right then c.h + 1 else c.h - 1),
    fun x => if x = c.h then t.write else c.tape x⟩

def rawStep {Q A : Nat} (p : PartialMachine Q A) (c : Config Q A) :
    Option (Config Q A) :=
  (p (c.q, c.tape c.h)).map (applyMove c)

def run {Q A : Nat} (p : PartialMachine Q A) : Nat → Config Q A → Option (Config Q A)
  | 0, c => some c
  | n+1, c => (run p n c).bind (rawStep p)

def atCell {A : Nat} (blank : Fin A) : List (Fin A) → Nat → Fin A
  | [], _ => blank
  | a::_, 0 => a
  | _::r, n+1 => atCell blank r n

theorem atCell_zero {A : Nat} (blank : Fin A) (xs : List (Fin A)) :
    atCell blank xs 0 = xs.headD blank := by
  cases xs <;> rfl

theorem atCell_tail {A : Nat} (blank : Fin A) (xs : List (Fin A)) (i : Nat) :
    atCell blank xs.tail i = atCell blank xs (i+1) := by
  cases xs <;> rfl

def Represents {Q A : Nat} (blank : Fin A) (c : Config Q A)
    (l r : List (Fin A)) : Prop :=
  (∀ i : Nat, c.tape (c.h - (i : Int) - 1) = atCell blank l i) ∧
  (∀ i : Nat, c.tape (c.h + (i : Int)) = atCell blank r i)

theorem rep_blank {Q A : Nat} (blank : Fin A) (q : Fin Q) :
    Represents blank (blankConfig blank q) [] [] := by
  constructor <;> intro i <;> rfl

theorem rep_read {Q A : Nat} {blank : Fin A} {c : Config Q A}
    {l r : List (Fin A)} (h : Represents blank c l r) :
    c.tape c.h = r.headD blank := by
  simpa [atCell_zero] using h.2 0

theorem rep_right {Q A : Nat} {blank : Fin A} {c : Config Q A}
    {l r : List (Fin A)} (h : Represents blank c l r)
    (t : Move Q A) (ht : t.right = true) :
    Represents blank (applyMove c t) (t.write :: l) r.tail := by
  rcases h with ⟨hl, hr⟩
  constructor
  · intro i
    simp only [applyMove, ht, ite_true]
    cases i with
    | zero =>
      simp [atCell]
    | succ i =>
      have hc : c.h + 1 - (↑(i+1) : Int) - 1 = c.h - (i : Int) - 1 := by omega
      rw [hc, if_neg (by omega)]
      simpa only [atCell] using hl i
  · intro i
    simp only [applyMove, ht, ite_true]
    have hc : c.h + 1 + (i : Int) = c.h + (↑(i+1) : Int) := by omega
    rw [hc, if_neg (by omega), atCell_tail]
    exact hr (i+1)

theorem rep_left {Q A : Nat} {blank : Fin A} {c : Config Q A}
    {l r : List (Fin A)} (h : Represents blank c l r)
    (t : Move Q A) (ht : t.right = false) :
    Represents blank (applyMove c t) l.tail (l.headD blank :: t.write :: r.tail) := by
  rcases h with ⟨hl, hr⟩
  constructor
  · intro i
    simp only [applyMove, ht, Bool.false_eq_true, ite_false]
    simp only [if_neg (by omega)]
    calc
      c.tape (c.h - 1 - (i : Int) - 1) =
          c.tape (c.h - (↑(i+1) : Int) - 1) := by congr 1 <;> omega
      _ = atCell blank l (i+1) := hl (i+1)
      _ = atCell blank l.tail i := by
        symm
        exact atCell_tail blank l i
  · intro i
    simp only [applyMove, ht, Bool.false_eq_true, ite_false]
    cases i with
    | zero =>
      simp only [if_neg (by omega)]
      calc
        c.tape (c.h - 1 + (↑0 : Int)) = c.tape (c.h - 1) := by congr 1 <;> omega
        _ = atCell blank l 0 := hl 0
        _ = atCell blank (l.headD blank :: t.write :: r.tail) 0 := by
          simp [atCell, atCell_zero]
    | succ i =>
      cases i with
      | zero =>
        simp only [if_pos (by omega)]
        simp [atCell]
      | succ i =>
        simp only [if_neg (by omega)]
        calc
          c.tape (c.h - 1 + (↑(i+1+1) : Int)) =
              c.tape (c.h + (↑(i+1) : Int)) := by congr 1 <;> omega
          _ = atCell blank r (i+1) := hr (i+1)
          _ = atCell blank r.tail i := by
            symm
            exact atCell_tail blank r i
          _ = atCell blank (l.headD blank :: t.write :: r.tail) (i+2) := by
            simp [atCell]

structure Certificate {Q A : Nat} (D : Type) (p : PartialMachine Q A)
    (blank : Fin A) (startQ : Fin Q) where
  start : D
  push : D → Fin A → D
  edge : Fin A → Node D Q → Node D Q → Prop
  zero : Node D Q → Prop
  blank_push : push start blank = start
  stop_zero : zero none
  zero_equiv : ∀ s, zero s ↔ ∃ t, edge blank s t ∧ zero t
  stop_loop : ∀ a, edge a none none
  blank_safe : ¬ zero (some (start, startQ))
  unknown_bad : ∀ l q a, p (q,a) = none → edge a (some (l,q)) none
  right_closed : ∀ l q a mv, p (q,a) = some mv → mv.right = true →
    edge a (some (l,q)) (some (push l mv.write, mv.next))
  left_closed : ∀ l q a mv j b v t, p (q,a) = some mv → mv.right = false →
    push j b = l → edge b (some (j,mv.next)) v → edge mv.write v t →
    edge a (some (l,q)) t

def leftVal {Q A : Nat} {D : Type} {p : PartialMachine Q A}
    {blank : Fin A} {startQ : Fin Q} (C : Certificate D p blank startQ) :
    List (Fin A) → D
  | [] => C.start
  | a::r => C.push (leftVal C r) a

def rightVal {Q A : Nat} {D : Type} {p : PartialMachine Q A}
    {blank : Fin A} {startQ : Fin Q} (C : Certificate D p blank startQ) :
    List (Fin A) → Node D Q → Prop
  | [], s => C.zero s
  | a::r, s => ∃ t, C.edge a s t ∧ rightVal C r t

theorem left_unfold {Q A : Nat} {D : Type} {p : PartialMachine Q A}
    {blank : Fin A} {startQ : Fin Q} (C : Certificate D p blank startQ)
    (l : List (Fin A)) :
    C.push (leftVal C l.tail) (l.headD blank) = leftVal C l := by
  cases l with
  | nil => exact C.blank_push
  | cons a r => rfl

theorem right_unfold {Q A : Nat} {D : Type} {p : PartialMachine Q A}
    {blank : Fin A} {startQ : Fin Q} (C : Certificate D p blank startQ)
    (r : List (Fin A)) (s : Node D Q) :
    rightVal C r s ↔ ∃ t, C.edge (r.headD blank) s t ∧ rightVal C r.tail t := by
  cases r with
  | nil => exact C.zero_equiv s
  | cons a r => rfl

theorem stop_bad {Q A : Nat} {D : Type} {p : PartialMachine Q A}
    {blank : Fin A} {startQ : Fin Q} (C : Certificate D p blank startQ)
    (r : List (Fin A)) :
    rightVal C r none := by
  induction r with
  | nil => exact C.stop_zero
  | cons a r ih => exact ⟨none, C.stop_loop a, ih⟩

theorem safe_step {Q A : Nat} {D : Type} {p : PartialMachine Q A}
    {blank : Fin A} {startQ : Fin Q} (C : Certificate D p blank startQ)
    (c : Config Q A) (l r : List (Fin A))
    (hr : Represents blank c l r)
    (hs : ¬ rightVal C r (some (leftVal C l, c.q))) :
    ∃ d l' r', rawStep p c = some d ∧ Represents blank d l' r' ∧
      ¬ rightVal C r' (some (leftVal C l', d.q)) := by
  have hknown : ∃ mv, p (c.q, r.headD blank) = some mv := by
    exact Classical.byContradiction (fun hn => by
      have hu : p (c.q, r.headD blank) = none := by
        cases hp : p (c.q, r.headD blank) with
        | none => rfl
        | some mv => exact False.elim (hn ⟨mv, hp⟩)
      exact hs ((right_unfold C r _).mpr
        ⟨none, C.unknown_bad _ _ _ hu, stop_bad C _⟩))
  obtain ⟨mv, hp⟩ := hknown
  have hstep : rawStep p c = some (applyMove c mv) := by
    unfold rawStep
    rw [rep_read hr, hp]
    rfl
  cases hdir : mv.right with
  | true =>
    refine ⟨applyMove c mv, mv.write :: l, r.tail, hstep,
      rep_right hr mv hdir, ?_⟩
    intro hbad
    apply hs
    exact (right_unfold C r _).mpr
      ⟨_, C.right_closed _ _ _ _ hp hdir, hbad⟩
  | false =>
    refine ⟨applyMove c mv, l.tail, l.headD blank :: mv.write :: r.tail,
      hstep, rep_left hr mv hdir, ?_⟩
    intro hbad
    obtain ⟨v, hv, t, ht, hrest⟩ := hbad
    apply hs
    exact (right_unfold C r _).mpr
      ⟨t, C.left_closed _ _ _ _ _ _ _ _ hp hdir (left_unfold C l) hv ht, hrest⟩

theorem never {Q A : Nat} {D : Type} {p : PartialMachine Q A}
    {blank : Fin A} {startQ : Fin Q} (C : Certificate D p blank startQ) :
    ∀ n, ∃ c, run p n (blankConfig blank startQ) = some c := by
  have h : ∀ n, ∃ c l r,
      run p n (blankConfig blank startQ) = some c ∧
      Represents blank c l r ∧
      ¬ rightVal C r (some (leftVal C l, c.q)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨blankConfig blank startQ, [], [], rfl, rep_blank blank startQ, ?_⟩
      change ¬ C.zero (some (C.start, startQ))
      exact C.blank_safe
    | succ n ih =>
      obtain ⟨c, l, r, hc, hr, hs⟩ := ih
      obtain ⟨d, l', r', hstep, hrep, hs'⟩ := safe_step C c l r hr hs
      exact ⟨d, l', r', by simp [run, hc, hstep], hrep, hs'⟩
  intro n
  obtain ⟨c, l, r, hc, hr, hs⟩ := h n
  exact ⟨c, hc⟩

namespace Data

def nodeCode {d Q : Nat} : Node (Fin d) Q → Nat
  | none => Q * d
  | some (l,q) => Q * l.val + q.val

structure T (d Q A : Nat) where
  start : Fin d
  dfa : List (Fin d)
  masks : List (List Nat)
  zmask : Nat

def push {d Q A : Nat} (C : T d Q A) (l : Fin d) (a : Fin A) : Fin d :=
  (C.dfa.getD (A * l.val + a.val) C.start)

def edge {d Q A : Nat} (C : T d Q A) (a : Fin A)
    (s t : Node (Fin d) Q) : Prop :=
  ((C.masks.getD a.val []).getD (nodeCode s) 0).testBit (nodeCode t) = true

def zero {d Q A : Nat} (C : T d Q A) (s : Node (Fin d) Q) : Prop :=
  C.zmask.testBit (nodeCode s) = true

def rule {d Q A : Nat} (C : T d Q A) (p : PartialMachine Q A)
    (l : Fin d) (q : Fin Q) (a : Fin A) : Prop :=
  match p (q,a) with
  | none => edge C a (some (l,q)) none
  | some mv =>
    if mv.right then
      edge C a (some (l,q)) (some (push C l mv.write, mv.next))
    else
      ∀ (j : Fin d) (b : Fin A) (v t : Node (Fin d) Q),
        push C j b = l →
        edge C b (some (j,mv.next)) v →
        edge C mv.write v t →
        edge C a (some (l,q)) t

def valid {d Q A : Nat} (C : T d Q A) (p : PartialMachine Q A)
    (blank : Fin A) (startQ : Fin Q) : Prop :=
  push C C.start blank = C.start ∧
  zero C none ∧
  (∀ s, zero C s ↔ ∃ t, edge C blank s t ∧ zero C t) ∧
  (∀ a, edge C a none none) ∧
  ¬ zero C (some (C.start,startQ)) ∧
  (∀ l q a, rule C p l q a)

instance nodeForall {d Q : Nat} (P : Node (Fin d) Q → Prop) [DecidablePred P] :
    Decidable (∀ x, P x) :=
  decidable_of_iff (P none ∧ ∀ (l : Fin d) (q : Fin Q), P (some (l,q))) (by
    constructor
    · rintro ⟨hn,hs⟩ x
      cases x with
      | none => exact hn
      | some x => exact hs x.1 x.2
    · intro h
      exact ⟨h none, fun l q => h (some (l,q))⟩)

instance nodeExists {d Q : Nat} (P : Node (Fin d) Q → Prop) [DecidablePred P] :
    Decidable (∃ x, P x) :=
  decidable_of_iff (P none ∨ ∃ (l : Fin d) (q : Fin Q), P (some (l,q))) (by
    constructor
    · rintro (hn|⟨l,q,h⟩)
      · exact ⟨none,hn⟩
      · exact ⟨some (l,q),h⟩
    · rintro ⟨x,h⟩
      cases x with
      | none => exact Or.inl h
      | some x => exact Or.inr ⟨x.1,x.2,h⟩)

instance {d Q A : Nat} (C : T d Q A) (a : Fin A)
    (s t : Node (Fin d) Q) : Decidable (edge C a s t) := by
  unfold edge
  infer_instance

instance {d Q A : Nat} (C : T d Q A) (s : Node (Fin d) Q) :
    Decidable (zero C s) := by
  unfold zero
  infer_instance

instance {d Q A : Nat} (C : T d Q A) (p : PartialMachine Q A)
    (l : Fin d) (q : Fin Q) (a : Fin A) : Decidable (rule C p l q a) := by
  unfold rule
  cases hp : p (q,a) with
  | none => infer_instance
  | some mv => cases hd : mv.right <;> infer_instance

instance {d Q A : Nat} (C : T d Q A) (p : PartialMachine Q A)
    (blank : Fin A) (startQ : Fin Q) : Decidable (valid C p blank startQ) := by
  unfold valid
  infer_instance

def cert {d Q A : Nat} (C : T d Q A) (p : PartialMachine Q A)
    (blank : Fin A) (startQ : Fin Q) (h : valid C p blank startQ) :
    Certificate (Fin d) p blank startQ where
  start := C.start
  push := push C
  edge := edge C
  zero := zero C
  blank_push := h.1
  stop_zero := h.2.1
  zero_equiv := h.2.2.1
  stop_loop := h.2.2.2.1
  blank_safe := h.2.2.2.2.1
  unknown_bad := by
    intro l q a hp
    have hr := h.2.2.2.2.2 l q a
    simpa [rule, hp] using hr
  right_closed := by
    intro l q a mv hp hd
    have hr := h.2.2.2.2.2 l q a
    simpa [rule,hp,hd] using hr
  left_closed := by
    intro l q a mv j b v t hp hd hl hv ht
    have hr := h.2.2.2.2.2 l q a
    simp [rule,hp,hd] at hr
    exact hr j b v t hl hv ht

theorem sound {d Q A : Nat} (C : T d Q A) (p : PartialMachine Q A)
    (blank : Fin A) (startQ : Fin Q) (h : valid C p blank startQ) :
    ∀ n, ∃ c, run p n (blankConfig blank startQ) = some c :=
  never (cert C p blank startQ h)

end Data

/-! A small 16-symbol regression certificate checks the generic finite-data
    kernel checker independently of the F344 search result. -/

def testMachine : PartialMachine 1 16 := fun _ => some ⟨0, true, 0⟩

def testData : Data.T 1 1 16 where
  start := 0
  dfa := List.replicate 16 0
  masks := List.replicate 16 [1,2]
  zmask := 2

theorem test_valid : Data.valid testData testMachine (0 : Fin 16) (0 : Fin 1) := by
  decide

theorem test_never :
    ∀ n, ∃ c, run testMachine n (blankConfig (0 : Fin 16) (0 : Fin 1)) = some c :=
  Data.sound testData testMachine (0 : Fin 16) (0 : Fin 1) test_valid

#print axioms Data.sound
#print axioms test_never

end BB6Coverage.BlockFAR
