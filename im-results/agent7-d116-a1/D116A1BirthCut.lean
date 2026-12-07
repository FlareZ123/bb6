import D116A1Gate

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 0

namespace BB6.Agent7D116A1BirthCut
open BB6Coverage
open BB6.Agent7D116A1RunTokens BB6.Agent7D116A1Cap BB6.Agent7D116A1Summary BB6.Agent7D116A1Cut

/-! Conditional earlier cut: strengthen the protective right language by
requiring each noninitial 10 to be preceded by 3, and excluding factors
1012, 10310, 212, and 2310. The finite table is a product suffix summary.
This is not a proof that the new two birth prefixes are unreachable. -/

def rows : Array (Array Nat) := #[
  #[1,2,3,4,5,6],
  #[7,8,9,10,11,12],
  #[1,2,3,4,5,6],
  #[7,13,9,10,11,12],
  #[1,2,3,4,5,6],
  #[1,2,3,4,5,6],
  #[1,2,3,4,5,6],
  #[7,14,9,10,11,12],
  #[15,16,17,18,19,20],
  #[7,21,9,10,11,12],
  #[7,22,9,10,11,12],
  #[7,22,9,10,11,12],
  #[7,22,9,10,11,12],
  #[23,2,24,4,25,6],
  #[15,16,17,26,27,28],
  #[15,29,17,30,31,28],
  #[15,16,17,30,31,28],
  #[15,32,17,30,31,28],
  #[33,2,24,4,34,6],
  #[35,36,24,37,38,20],
  #[35,36,24,37,38,20],
  #[39,22,17,10,40,12],
  #[7,22,9,10,11,12],
  #[7,41,9,10,11,12],
  #[15,42,17,30,31,28],
  #[1,2,3,4,5,6],
  #[43,22,17,10,44,12],
  #[15,16,17,30,31,28],
  #[15,16,17,30,31,28],
  #[15,16,17,45,27,28],
  #[15,16,17,30,31,28],
  #[15,16,17,30,31,28],
  #[46,16,17,30,47,28],
  #[7,48,9,10,11,12],
  #[1,2,3,4,5,6],
  #[15,48,17,30,31,28],
  #[35,36,24,37,38,20],
  #[35,36,24,37,38,20],
  #[35,36,24,37,38,20],
  #[7,49,9,10,11,12],
  #[7,22,9,10,11,12],
  #[15,16,17,50,19,20],
  #[51,36,24,37,52,20],
  #[7,29,9,10,11,12],
  #[7,22,9,10,11,12],
  #[15,16,17,30,53,28],
  #[15,49,17,30,31,28],
  #[15,16,17,30,31,28],
  #[15,16,17,50,19,20],
  #[15,16,17,45,27,28],
  #[35,36,24,37,54,20],
  #[15,41,17,30,31,28],
  #[35,36,24,37,38,20],
  #[15,16,17,30,31,28],
  #[35,36,24,37,38,20]
]
def rp (x : Nat) (r : Fin 55) : Fin 55 :=
  ⟨rows[r.val]![x]! % 55, Nat.mod_lt _ (by decide)⟩
def old (r : Fin 55) : Fin 23 :=
  ⟨(#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,7,15,9,4,16,6,17,15,18,3,5,10,19,12,14,10,11,17,1,5,1,2,4,5,20,11,21,13,7,11,10,20,11,8,22,4,18,5,11,5] : Array Nat)[r.val]! % 23, Nat.mod_lt _ (by decide)⟩
def good (r : Fin 55) : Bool := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,18,21,22,23,25,26,33,34,39,40,43,44].contains r.val
def accepts2 (m : Section) (l : Fin 7) (r : Fin 55) : Bool :=
  BB6.Agent7D116A1Gate.accepts m l (old r) && good r
def S2 : Summary 7 55 where
  l0 := 6
  r0 := 0
  L := BB6.Agent7D116A1Gate.lpush
  R := rp
  ok := accepts2

def sr2 (G : List Nat) : Fin 55 := S2.right (clipW 5 G)
theorem sr2_cons (x : Nat) (G : List Nat) :
    sr2 (x::G) = rp (clip 5 x) (sr2 G) := rfl
theorem old_push : ∀ (x : Fin 6) (r : Fin 55),
    old (rp x.val r) = BB6.Agent7D116A1Gate.rpush x.val (old r) := by decide
theorem old_sr (G : List Nat) : old (sr2 G) = BB6.Agent7D116A1Gate.sr G := by
  induction G with
  | nil => decide
  | cons x G ih =>
    have h := old_push (BB6.Agent7D116A1Gate.cf x) (sr2 G)
    change old (rp (clip 5 x) (sr2 G)) = BB6.Agent7D116A1Gate.rpush (clip 5 x) (old (sr2 G)) at h
    rw [sr2_cons, BB6.Agent7D116A1Gate.sr_cons, h, ih]

def p0 (r : Fin 55) : Bool := [1,7,15,23,33,35,39,43,46,51].contains r.val
def p2 (r : Fin 55) : Bool := [3,9,17,24].contains r.val
def p10 (r : Fin 55) : Bool := [8,14,29,41,48,49].contains r.val
def p12 (r : Fin 55) : Bool := [13,21,32,42].contains r.val
def p310 (r : Fin 55) : Bool := [18,26,45,50].contains r.val
def p412 (r : Fin 55) : Bool := [25,40,47,52].contains r.val
def p4310 (r : Fin 55) : Bool := [34,44,53,54].contains r.val

theorem p0_push : ∀ (x : Fin 6) (r : Fin 55), p0 (rp x.val r) = (decide (x.val = 0)) := by decide
theorem p0_read (G : List Nat) : p0 (sr2 G) = true ↔ G.head? = some 0 := by
  cases G with
  | nil => decide
  | cons x G =>
    have h := p0_push (BB6.Agent7D116A1Gate.cf x) (sr2 G)
    change p0 (rp (clip 5 x) (sr2 G)) = (decide (clip 5 x = 0)) at h
    rw [sr2_cons, h]
    simp [clip_eq_small (by decide : 0 < 5)]

theorem p2_push : ∀ (x : Fin 6) (r : Fin 55), p2 (rp x.val r) = (decide (x.val = 2)) := by decide
theorem p2_read (G : List Nat) : p2 (sr2 G) = true ↔ G.head? = some 2 := by
  cases G with
  | nil => decide
  | cons x G =>
    have h := p2_push (BB6.Agent7D116A1Gate.cf x) (sr2 G)
    change p2 (rp (clip 5 x) (sr2 G)) = (decide (clip 5 x = 2)) at h
    rw [sr2_cons, h]
    simp [clip_eq_small (by decide : 2 < 5)]

theorem p10_push : ∀ (x : Fin 6) (r : Fin 55), p10 (rp x.val r) = (decide (x.val = 1) && p0 r) := by decide
theorem p10_read (G : List Nat) : p10 (sr2 G) = true ↔ G.head? = some 1 ∧ G.tail.head? = some 0 := by
  cases G with
  | nil => decide
  | cons x G =>
    have h := p10_push (BB6.Agent7D116A1Gate.cf x) (sr2 G)
    change p10 (rp (clip 5 x) (sr2 G)) = (decide (clip 5 x = 1) && p0 (sr2 G)) at h
    rw [sr2_cons, h]
    simp [clip_eq_small (by decide : 1 < 5), p0_read]

theorem p12_push : ∀ (x : Fin 6) (r : Fin 55), p12 (rp x.val r) = (decide (x.val = 1) && p2 r) := by decide
theorem p12_read (G : List Nat) : p12 (sr2 G) = true ↔ G.head? = some 1 ∧ G.tail.head? = some 2 := by
  cases G with
  | nil => decide
  | cons x G =>
    have h := p12_push (BB6.Agent7D116A1Gate.cf x) (sr2 G)
    change p12 (rp (clip 5 x) (sr2 G)) = (decide (clip 5 x = 1) && p2 (sr2 G)) at h
    rw [sr2_cons, h]
    simp [clip_eq_small (by decide : 1 < 5), p2_read]

theorem p310_push : ∀ (x : Fin 6) (r : Fin 55), p310 (rp x.val r) = (decide (x.val = 3) && p10 r) := by decide
theorem p310_read (G : List Nat) : p310 (sr2 G) = true ↔ G.head? = some 3 ∧ G.tail.head? = some 1 ∧ G.tail.tail.head? = some 0 := by
  cases G with
  | nil => decide
  | cons x G =>
    have h := p310_push (BB6.Agent7D116A1Gate.cf x) (sr2 G)
    change p310 (rp (clip 5 x) (sr2 G)) = (decide (clip 5 x = 3) && p10 (sr2 G)) at h
    rw [sr2_cons, h]
    simp [clip_eq_small (by decide : 3 < 5), p10_read]

theorem p412_push : ∀ (x : Fin 6) (r : Fin 55), p412 (rp x.val r) = (decide (x.val = 4) && p12 r) := by decide
theorem p412_read (G : List Nat) : p412 (sr2 G) = true ↔ G.head? = some 4 ∧ G.tail.head? = some 1 ∧ G.tail.tail.head? = some 2 := by
  cases G with
  | nil => decide
  | cons x G =>
    have h := p412_push (BB6.Agent7D116A1Gate.cf x) (sr2 G)
    change p412 (rp (clip 5 x) (sr2 G)) = (decide (clip 5 x = 4) && p12 (sr2 G)) at h
    rw [sr2_cons, h]
    simp [clip_eq_small (by decide : 4 < 5), p12_read]

theorem p4310_push : ∀ (x : Fin 6) (r : Fin 55), p4310 (rp x.val r) = (decide (x.val = 4) && p310 r) := by decide
theorem p4310_read (G : List Nat) : p4310 (sr2 G) = true ↔ G.head? = some 4 ∧ G.tail.head? = some 3 ∧ G.tail.tail.head? = some 1 ∧ G.tail.tail.tail.head? = some 0 := by
  cases G with
  | nil => decide
  | cons x G =>
    have h := p4310_push (BB6.Agent7D116A1Gate.cf x) (sr2 G)
    change p4310 (rp (clip 5 x) (sr2 G)) = (decide (clip 5 x = 4) && p310 (sr2 G)) at h
    rw [sr2_cons, h]
    simp [clip_eq_small (by decide : 4 < 5), p310_read]

def cut2 (r : Fin 55) : Bool := p412 r || p4310 r
def BirthWord (G : List Nat) : Prop :=
  (G.head? = some 4 ∧ G.tail.head? = some 1 ∧ G.tail.tail.head? = some 2) ∨
  (G.head? = some 4 ∧ G.tail.head? = some 3 ∧ G.tail.tail.head? = some 1 ∧ G.tail.tail.tail.head? = some 0)
def Birth (t : Tokens) : Prop := t.mode = .A ∧ BirthWord t.r
theorem cut2_read (G : List Nat) : cut2 (sr2 G) = true ↔ BirthWord G := by
  simp [cut2, Bool.or_eq_true, p412_read, p4310_read, BirthWord]

def pre (m : Section) (l : Fin 7) (r : Fin 55) : Bool :=
  accepts2 m l r && (match m with | .A => !cut2 r | .E => true)
theorem closed_into : ClosedInto S2 5 pre := by
  unfold ClosedInto Dec
  simp only [Option.forall]
  decide

theorem excludes_old : ∀ (l : Fin 7) (r : Fin 55),
    accepts2 .A l r = true → BB6.Agent7D116A1Gate.cut (old r) = false := by decide

def P2 (t : Tokens) : Prop := S2.Accept (clipT 5 t)
theorem initial : P2 seed := by
  change accepts2 .A 6 0 = true
  decide

theorem impliesP {t : Tokens} (h : P2 t) : BB6.Agent7D116A1Gate.P t := by
  rcases t with ⟨m,L,G⟩
  have hh : (BB6.Agent7D116A1Gate.accepts m (BB6.Agent7D116A1Gate.S.left (clipW 5 L)) (old (sr2 G)) && good (sr2 G)) = true := h
  rw [old_sr] at hh
  change BB6.Agent7D116A1Gate.accepts m (BB6.Agent7D116A1Gate.S.left (clipW 5 L)) (BB6.Agent7D116A1Gate.sr G) = true
  cases h1 : BB6.Agent7D116A1Gate.accepts m (BB6.Agent7D116A1Gate.S.left (clipW 5 L)) (BB6.Agent7D116A1Gate.sr G) with
  | false => simp [h1] at hh
  | true => rfl

theorem noOldGate {t : Tokens} (h : P2 t) : ¬ BB6.Agent7D116A1Gate.Gate t := by
  rcases t with ⟨m,L,G⟩
  rintro ⟨hm,hg⟩
  change m = .A at hm
  subst m
  have ha : accepts2 .A (S2.left (clipW 5 L)) (sr2 G) = true := h
  have hn := excludes_old _ _ ha
  rw [old_sr] at hn
  exact Bool.false_ne_true (hn.symm.trans ((BB6.Agent7D116A1Gate.cut_read G).2 hg))

theorem preserved2 {t u : Tokens} (h : P2 t) (ng : ¬ Birth t) (hs : Step t u) : P2 u := by
  apply accepted_step_into closed_into (bounded_clip 5 t) _ (clip_step (by decide : 4 ≤ 5) hs)
  rcases t with ⟨m,L,G⟩
  have ha : accepts2 m (S2.left (clipW 5 L)) (sr2 G) = true := h
  change pre m (S2.left (clipW 5 L)) (sr2 G) = true
  cases m with
  | A =>
    have hc : cut2 (sr2 G) = false := by
      cases he : cut2 (sr2 G) with
      | false => rfl
      | true => exact False.elim (ng ⟨rfl,(cut2_read G).1 he⟩)
    simp [pre,ha,hc]
  | E => simp [pre,ha]

theorem reachable_or_birth {t : Tokens} (ht : BB6.Agent7D116A1Gate.Reachable t) :
    P2 t ∨ ∃ g, BB6.Agent7D116A1Gate.Reachable g ∧ Birth g := by
  induction ht with
  | root => exact Or.inl initial
  | @next t u hr hs ih =>
    rcases ih with hp | hb
    · by_cases h : Birth t
      · exact Or.inr ⟨t,hr,h⟩
      · exact Or.inl (preserved2 hp h hs)
    · exact Or.inr hb

theorem old_gateway_requires_birth {t : Tokens} (ht : BB6.Agent7D116A1Gate.Reachable t) (hg : BB6.Agent7D116A1Gate.Gate t) :
    ∃ g, BB6.Agent7D116A1Gate.Reachable g ∧ Birth g := by
  rcases reachable_or_birth ht with hp | hb
  · exact False.elim (noOldGate hp hg)
  · exact hb

theorem no_birth_never (avoid : ∀ t, BB6.Agent7D116A1Gate.Reachable t → ¬ Birth t)
    (m : Machine) (hm : compatible table m) : NeverHalts m := by
  apply BB6.Agent7D116A1Gate.no_gateway_never _ m hm
  intro t ht hg
  obtain ⟨g,hgr,hgb⟩ := old_gateway_requires_birth ht hg
  exact avoid g hgr hgb

#print axioms closed_into
#print axioms old_gateway_requires_birth
#print axioms no_birth_never
end BB6.Agent7D116A1BirthCut
