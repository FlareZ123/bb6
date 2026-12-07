import D116A1Cut
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 0
namespace BB6.Agent7D116A1Gate
open BB6Coverage
open BB6.Agent7D116A1RunTokens BB6.Agent7D116A1Cap BB6.Agent7D116A1Summary BB6.Agent7D116A1Cut

/-- A reverse summary of the protective right-word language and its prefixes.
Columns are 0,1,2,3,4,>=5. The 23 states are the reachable suffix
summaries. The clipping affects only a finite proof of conditional
preservation; no bounded-number assumption is made. -/
def rows : Array (Array Nat) := #[
  #[1,2,3,4,5,6], #[7,8,9,10,11,12], #[1,2,3,4,5,6],
  #[7,13,9,10,11,12], #[1,2,3,4,5,6], #[1,2,3,4,5,6],
  #[1,2,3,4,5,6], #[7,14,9,10,11,12], #[7,15,9,4,16,6],
  #[7,17,9,10,11,12], #[7,15,9,10,11,12], #[7,15,9,10,11,12],
  #[7,15,9,10,11,12], #[18,2,3,4,5,6], #[7,15,9,10,19,12],
  #[7,15,9,10,11,12], #[1,2,3,4,5,6], #[20,15,9,10,11,12],
  #[7,21,9,10,11,12], #[7,15,9,10,11,12], #[7,22,9,10,11,12],
  #[7,15,9,4,16,6], #[7,15,9,10,19,12]
]
def rpush (x : Nat) (r : Fin 23) : Fin 23 :=
  ⟨rows[r.val]![x]! % 23, Nat.mod_lt _ (by decide)⟩
def lpush (x : Nat) (l : Fin 7) : Fin 7 :=
  if x=0 ∨ l.val=0 then 0 else ⟨x%7,Nat.mod_lt _ (by decide)⟩
def head (r : Fin 23) : Nat :=
  (#[6,0,1,2,3,4,5,0,1,2,3,4,5,1,1,1,4,1,0,4,0,1,1] : Array Nat)[r.val]!
def p10 (r : Fin 23) : Bool := [8,14,21,22].contains r.val
def p12 (r : Fin 23) : Bool := [13,17].contains r.val
def p012 (r : Fin 23) : Bool := [18,20].contains r.val
def cut (r : Fin 23) : Bool := [16,19,21,22].contains r.val
def valid (r : Fin 23) : Bool := [0,2,3,4,5,6,8,13,16,21].contains r.val

def accepts (m : Section) (l : Fin 7) (r : Fin 23) : Bool :=
  (decide (l.val ≠ 0)) && valid r &&
    (match m with
     | .A => [1,3,6].contains l.val && (decide (head r ≠ 2 ∨ l.val=3))
     | .E => decide (head r ≠ 2) && (!p10 r || decide (l.val=3)))

def S : Summary 7 23 where
  l0 := 6
  r0 := 0
  L := lpush
  R := rpush
  ok := accepts

def pre (m : Section) (l : Fin 7) (r : Fin 23) : Bool :=
  accepts m l r && (match m with | .A => !cut r | .E => true)

theorem safe : S.Safe 5 := by decide
theorem closed_into : ClosedInto S 5 pre := by
  unfold ClosedInto Dec
  simp only [Option.forall]
  decide

/-- The suffix flags are certified for every summary state, not just
a sampled trajectory. -/
theorem head_push_finite : ∀ (x : Fin 6) (r : Fin 23),
    head (rpush x.val r) = x.val := by decide
theorem p10_push_finite : ∀ (x : Fin 6) (r : Fin 23),
    p10 (rpush x.val r) = (decide (x.val=1) && decide (head r=0)) := by decide
theorem p12_push_finite : ∀ (x : Fin 6) (r : Fin 23),
    p12 (rpush x.val r) = (decide (x.val=1) && decide (head r=2)) := by decide
theorem p012_push_finite : ∀ (x : Fin 6) (r : Fin 23),
    p012 (rpush x.val r) = (decide (x.val=0) && p12 r) := by decide
theorem cut_push_finite : ∀ (x : Fin 6) (r : Fin 23),
    cut (rpush x.val r) =
      ((decide (x.val=4) && p10 r) || (decide (x.val=1) && p012 r)) := by decide

def sr (G : List Nat) : Fin 23 := S.right (clipW 5 G)
theorem sr_cons (x : Nat) (G : List Nat) :
    sr (x::G) = rpush (clip 5 x) (sr G) := rfl
def cf (x : Nat) : Fin 6 := ⟨clip 5 x, by have := clip_bound 5 x; omega⟩

theorem head_read (G : List Nat) (x : Nat) (hx : x<5) :
    head (sr G) = x ↔ G.head? = some x := by
  cases G with
  | nil =>
    change 6=x ↔ none=some x
    simp
    omega
  | cons y G =>
    have h := head_push_finite (cf y) (sr G)
    change head (rpush (clip 5 y) (sr G)) = clip 5 y at h
    rw [sr_cons,h]
    simp [clip_eq_small hx]

theorem p10_read (G : List Nat) :
    p10 (sr G) = true ↔ G.head?=some 1 ∧ G.tail.head?=some 0 := by
  cases G with
  | nil => decide
  | cons x G =>
    have h := p10_push_finite (cf x) (sr G)
    change p10 (rpush (clip 5 x) (sr G)) = (decide (clip 5 x=1) && decide (head (sr G)=0)) at h
    rw [sr_cons,h]
    simp [clip_eq_small (by decide : 1<5),head_read G 0 (by decide)]

theorem p12_read (G : List Nat) :
    p12 (sr G) = true ↔ G.head?=some 1 ∧ G.tail.head?=some 2 := by
  cases G with
  | nil => decide
  | cons x G =>
    have h := p12_push_finite (cf x) (sr G)
    change p12 (rpush (clip 5 x) (sr G)) = (decide (clip 5 x=1) && decide (head (sr G)=2)) at h
    rw [sr_cons,h]
    simp [clip_eq_small (by decide : 1<5),head_read G 2 (by decide)]

theorem p012_read (G : List Nat) :
    p012 (sr G) = true ↔
      G.head?=some 0 ∧ G.tail.head?=some 1 ∧ G.tail.tail.head?=some 2 := by
  cases G with
  | nil => decide
  | cons x G =>
    have h := p012_push_finite (cf x) (sr G)
    change p012 (rpush (clip 5 x) (sr G)) = (decide (clip 5 x=0) && p12 (sr G)) at h
    rw [sr_cons,h]
    simp [clip_eq_small (by decide : 0<5),p12_read]

/-- Exactly the two gateway prefixes 4,1,0 and 1,0,1,2. -/
def GateWord (G : List Nat) : Prop :=
  (G.head?=some 4 ∧ G.tail.head?=some 1 ∧ G.tail.tail.head?=some 0) ∨
  (G.head?=some 1 ∧ G.tail.head?=some 0 ∧ G.tail.tail.head?=some 1 ∧
    G.tail.tail.tail.head?=some 2)

theorem cut_read (G : List Nat) : cut (sr G)=true ↔ GateWord G := by
  cases G with
  | nil => simp [GateWord,sr,S,Summary.right,clipW,cut]
  | cons x G =>
    have h := cut_push_finite (cf x) (sr G)
    change cut (rpush (clip 5 x) (sr G)) = ((decide (clip 5 x=4) && p10 (sr G)) || (decide (clip 5 x=1) && p012 (sr G))) at h
    rw [sr_cons,h]
    simp [clip_eq_small (by decide : 4<5),clip_eq_small (by decide : 1<5),
      p10_read,p012_read,GateWord]

def P (t : Tokens) : Prop := S.Accept (clipT 5 t)
def Gate (t : Tokens) : Prop := t.mode=.A ∧ GateWord t.r

theorem initial : P seed := by
  change accepts .A 6 0 = true
  decide
theorem progress {t : Tokens} (h : P t) : ∃ u, Step t u :=
  guard_step t ((clip_guard (by decide : 4≤5) t).1
    (accepted_guard safe (bounded_clip 5 t) h))

theorem preserved {t u : Tokens} (h : P t) (ng : ¬ Gate t)
    (hs : Step t u) : P u := by
  apply accepted_step_into closed_into (bounded_clip 5 t) _ (clip_step (by decide : 4≤5) hs)
  rcases t with ⟨m,L,G⟩
  have ha : accepts m (S.left (clipW 5 L)) (sr G)=true := h
  change pre m (S.left (clipW 5 L)) (sr G)=true
  cases m with
  | A =>
    have hc : cut (sr G)=false := by
      cases he : cut (sr G) with
      | false => rfl
      | true => exact False.elim (ng ⟨rfl,(cut_read G).1 he⟩)
    simp [pre,ha,hc]
  | E => simp [pre,ha]

inductive Reachable : Tokens → Prop
  | root : Reachable seed
  | next {t u} : Reachable t → Step t u → Reachable u

/-- A finite path that exits the protective language must contain one of the
two gateway prefixes, in A, at an earlier vertex. -/
theorem invariant_or_gateway {t : Tokens} (h : Reachable t) :
    P t ∨ ∃ g, Reachable g ∧ Gate g := by
  induction h with
  | root => exact Or.inl initial
  | next ht hs ih =>
    rename_i t' u'
    rcases ih with hp | hg
    · by_cases hg : Gate t'
      · exact Or.inr ⟨_,ht,hg⟩
      · exact Or.inl (preserved hp hg hs)
    · exact Or.inr hg

theorem dead_requires_gateway {t : Tokens} (h : Reachable t)
    (dead : ¬ ∃ u, Step t u) : ∃ g, Reachable g ∧ Gate g := by
  rcases invariant_or_gateway h with hp | hg
  · exact False.elim (dead (progress hp))
  · exact hg

/-- Excluding just the two A-gateways suffices for genuine original-machine
nonhalting. The hypothesis is an open obligation, not a proved assertion. -/
theorem no_gateway_never
    (avoid : ∀ t, Reachable t → ¬ Gate t)
    (m : Machine) (hm : compatible table m) : NeverHalts m := by
  apply conditional_never (fun t => Reachable t ∧ P t)
  · exact ⟨Reachable.root,initial⟩
  · intro t h
    obtain ⟨u,hs⟩ := progress h.2
    exact ⟨u,⟨Reachable.next h.1 hs,preserved h.2 (avoid t h.1) hs⟩,hs⟩
  · exact hm

#print axioms safe
#print axioms closed_into
#print axioms cut_read
#print axioms preserved
#print axioms dead_requires_gateway
#print axioms no_gateway_never
end BB6.Agent7D116A1Gate
