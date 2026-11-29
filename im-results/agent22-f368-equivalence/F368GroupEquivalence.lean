import F368Macro

/-!
# F368: common primitive macro for the 15 literal tables in the current
community equivalence group (2026-11-29 roster).
All twelve local cases are checked over arbitrary unread tape tails.
The row tables are physical, before any reflection of coordinates.
-/
namespace F368.Equivalence
open F368
set_option maxHeartbeats 0
set_option maxRecDepth 4096

abbrev Instr := Bool × Bool × Q

def qIndex : Q → Nat
  | .A => 0 | .B => 1 | .C => 2 | .D => 3 | .E => 4 | .F => 5

def rows : Nat → List (Option Instr)
  | 0 => [some (true, true, .B), some (false, true, .C), some (false, false, .A), some (false, true, .A), some (false, false, .D), some (false, true, .A), some (true, false, .E), none, some (false, false, .F), some (true, false, .B), some (true, false, .A), some (true, false, .D)]
  | 1 => [some (true, true, .B), some (false, true, .B), some (false, false, .C), some (false, true, .A), some (true, false, .D), some (true, false, .D), some (false, false, .E), some (true, false, .B), some (true, false, .A), some (true, false, .F), some (true, false, .D), none]
  | 2 => [some (true, true, .B), some (false, true, .B), some (false, false, .C), some (false, true, .A), some (true, false, .D), some (false, true, .B), some (false, false, .E), some (true, false, .B), some (true, false, .A), some (true, false, .F), some (true, false, .D), none]
  | 3 => [some (true, true, .B), none, some (false, true, .C), some (true, true, .E), some (true, true, .D), some (true, true, .A), some (true, false, .E), some (false, false, .F), some (false, true, .D), some (false, false, .D), some (false, true, .A), some (false, false, .D)]
  | 4 => [some (true, true, .B), some (true, false, .F), some (false, true, .C), some (true, true, .E), some (true, true, .D), some (true, true, .A), some (true, false, .E), some (false, false, .E), some (false, true, .A), some (false, false, .D), some (false, true, .D), none]
  | 5 => [some (true, true, .B), none, some (false, true, .C), some (true, true, .E), some (true, true, .D), some (true, true, .A), some (true, false, .E), some (false, false, .E), some (false, true, .F), some (false, false, .D), some (true, false, .E), some (true, true, .B)]
  | 6 => [some (true, true, .B), some (false, true, .B), some (false, false, .C), some (false, true, .A), some (true, false, .E), some (true, true, .D), some (false, false, .A), none, some (false, false, .F), some (true, false, .B), some (true, false, .A), some (true, false, .C)]
  | 7 => [some (true, true, .B), some (true, false, .C), some (false, false, .A), some (false, true, .E), some (false, false, .D), some (true, false, .B), some (true, false, .E), some (true, false, .F), some (true, true, .B), some (false, true, .B), some (true, false, .C), none]
  | 8 => [some (true, true, .B), some (false, true, .B), some (false, false, .C), some (false, true, .A), some (true, false, .E), some (false, true, .D), some (false, false, .C), none, some (false, false, .F), some (true, false, .B), some (true, false, .A), some (true, false, .C)]
  | 9 => [some (true, true, .B), none, some (false, true, .C), some (true, true, .E), some (true, true, .D), some (true, true, .A), some (true, false, .E), some (false, false, .E), some (false, true, .F), some (false, false, .D), some (true, true, .B), some (true, true, .B)]
  | 10 => [some (true, true, .B), some (false, false, .F), some (false, true, .C), some (true, true, .E), some (true, true, .D), some (true, true, .A), some (true, false, .E), some (false, false, .E), some (false, true, .A), some (false, false, .D), some (false, true, .A), none]
  | 11 => [some (true, true, .B), some (true, true, .B), some (false, true, .C), some (true, true, .E), some (true, true, .D), some (true, true, .F), some (true, false, .E), some (false, false, .E), some (false, true, .A), some (false, false, .D), some (true, true, .B), none]
  | 12 => [some (true, true, .B), none, some (false, true, .C), some (true, true, .E), some (true, true, .D), some (true, true, .A), some (true, false, .E), some (false, false, .E), some (false, true, .F), some (false, false, .D), some (true, true, .B), some (false, false, .E)]
  | 13 => [some (true, true, .B), some (false, false, .E), some (false, true, .C), some (true, true, .E), some (true, true, .D), some (true, true, .F), some (true, false, .E), some (false, false, .E), some (false, true, .A), some (false, false, .D), some (true, true, .B), none]
  | 14 => [some (true, true, .B), some (false, true, .B), some (false, false, .C), some (false, true, .A), some (true, true, .B), some (true, false, .D), some (false, false, .E), some (true, false, .B), some (true, false, .A), some (true, false, .F), some (true, false, .D), none]
  | _ => []

def reflected (i : Nat) : Bool := (i == 3) || (i == 4) || (i == 5) || (i == 9) || (i == 10) || (i == 11) || (i == 12) || (i == 13)

def instr (i : Nat) (q : Q) (b : Bool) : Option Instr :=
  (rows i)[2*qIndex q+b.toNat]?.join

def aState : Nat → Q
  | 0 => .A
  | 1 => .A
  | 2 => .A
  | 3 => .D
  | 4 => .D
  | 5 => .D
  | 6 => .A
  | 7 => .E
  | 8 => .A
  | 9 => .D
  | 10 => .D
  | 11 => .D
  | 12 => .D
  | 13 => .D
  | 14 => .A
  | _ => .A

def dState : Nat → Q
  | 0 => .E
  | 1 => .D
  | 2 => .D
  | 3 => .B
  | 4 => .B
  | 5 => .B
  | 6 => .E
  | 7 => .C
  | 8 => .E
  | 9 => .B
  | 10 => .B
  | 11 => .B
  | 12 => .B
  | 13 => .B
  | 14 => .D
  | _ => .E

def initCost : Nat → Nat
  | 0 => 11
  | 1 => 9
  | 2 => 11
  | 3 => 7
  | 4 => 7
  | 5 => 7
  | 6 => 13
  | 7 => 9
  | 8 => 11
  | 9 => 7
  | 10 => 7
  | 11 => 7
  | 12 => 7
  | 13 => 7
  | 14 => 9
  | _ => 0

def costRows : Nat → List Nat
  | 0 => [5, 2, 3, 2, 6, 6, 3, 3, 7, 5, 4, 4]
  | 1 => [3, 2, 3, 2, 6, 6, 3, 3, 3, 3, 4, 4]
  | 2 => [5, 2, 3, 2, 6, 6, 3, 3, 3, 5, 4, 4]
  | 3 => [5, 2, 3, 2, 6, 6, 3, 3, 7, 5, 4, 4]
  | 4 => [7, 2, 3, 2, 6, 6, 3, 4, 3, 7, 4, 4]
  | 5 => [3, 2, 5, 2, 6, 6, 3, 3, 5, 3, 4, 4]
  | 6 => [7, 2, 3, 2, 6, 6, 3, 4, 3, 7, 4, 4]
  | 7 => [3, 2, 5, 2, 6, 6, 3, 3, 5, 3, 4, 4]
  | 8 => [5, 2, 3, 2, 6, 6, 3, 4, 3, 5, 4, 4]
  | 9 => [3, 2, 3, 2, 6, 6, 3, 3, 3, 3, 4, 4]
  | 10 => [5, 2, 3, 2, 6, 6, 3, 4, 3, 5, 4, 4]
  | 11 => [3, 2, 3, 2, 6, 6, 3, 3, 3, 3, 4, 4]
  | 12 => [5, 2, 3, 2, 6, 6, 3, 3, 3, 5, 4, 4]
  | 13 => [5, 2, 3, 2, 6, 6, 3, 3, 3, 5, 4, 4]
  | 14 => [3, 2, 5, 2, 6, 6, 3, 3, 5, 3, 4, 4]
  | _ => []

/-- Oriented relative configuration; physical reflection is accounted
for by changing the interpretation of a left/right instruction. -/
def vStep (i : Nat) (c : Config) : Option Config :=
  (instr i c.q (c.r 0)).map fun (w,dir,q) =>
    if dir != reflected i then moveR q w c.l c.r else moveL q w c.l c.r

def vRun (i : Nat) : Nat → Config → Option Config
  | 0,c => some c
  | n+1,c => (vStep i c).bind (vRun i n)

/-- At D boundaries every variant is represented just after the
representative's initial D0 move. The scanned zero is now written one. -/
def encode (i : Nat) : Boundary → Config
  | .A l r => ⟨aState i,l,r⟩
  | .D l r => ⟨dState i,tail l,cons (l 0) (cons true r)⟩

def vCost (i : Nat) : Boundary → Nat
  | .A _ r => (costRows i)[2*(r 0).toNat+(r 1).toNat]?.getD 0
  | .D l _ => (costRows i)[4+4*(l 0).toNat+2*(l 1).toNat+(l 2).toNat]?.getD 0

private theorem roster (i : Nat) (hi : i<15) :
  i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 := by omega

private theorem A_case (i : Nat) (hi : i<15) (b c : Bool) (l r : Tape) :
    vRun i (vCost i (.A l (pre [b,c] r))) (encode i (.A l (pre [b,c] r))) =
    (macroStep (.A l (pre [b,c] r))).2.map (encode i) := by
  rcases roster i hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases b <;> cases c <;> rfl

private theorem D_case (i : Nat) (hi : i<15) (a b c : Bool) (l r : Tape) :
    vRun i (vCost i (.D (pre [a,b,c] l) r)) (encode i (.D (pre [a,b,c] l) r)) =
    (macroStep (.D (pre [a,b,c] l) r)).2.map (encode i) := by
  rcases roster i hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases a <;> cases b <;> cases c <;> rfl

/-- Every local macro is an exact finite run, including the fatal branch,
with no constraints on the uninspected parts of either tape. -/
theorem macro_sound (i : Nat) (hi : i<15) (b : Boundary) :
    vRun i (vCost i b) (encode i b) = (macroStep b).2.map (encode i) := by
  cases b with
  | A l r =>
    rw [← split2 r]
    exact A_case i hi (r 0) (r 1) l (drop 2 r)
  | D l r =>
    rw [← split3 l]
    exact D_case i hi (l 0) (l 1) (l 2) (drop 3 l) r

theorem cost_bounds (i : Nat) (hi : i<15) (b : Boundary) :
    2≤vCost i b ∧ vCost i b≤7 := by
  cases b with
  | A l r =>
    rw [← split2 r]
    generalize r 0 = a
    generalize r 1 = b
    rcases roster i hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals cases a <;> cases b <;> simp [vCost,pre,cons,costRows]
  | D l r =>
    rw [← split3 l]
    generalize l 0 = a
    generalize l 1 = b
    generalize l 2 = c
    rcases roster i hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals cases a <;> cases b <;> cases c <;> simp [vCost,pre,cons,costRows]

def commonRoot : Boundary := .A (pre [false,true,false,true] blank) blank

private theorem config_ext (c t : Config) (hq : c.q = t.q)
    (hl : ∀ n, c.l n = t.l n) (hr : ∀ n, c.r n = t.r n) : c = t := by
  cases c; cases t
  simp_all only [Config.mk.injEq]
  exact ⟨trivial, funext hl, funext hr⟩

theorem root_init (i : Nat) (hi : i<15) :
    vRun i (initCost i) (a blank blank) = some (encode i commonRoot) := by
  rcases roster i hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | rfl | (apply congrArg some; apply config_ext)
  all_goals first | rfl | (intro n; cases n <;> rfl)

theorem vRun_add (i n m : Nat) (c : Config) :
    vRun i (n+m) c = (vRun i n c).bind (vRun i m) := by
  induction n generalizing c with
  | zero => simp [vRun]
  | succ n ih => simp [Nat.succ_add,vRun]; cases vStep i c <;> simp [ih]

/-- Variant costs along precisely the original F368 macro itinerary. -/
def totalCost (i : Nat) : Nat → Boundary → Nat
  | 0,_ => 0
  | k+1,b => vCost i b + match (macroStep b).2 with
    | none => 0
    | some t => totalCost i k t

theorem total_sound (i : Nat) (hi : i<15) (k : Nat) (b : Boundary) :
    vRun i (totalCost i k b) (encode i b) = (macroRun k b).2.map (encode i) := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    have hs := macro_sound i hi b
    rcases e : macroStep b with ⟨c,z⟩
    cases z with
    | none => simpa [totalCost,macroRun,e] using hs
    | some t =>
      simp only [e,Option.map_some] at hs
      simp only [totalCost,macroRun,e]
      rw [vRun_add,hs]
      exact ih t

theorem total_lower (i : Nat) (hi : i<15) (k : Nat) (b : Boundary)
    (h : (macroRun k b).2.isSome = true) : 2*k≤totalCost i k b := by
  induction k generalizing b with
  | zero => simp [totalCost]
  | succ k ih =>
    have hb := (cost_bounds i hi b).1
    rcases e : macroStep b with ⟨c,z⟩
    cases z with
    | none => simp [macroRun,e] at h
    | some t =>
      simp only [macroRun,e] at h
      simp only [totalCost,e]
      have ht := ih t h
      omega

theorem total_upper (i : Nat) (hi : i<15) (k : Nat) (b : Boundary) :
    totalCost i k b≤7*k := by
  induction k generalizing b with
  | zero => simp [totalCost]
  | succ k ih =>
    have hb := (cost_bounds i hi b).2
    rcases e : macroStep b with ⟨c,z⟩
    cases z with
    | none => simp [totalCost,e]; omega
    | some t =>
      simp only [totalCost,e]
      have ht := ih t
      omega

def Nonhalt (i : Nat) (c : Config) : Prop := ∀ n, (vRun i n c).isSome = true

theorem macro_iff (i : Nat) (hi : i<15) (b : Boundary) :
    Nonhalt i (encode i b) ↔ ∀ k, (macroRun k b).2.isSome = true := by
  constructor
  · intro h k
    have hn := h (totalCost i k b)
    rw [total_sound i hi k b] at hn
    cases e : (macroRun k b).2 <;> simp [e] at hn ⊢
  · intro h n
    have he := total_lower i hi n b (h n)
    have hs := total_sound i hi n b
    cases e : vRun i n (encode i b) with
    | some c => rfl
    | none =>
      have heq : totalCost i n b = n+(totalCost i n b-n) := by omega
      rw [heq,vRun_add,e] at hs
      have hn := h n
      cases ez : (macroRun n b).2 <;> simp [ez] at hn hs

theorem nonhalt_after (i n : Nat) (c d : Config) (h : vRun i n c = some d) :
    Nonhalt i c ↔ Nonhalt i d := by
  constructor
  · intro h' k
    have hk := h' (n+k)
    rwa [vRun_add,h,Option.bind_some] at hk
  · intro h' k
    have hk := h' k
    have hs : (vRun i (n+k) c).isSome = true := by simpa [vRun_add,h] using hk
    cases e : vRun i k c with
    | some t => rfl
    | none => rw [Nat.add_comm,vRun_add,e] at hs; contradiction

/-- All 15 literal blank-start computations have the same halting verdict. -/
theorem blank_iff (i : Nat) (hi : i<15) :
    Nonhalt i (a blank blank) ↔ ∀ k, (macroRun k commonRoot).2.isSome = true :=
  (nonhalt_after i (initCost i) _ _ (root_init i hi)).trans (macro_iff i hi commonRoot)

theorem all_equivalent (i j : Nat) (hi : i<15) (hj : j<15) :
    Nonhalt i (a blank blank) ↔ Nonhalt j (a blank blank) :=
  (blank_iff i hi).trans (blank_iff j hj).symm

#print axioms macro_sound
#print axioms root_init
#print axioms total_sound
#print axioms blank_iff
#print axioms all_equivalent
/-- A macro itinerary ending exactly at its first fatal branch. -/
inductive Fatal : Nat → Boundary → Prop
  | stop (b : Boundary) (h : (macroStep b).2 = none) : Fatal 1 b
  | next (k : Nat) (b t : Boundary) (h : (macroStep b).2 = some t)
      (ht : Fatal k t) : Fatal (k+1) b

private theorem fatal_exists (k : Nat) (b : Boundary) (h : (macroRun k b).2 = none) :
    ∃ j, Fatal j b := by
  induction k generalizing b with
  | zero => simp [macroRun] at h
  | succ k ih =>
    rcases e : macroStep b with ⟨c,z⟩
    cases z with
    | none => exact ⟨1, .stop b (by simp [e])⟩
    | some t =>
      simp only [macroRun,e] at h
      obtain ⟨j,hj⟩ := ih t h
      exact ⟨j+1,.next j b t (by simp [e]) hj⟩

private theorem terminal_prefix (i : Nat) (hi : i<15) (b : Boundary)
    (h : (macroStep b).2 = none) :
    (vRun i (vCost i b-1) (encode i b)).isSome = true := by
  cases b with
  | A l r =>
    rw [← split2 r] at h
    generalize r 0 = a at h
    generalize r 1 = b at h
    cases a <;> cases b <;> simp [macroStep,pre,cons] at h
  | D l r =>
    rw [← split3 l] at h ⊢
    generalize l 0 = a at h ⊢
    generalize l 1 = b at h ⊢
    generalize l 2 = c at h ⊢
    cases a <;> cases b <;> cases c <;> simp [macroStep,pre,cons] at h
    rcases roster i hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals rfl

/-- Both the fatal query and its immediate predecessor are exact. -/
theorem fatal_exact (i : Nat) (hi : i<15) (k : Nat) (b : Boundary) (h : Fatal k b) :
    vRun i (totalCost i k b) (encode i b) = none ∧
    (vRun i (totalCost i k b-1) (encode i b)).isSome = true ∧
    0 < totalCost i k b := by
  induction h with
  | stop b h =>
    simp only [totalCost,h,Nat.add_zero]
    have hs := macro_sound i hi b
    rw [h] at hs
    exact ⟨hs,terminal_prefix i hi b h,by have := cost_bounds i hi b; omega⟩
  | next k b t h ht ih =>
    have hs := macro_sound i hi b
    rw [h] at hs
    simp only [Option.map_some] at hs
    simp only [totalCost,h]
    constructor
    · rw [vRun_add,hs]; exact ih.1
    · have he : vCost i b+totalCost i k t-1 = vCost i b+(totalCost i k t-1) := by omega
      rw [he,vRun_add,hs]
      exact ⟨ih.2.1,by omega⟩

def blankCost (i k : Nat) : Nat := initCost i+totalCost i k commonRoot

def FirstHalt (i n : Nat) : Prop :=
  vRun i n (a blank blank) = none ∧ (vRun i (n-1) (a blank blank)).isSome = true

theorem fatal_blank_exact (i : Nat) (hi : i<15) (k : Nat) (h : Fatal k commonRoot) :
    FirstHalt i (blankCost i k) := by
  have he := fatal_exact i hi k commonRoot h
  unfold FirstHalt blankCost
  constructor
  · rw [vRun_add,root_init i hi]; exact he.1
  · have e : initCost i+totalCost i k commonRoot-1 = initCost i+(totalCost i k commonRoot-1) := by omega
    rw [e,vRun_add,root_init i hi]; exact he.2.1

private theorem first_unique (i n m : Nat) (hn : FirstHalt i n) (hm : FirstHalt i m) : n=m := by
  rcases Nat.lt_trichotomy n m with h|h|h
  · have e : m-1=n+(m-1-n) := by omega
    have hs := hm.2
    rw [e,vRun_add,hn.1] at hs
    contradiction
  · exact h
  · have e : n-1=m+(n-1-m) := by omega
    have hs := hn.2
    rw [e,vRun_add,hm.1] at hs
    contradiction

/-- Every primitive halting computation has one shared fatal macro itinerary. -/
theorem halt_itinerary (i n : Nat) (hi : i<15) (h : FirstHalt i n) :
    ∃ k, Fatal k commonRoot ∧ n=blankCost i k := by
  cases e : (macroRun n commonRoot).2 with
  | some t =>
    have hl := total_lower i hi n commonRoot (by simp [e])
    have hs := total_sound i hi n commonRoot
    rw [e] at hs
    have hc : vRun i (blankCost i n) (a blank blank) = some (encode i t) := by
      simp [blankCost,vRun_add,root_init i hi,hs]
    have he : blankCost i n = n+(blankCost i n-n) := by unfold blankCost; omega
    rw [he,vRun_add,h.1] at hc
    contradiction
  | none =>
    obtain ⟨j,hj⟩ := fatal_exists n commonRoot e
    exact ⟨j,hj,first_unique i n _ h (fatal_blank_exact i hi j hj)⟩

/-- A pointwise cost dominator of the roster; only three indices are needed
when the shared itinerary halts. -/
def dominator (i : Nat) : Nat :=
  if i == 4 || i == 6 || i == 8 || i == 10 then 6
  else if i == 5 || i == 7 || i == 14 then 7 else 0

theorem dominator_roster (i : Nat) : dominator i=0 ∨ dominator i=6 ∨ dominator i=7 := by
  unfold dominator
  split
  · exact Or.inr (Or.inl rfl)
  · split
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl

private theorem init_dominated (i : Nat) (hi : i<15) : initCost i≤initCost (dominator i) := by
  rcases roster i hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals decide

private theorem cost_dominated (i : Nat) (hi : i<15) (b : Boundary) :
    vCost i b≤vCost (dominator i) b := by
  cases b with
  | A l r =>
    rw [← split2 r]
    generalize r 0 = a
    generalize r 1 = b
    rcases roster i hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals cases a <;> cases b <;> simp [vCost,pre,cons,costRows,dominator]
  | D l r =>
    rw [← split3 l]
    generalize l 0 = a
    generalize l 1 = b
    generalize l 2 = c
    rcases roster i hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals cases a <;> cases b <;> cases c <;> simp [vCost,pre,cons,costRows,dominator]

theorem total_dominated (i : Nat) (hi : i<15) (k : Nat) (b : Boundary) :
    totalCost i k b ≤ totalCost (dominator i) k b := by
  induction k generalizing b with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    have hc := cost_dominated i hi b
    cases e : (macroStep b).2 with
    | none => simpa [totalCost,e] using hc
    | some t =>
      simp only [totalCost,e]
      exact Nat.add_le_add hc (ih t)

theorem first_halt_dominated (i n : Nat) (hi : i<15) (h : FirstHalt i n) :
    ∃ m, FirstHalt (dominator i) m ∧ n≤m := by
  obtain ⟨k,hk,hn⟩ := halt_itinerary i n hi h
  have hd : dominator i<15 := by rcases dominator_roster i with h|h|h <;> omega
  refine ⟨blankCost (dominator i) k,fatal_blank_exact _ hd k hk,?_⟩
  rw [hn]; exact Nat.add_le_add (init_dominated i hi) (total_dominated i hi k commonRoot)

#print axioms fatal_exact
#print axioms halt_itinerary
#print axioms first_halt_dominated

end F368.Equivalence
