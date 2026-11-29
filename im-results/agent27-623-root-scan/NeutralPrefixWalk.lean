import Lean

/-! Exact uniform prefix threshold for the ternary drain of #623.
The generic core is independent of the Turing-machine implementation. -/
namespace BB6.Agent27NeutralPrefix

inductive Digit where | z | o | t
  deriving DecidableEq, Repr
inductive Carry where | neg | zero | pos
  deriving DecidableEq, Repr

def Digit.val : Digit → Nat | .z => 0 | .o => 1 | .t => 2
def Carry.val : Carry → Int | .neg => -1 | .zero => 0 | .pos => 1

structure Ref where
  h : Int
  c : Carry
  q : Nat
  deriving DecidableEq, Repr
structure Act where
  a : Nat
  c : Carry
  q : Nat
  deriving DecidableEq, Repr

/-- Reference reduction: ignore the zero-budget exception. -/
def rstep (s : Ref) (x : Digit) : Ref :=
  match s.c, x with
  | .neg, .z => ⟨s.h-1, .zero, s.q+2⟩
  | .neg, .o => ⟨s.h+1, .neg, s.q⟩
  | .neg, .t => ⟨s.h-1, .zero, s.q+4⟩
  | .zero, .z => ⟨s.h+1, .neg, s.q⟩
  | .zero, .o => ⟨s.h-1, .zero, s.q+4⟩
  | .zero, .t => ⟨s.h-1, .pos, s.q+2⟩
  | .pos, .z => ⟨s.h-1, .zero, s.q+4⟩
  | .pos, .o => ⟨s.h-1, .pos, s.q+2⟩
  | .pos, .t => ⟨s.h+1, .zero, s.q⟩

def up (s : Act) (c : Carry) : Option Act := some ⟨s.a+1,c,s.q⟩
def down1 (s : Act) (c : Carry) : Option Act :=
  if s.a=0 then none else some ⟨s.a-1,c,s.q+4⟩
def down2 (s : Act) (c z : Carry) : Option Act :=
  if s.a=0 then some ⟨0,z,s.q+1⟩ else some ⟨s.a-1,c,s.q+2⟩

/-- Actual reduction, including both zero-budget exceptions. -/
def astep (s : Act) (x : Digit) : Option Act :=
  match s.c, x with
  | .neg, .z => down2 s .zero .neg
  | .neg, .o => up s .neg
  | .neg, .t => down1 s .zero
  | .zero, .z => up s .neg
  | .zero, .o => down1 s .zero
  | .zero, .t => down2 s .pos .zero
  | .pos, .z => down1 s .zero
  | .pos, .o => down2 s .pos .zero
  | .pos, .t => up s .zero

/-- Nonnegative shifted reference height. -/
def Good (s : Ref) : Prop := 0 ≤ s.h + s.c.val

/-- The only possible discrepancy is a pending zero-budget residue-two
pair: reference height -1/carry +1, actual height 0/carry 0, charge -1. -/
def Related (s : Ref) (t : Act) : Prop :=
  Good s ∧ ((0 ≤ s.h ∧ (t.a : Int)=s.h ∧ t.c=s.c ∧ t.q=s.q) ∨
    (s.h = -1 ∧ s.c=.pos ∧ t.a=0 ∧ t.c=.zero ∧ t.q+1=s.q))

def raise (s : Ref) : Ref := {s with h:=s.h+1}

theorem rstep_raise (s : Ref) (x : Digit) : rstep (raise s) x = raise (rstep s x) := by
  rcases s with ⟨h,c,q⟩
  cases c <;> cases x <;> simp [rstep,raise] <;> omega

theorem good_raise {s : Ref} (h : Good s) : Good (raise s) := by
  unfold Good raise at *
  dsimp
  omega

theorem step_preserves {s : Ref} {t : Act} {x : Digit}
    (hr : Related s t) (hg : Good (rstep s x)) :
    ∃ u, astep t x = some u ∧ Related (rstep s x) u := by
  rcases s with ⟨h,c,q⟩
  rcases t with ⟨a,ac,aq⟩
  rcases hr with ⟨hs,hr|hr⟩
  · rcases hr with ⟨hh,ha,hc,hq⟩
    dsimp at hh ha hc hq
    subst ac; subst aq
    by_cases hz : a=0
    · subst a
      have h0 : h=0 := by omega
      subst h
      cases c <;> cases x <;> simp [Good,Carry.val,rstep] at hs hg
      all_goals
        simp [astep,up,down1,down2,Related,Good,Carry.val,rstep]
    · cases c <;> cases x <;> simp [Good,Carry.val,rstep] at hs hg
      all_goals
        simp [astep,up,down1,down2,hz,Related,Good,Carry.val,rstep]
        omega
  · rcases hr with ⟨hh,hc,ha,hac,hq⟩
    dsimp at hh hc ha hac hq
    subst h; subst c; subst a; subst ac
    cases x <;> simp [Good,Carry.val,rstep] at hg
    simp [astep,up,down1,down2,Related,Good,Carry.val,rstep]
    omega

/-- A first crossing of the floor at h+c=0 kills one of two adjacent
starting budgets; the doubled downward edge needs the higher budget. -/
theorem first_crossing {s : Ref} {t u : Act} {x : Digit}
    (ht : Related s t) (hu : Related (raise s) u) (hb : ¬Good (rstep s x)) :
    astep t x = none ∨ astep u x = none := by
  rcases s with ⟨h,c,q⟩
  rcases t with ⟨a,ac,aq⟩
  rcases u with ⟨b,bc,bq⟩
  rcases ht with ⟨hs,ht|ht⟩ <;> rcases hu with ⟨_,hu|hu⟩
  all_goals
    simp [raise] at hu
  · rcases ht with ⟨hh,ha,hc,hq⟩
    rcases hu with ⟨hh',ha',hc',hq'⟩
    dsimp at hh ha hc hq hh' ha' hc' hq'
    subst ac; subst aq; subst bc; subst bq
    cases c <;> cases x <;>
      simp [Good,Carry.val,rstep] at hs hb <;>
      simp [astep,up,down1,down2] <;> omega
  · rcases ht with ⟨hh,ha,hc,hq⟩
    dsimp at hh
    omega
  · rcases ht with ⟨hh,hc,ha,hac,hq⟩
    rcases hu with ⟨hh',ha',hc',hq'⟩
    dsimp at hh hc ha hac hq
    subst h; subst c; subst a; subst ac; subst bc; subst bq
    cases x <;> simp [Good,Carry.val,rstep] at hb <;>
      simp [astep,up,down1,down2] <;> omega
  · rcases ht with ⟨hh,hc,ha,hac,hq⟩
    dsimp at hh
    omega

def safe : List Digit → Ref → Prop
  | [],s => Good s
  | x::xs,s => Good s ∧ safe xs (rstep s x)

def refRun : List Digit → Ref → Ref
  | [],s => s
  | x::xs,s => refRun xs (rstep s x)

def actRun : List Digit → Act → Option Act
  | [],s => some s
  | x::xs,s => (astep s x).bind (actRun xs)

theorem safe_head (w : List Digit) (s : Ref) : safe w s → Good s := by
  cases w with
  | nil => exact id
  | cons _ _ => exact And.left

theorem safe_simulates (w : List Digit) (s : Ref) (t : Act)
    (hr : Related s t) (hs : safe w s) :
    ∃ u, actRun w t = some u ∧ Related (refRun w s) u := by
  induction w generalizing s t with
  | nil => exact ⟨t,rfl,hr⟩
  | cons x xs ih =>
    obtain ⟨u,he,hr'⟩ := step_preserves hr (safe_head _ _ hs.2)
    obtain ⟨v,hv,hv'⟩ := ih _ _ hr' hs.2
    exact ⟨v,by simp [actRun,he,hv],hv'⟩

/-- The two neighboring budget tests are jointly complete for the floor. -/
theorem unsafe_aborts (w : List Digit) (s : Ref) (t u : Act)
    (ht : Related s t) (hu : Related (raise s) u) (hb : ¬safe w s) :
    actRun w t = none ∨ actRun w u = none := by
  induction w generalizing s t u with
  | nil => exact False.elim (hb ht.1)
  | cons x xs ih =>
    by_cases hg : Good (rstep s x)
    · obtain ⟨v,he,hv⟩ := step_preserves ht hg
      obtain ⟨v',he',hv'⟩ := step_preserves hu (by rw [rstep_raise]; exact good_raise hg)
      rw [rstep_raise] at hv'
      have hb' : ¬safe xs (rstep s x) := fun h => hb ⟨ht.1,h⟩
      simpa [actRun,he,he'] using ih _ _ _ hv hv' hb'
    · rcases first_crossing ht hu hg with h|h
      · left; simp [actRun,h]
      · right; simp [actRun,h]

/-- Reference paths commute with translations of their first coordinate. -/
def shift (n : Nat) (s : Ref) : Ref := {s with h:=s.h+(n:Int)}

theorem rstep_shift (n : Nat) (s : Ref) (x : Digit) :
    rstep (shift n s) x = shift n (rstep s x) := by
  rcases s with ⟨h,c,q⟩
  cases c <;> cases x <;> simp [rstep,shift] <;> omega

theorem refRun_shift (n : Nat) (w : List Digit) (s : Ref) :
    refRun w (shift n s) = shift n (refRun w s) := by
  induction w generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [refRun,rstep_shift,ih]

theorem good_shift {s : Ref} (n : Nat) (h : Good s) : Good (shift n s) := by
  simp [Good,shift] at *
  omega

theorem safe_shift (n : Nat) (w : List Digit) (s : Ref) (h : safe w s) :
    safe w (shift n s) := by
  induction w generalizing s with
  | nil => exact good_shift n h
  | cons x xs ih => exact ⟨good_shift n h.1,by rw [rstep_shift]; exact ih _ h.2⟩

theorem step_lower (s : Ref) (x : Digit) : s.h-1 ≤ (rstep s x).h := by
  rcases s with ⟨h,c,q⟩
  cases c <;> cases x <;> simp [rstep] <;> omega

theorem safe_large (w : List Digit) (s : Ref) (h : (w.length:Int)+1 ≤ s.h) :
    safe w s := by
  induction w generalizing s with
  | nil =>
    have hc : -1 ≤ s.c.val := by cases s.c <;> decide
    change Good s
    unfold Good
    simp at h
    omega
  | cons x xs ih =>
    have hc : -1 ≤ s.c.val := by cases s.c <;> decide
    have hg : Good s := by unfold Good; omega
    refine ⟨hg,ih (rstep s x) ?_⟩
    have hl := step_lower s x
    simp only [List.length_cons] at h
    omega

def rstart (a : Nat) : Ref := ⟨a,.zero,0⟩
def astart (a : Nat) : Act := ⟨a,.zero,0⟩

theorem start_related (a : Nat) : Related (rstart a) (astart a) := by
  simp [Related,Good,rstart,astart,Carry.val]

theorem raise_start (a : Nat) : raise (rstart a) = rstart (a+1) := by
  simp [raise,rstart]

theorem shift_start (a n : Nat) : shift n (rstart a) = rstart (a+n) := by
  simp [shift,rstart]

theorem safe_monotone (w : List Digit) (A a : Nat) (ha : A≤a)
    (hs : safe w (rstart A)) : safe w (rstart a) := by
  have h := safe_shift (a-A) w (rstart A) hs
  rw [shift_start,show A+(a-A)=a by omega] at h
  exact h

theorem start_floor_iff (w : List Digit) (A : Nat) :
    safe w (rstart A) ↔ actRun w (astart A) ≠ none ∧ actRun w (astart (A+1)) ≠ none := by
  constructor
  · intro hs
    obtain ⟨u,hu,_⟩ := safe_simulates w _ _ (start_related A) hs
    obtain ⟨v,hv,_⟩ := safe_simulates w _ _ (start_related (A+1))
      (safe_monotone w A (A+1) (by omega) hs)
    simp [hu,hv]
  · rintro ⟨h0,h1⟩
    by_cases hb : safe w (rstart A)
    · exact hb
    exfalso
    have h := unsafe_aborts w (rstart A) (astart A) (astart (A+1))
      (start_related A) (by rw [raise_start]; exact start_related (A+1)) hb
    rcases h with h|h
    · exact h0 h
    · exact h1 h


end BB6.Agent27NeutralPrefix
