import Lean
import Lean.Elab.Tactic.Omega

namespace BB6.Agent2F321Clock

abbrev Tape := List Bool

structure Cfg where
  q : Nat
  dr : Bool
  L : Tape
  R : Tape
deriving DecidableEq, Repr

-- A cut at the head boundary: dr=true reads R, dr=false reads L.
-- All transitions are those of 1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD.
def delta : Nat → Bool → Option (Nat × Bool × Bool)
  | 0, false => some (1,true,true)
  | 0, true => none
  | 1, false => some (2,true,true)
  | 1, true => some (4,false,true)
  | 2, false => some (3,true,false)
  | 2, true => some (5,true,false)
  | 3, false => some (4,true,false)
  | 3, true => some (0,false,false)
  | 4, false => some (5,false,true)
  | 4, true => some (1,false,false)
  | 5, false => some (0,false,true)
  | 5, true => some (3,false,true)
  | _, _ => none

def put (p : Nat) (dr w : Bool) (L R : Tape) : Cfg :=
  if dr then ⟨p,true,w::L,R⟩ else ⟨p,false,L,w::R⟩

def takeCell (blank : Bool) : Tape → Option (Bool × Tape)
  | x::xs => some (x,xs)
  | [] => if blank then some (false,[]) else none

def step (blank : Bool) (c : Cfg) : Option Cfg :=
  if c.dr then do
    let (x,R) ← takeCell blank c.R
    let (p,dr,w) ← delta c.q x
    return put p dr w c.L R
  else do
    let (x,L) ← takeCell blank c.L
    let (p,dr,w) ← delta c.q x
    return put p dr w L c.R

inductive Run (blank : Bool) : Nat → Cfg → Cfg → Prop
  | nil (c) : Run blank 0 c c
  | cons {c d e n} : step blank c = some d → Run blank n d e → Run blank (n+1) c e

theorem Run.trans {blank n m c d e} (h : Run blank n c d) (g : Run blank m d e) :
    Run blank (n+m) c e := by
  induction h with
  | nil => simpa using g
  | @cons c d e n hs hr ih =>
    rw [show n+1+m=(n+m)+1 by omega]
    exact .cons hs (ih g)

def appendTail (c : Cfg) (L R : Tape) : Cfg :=
  ⟨c.q,c.dr,c.L++L,c.R++R⟩

theorem strict_step_append {c d : Cfg} {blank : Bool} (L R : Tape)
    (h : step false c = some d) :
    step blank (appendTail c L R) = some (appendTail d L R) := by
  rcases c with ⟨q,dr,l,r⟩
  cases dr
  · cases l with
    | nil => simp [step,takeCell] at h
    | cons x xs =>
      cases hd : delta q x with
      | none => simp [step,takeCell,hd] at h
      | some t =>
        rcases t with ⟨p,b,w⟩
        cases b <;> simp [step,takeCell,hd,put] at h <;> subst d <;>
          simp [step,takeCell,hd,put,appendTail]
  · cases r with
    | nil => simp [step,takeCell] at h
    | cons x xs =>
      cases hd : delta q x with
      | none => simp [step,takeCell,hd] at h
      | some t =>
        rcases t with ⟨p,b,w⟩
        cases b <;> simp [step,takeCell,hd,put] at h <;> subst d <;>
          simp [step,takeCell,hd,put,appendTail]

theorem strict_run_append {n c d} {blank : Bool} (h : Run false n c d)
    (L R : Tape) : Run blank n (appendTail c L R) (appendTail d L R) := by
  induction h with
  | nil => exact .nil _
  | cons hs hr ih => exact .cons (strict_step_append L R hs) ih

def exec (blank : Bool) : Nat → Cfg → Option Cfg
  | 0,c => some c
  | n+1,c => (step blank c).bind (exec blank n)

theorem exec_sound {blank n c d} (h : exec blank n c = some d) : Run blank n c d := by
  induction n generalizing c with
  | zero => simp [exec] at h; subst d; exact .nil _
  | succ n ih =>
    cases hs : step blank c with
    | none => simp [exec,hs] at h
    | some e => exact .cons hs (ih (by simpa [exec,hs] using h))

def rep (w : Tape) : Nat → Tape
  | 0 => []
  | n+1 => w ++ rep w n

@[simp] theorem rep_zero (w : Tape) : rep w 0 = [] := rfl
@[simp] theorem rep_succ (w : Tape) (n) : rep w (n+1)=w++rep w n := rfl
@[simp] theorem rep_one (w : Tape) : rep w 1 = w := by simp [rep]
theorem rep_add (w : Tape) (a b : Nat) : rep w (a+b)=rep w a++rep w b := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show a+1+b=(a+b)+1 by omega,rep_succ,ih,rep_succ,List.append_assoc]

theorem rep_succ_right (w : Tape) (n : Nat) : rep w (n+1)=rep w n++w := by
  rw [rep_add,rep_one]

theorem rep_mul (w : Tape) (a b : Nat) : rep (rep w a) b = rep w (a*b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [rep_succ,ih,Nat.mul_succ,Nat.add_comm (a*b),rep_add]

theorem rep_rot (u v : Tape) (n : Nat) :
    rep (u++v) n ++ u = u ++ rep (v++u) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [rep_succ,rep_succ,List.append_assoc,ih]
    simp only [List.append_assoc]

theorem sweepR {blank q k} {b w : Tape}
    (h : Run false k ⟨q,true,[],b⟩ ⟨q,true,w,[]⟩) (n : Nat) (L R : Tape) :
    Run blank (k*n) ⟨q,true,L,rep b n++R⟩ ⟨q,true,rep w n++L,R⟩ := by
  induction n generalizing L with
  | zero => simp; exact .nil _
  | succ n ih =>
    have h1 := strict_run_append (blank:=blank) h L (rep b n++R)
    have h2 := ih (w++L)
    have h3 := h1.trans h2
    rw [rep_succ b,rep_succ_right w,Nat.mul_succ,Nat.add_comm (k*n)]
    simpa [appendTail,List.append_assoc] using h3

theorem sweepL {blank q k} {b w : Tape}
    (h : Run false k ⟨q,false,b,[]⟩ ⟨q,false,[],w⟩) (n : Nat) (L R : Tape) :
    Run blank (k*n) ⟨q,false,rep b n++L,R⟩ ⟨q,false,L,rep w n++R⟩ := by
  induction n generalizing R with
  | zero => simp; exact .nil _
  | succ n ih =>
    have h1 := strict_run_append (blank:=blank) h (rep b n++L) R
    have h2 := ih (w++R)
    have h3 := h1.trans h2
    rw [rep_succ b,rep_succ_right w,Nat.mul_succ,Nat.add_comm (k*n)]
    simpa [appendTail,List.append_assoc] using h3

theorem shiftC {blank} (n : Nat) (L R : Tape) :
    Run blank (4*n) ⟨2,true,L,rep [false,true] n++R⟩
      ⟨2,true,rep [true,true] n++L,R⟩ :=
  sweepR (exec_sound (by decide)) n L R

theorem shiftE {blank} (n : Nat) (L R : Tape) :
    Run blank (2*n) ⟨4,false,rep [true,true] n++L,R⟩
      ⟨4,false,L,rep [true,false] n++R⟩ :=
  sweepL (exec_sound (by decide)) n L R

theorem shiftB {blank} (n : Nat) (L R : Tape) :
    Run blank (2*n) ⟨1,false,rep [true,true] n++L,R⟩
      ⟨1,false,L,rep [false,true] n++R⟩ :=
  sweepL (exec_sound (by decide)) n L R

-- Counted version of upstream rdefs[1]. The one-cycle proof touches
-- only the leading zero and one 10 tile, leaving arbitrary tails intact.
theorem iterE {blank} (n a : Nat) (L R : Tape) :
    Run blank (4*n) ⟨4,true,false::(rep [false,true] a++L),rep [true,false] n++R⟩
      ⟨4,true,false::(rep [false,true] (a+n)++L),R⟩ := by
  induction n generalizing a with
  | zero => simp; exact .nil _
  | succ n ih =>
    have h0 : Run false 4 ⟨4,true,[false],[true,false]⟩
      ⟨4,true,[false,false,true],[]⟩ := exec_sound (by decide)
    have h1 := strict_run_append (blank:=blank) h0 (rep [false,true] a++L) (rep [true,false] n++R)
    have h2 := ih (a+1)
    have h12 := h1.trans h2
    simpa [appendTail,rep_succ,List.append_assoc,Nat.mul_succ,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h12

#print axioms shiftC
#print axioms shiftE
#print axioms shiftB
#print axioms iterE
end BB6.Agent2F321Clock
