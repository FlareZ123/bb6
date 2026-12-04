import Std

namespace H369Separator

inductive Mode where
  | A | B | C | D | E | F
  deriving DecidableEq, Repr
open Mode

/-- Binary stack, nearest bit least significant; absent cells are zero. -/
def push (b n : Nat) := 2*n+b
def hd (n : Nat) := n%2
def tl (n : Nat) := n/2
@[simp] theorem hd0 : hd 0 = 0 := rfl
@[simp] theorem tl0 : tl 0 = 0 := rfl
@[simp] theorem hd_push0 (n : Nat) : hd (push 0 n) = 0 := by unfold hd push; omega
@[simp] theorem hd_push1 (n : Nat) : hd (push 1 n) = 1 := by unfold hd push; omega
@[simp] theorem tl_push0 (n : Nat) : tl (push 0 n) = n := by unfold tl push; omega
@[simp] theorem tl_push1 (n : Nat) : tl (push 1 n) = n := by unfold tl push; omega
theorem hd_lt (n : Nat) : hd n < 2 := by unfold hd; omega
@[simp] theorem hd_push_hd (x n : Nat) : hd (push (hd x) n) = hd x := by have := hd_lt x; unfold hd push; omega
@[simp] theorem tl_push_hd (x n : Nat) : tl (push (hd x) n) = n := by have := hd_lt x; unfold push tl; omega
@[simp] theorem push_hd_tl (n : Nat) : push (hd n) (tl n) = n := by unfold push hd tl; omega
@[simp] theorem push00 : push 0 0 = 0 := rfl

def zeros : Nat → Nat → Nat
  | 0,n => n
  | k+1,n => push 0 (zeros k n)
def ones : Nat → Nat → Nat
  | 0,n => n
  | k+1,n => push 1 (ones k n)
@[simp] theorem zeros_zero (n) : zeros 0 n = n := rfl
@[simp] theorem zeros_succ (k n) : zeros (k+1) n = push 0 (zeros k n) := rfl
@[simp] theorem ones_zero (n) : ones 0 n = n := rfl
@[simp] theorem ones_succ (k n) : ones (k+1) n = push 1 (ones k n) := rfl

structure Raw where
  q : Mode
  l : Nat
  r : Nat
  deriving DecidableEq, Repr

def goR (q : Mode) (w : Nat) (l r : Nat) : Raw := ⟨q,push (hd r) (push w (tl l)),tl r⟩
def goL (q : Mode) (w : Nat) (l r : Nat) : Raw := ⟨q,tl l,push w r⟩
/-- H369, with F1 undefined. -/
def rawStep (s : Raw) : Option Raw :=
  match s.q, hd s.l with
  | A,0 => some (goR B 1 s.l s.r)
  | A,_ => some (goR C 0 s.l s.r)
  | B,0 => some (goL C 1 s.l s.r)
  | B,_ => some (goR E 1 s.l s.r)
  | C,0 => some (goL E 0 s.l s.r)
  | C,_ => some (goL D 0 s.l s.r)
  | D,0 => some (goL C 1 s.l s.r)
  | D,_ => some (goL D 0 s.l s.r)
  | E,0 => some (goR A 0 s.l s.r)
  | E,_ => some (goR F 0 s.l s.r)
  | F,0 => some (goR A 1 s.l s.r)
  | F,_ => none

def run : Nat → Raw → Option Raw
  | 0,s => some s
  | n+1,s => (rawStep s).bind (run n)

/-- Left digit d represents 0^(d/3+1) 1^(d%3+1). -/
def encL : List Nat → Nat
  | [] => 0
  | d::ds => zeros (d/3+1) (ones (d%3+1) (encL ds))
/-- Right digit k represents 0^k 1. -/
def encU : List Nat → Nat
  | [] => 0
  | k::ks => zeros k (push 1 (encU ks))
@[simp] theorem encL_nil : encL [] = 0 := rfl
@[simp] theorem encU_nil : encU [] = 0 := rfl
@[simp] theorem encL_cons (d : Nat) (ds : List Nat) : encL (d::ds) = zeros (d/3+1) (ones (d%3+1) (encL ds)) := rfl
@[simp] theorem encU_cons (k : Nat) (ks : List Nat) : encU (k::ks) = zeros k (push 1 (encU ks)) := rfl
@[simp] theorem hd_encL (ds : List Nat) : hd (encL ds) = 0 := by cases ds <;> simp

@[simp] theorem push0_tl_encL (l : List Nat) : push 0 (tl (encL l)) = encL l := by
  have h := push_hd_tl (encL l)
  rw [hd_encL] at h
  exact h

def right (q : Mode) (l r : Nat) : Raw := ⟨q,push (hd r) l,tl r⟩
structure State where
  q : Mode
  l : List Nat
  u : List Nat
  deriving DecidableEq, Repr

def decode (s : State) : Raw :=
  match s.q with
  | B | D => ⟨s.q,encL s.l,encU s.u⟩
  | E => right E (push 1 (push 1 (encL s.l))) (encU s.u)
  | q => right q (encL s.l) (encU s.u)

def inc : List Nat → List Nat
  | [] => []
  | a::as => (a+3)::as
@[simp] theorem encL_inc (l : List Nat) : encL (inc l) = push 0 (encL l) := by
  cases l with
  | nil => rfl
  | cons a as =>
    have h1 : (a+3)/3 = a/3+1 := by omega
    have h2 : (a+3)%3 = a%3 := by omega
    simp [inc,h1,h2]

/-- Exact deterministic local transducer, including the primitive clock. -/
def next (s : State) : Option (Nat × State) :=
  let ⟨q,l,u⟩ := s
  let out k q l u := some (k,State.mk q l u)
  match q with
  | A => match u with
    | [] => out 3 D l [1]
    | 0::us => out 1 C (inc l) us
    | 1::us => out 2 E l us
    | (k+2)::us => out 3 D l (1::k::us)
  | B | D => match l with
    | [] => out 5 E [] u
    | 0::ls => out 2 D ls (1::u)
    | 1::ls => out 3 D ls (2::u)
    | 2::ls => out 4 D ls (3::u)
    | 3::ls => out 5 C (0::inc ls) u
    | 4::ls => out 5 C (0::0::ls) u
    | 5::ls => out 5 C (0::1::ls) u
    | (k+6)::ls => out 5 E (k::ls) u
  | C => match u with
    | [] => out 2 A l []
    | 0::[] => out 1 D l []
    | 0::(y::ys) => out 1 D l ((y+1)::ys)
    | 1::us => out 4 E l us
    | (k+2)::us => out 5 D l (1::k::us)
  | E => match u with
    | [] => out 1 A (1::l) []
    | 0::us => out 1 F (1::l) us
    | 1::us => out 2 C (4::l) us
    | 2::us => out 3 E (1::l) us
    | (k+3)::us => out 7 D l (2::1::k::us)
  | F => match u with
    | [] => out 5 D l [2]
    | 0::us => none
    | 1::us => out 2 C (0::l) us
    | 2::[] => out 4 A (2::l) []
    | 2::0::us => out 4 F (2::l) us
    | 2::1::us => out 5 C (5::l) us
    | 2::2::us => out 6 E (2::l) us
    | 2::(k+3)::us => out 7 D (2::l) (1::k::us)
    | (k+3)::us => out 5 D l (2::k::us)

/-- The newly extracted left-alphabet invariant. -/
def allowed (d : Nat) : Prop := d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 5
def Inv (s : State) : Prop := (s.q = A → s.u = []) ∧ ∀ d ∈ s.l, allowed d

def start : State := ⟨A,[],[]⟩
theorem start_inv : Inv start := by simp [Inv,start]

theorem inv_step (s t : State) (k : Nat) (hs : Inv s) (h : next s = some (k,t)) : Inv t := by
  rcases s with ⟨q,l,u⟩
  rcases hs with ⟨ha,hl⟩
  cases q
  · have hu : u = [] := ha rfl
    subst u
    simp [next] at h
    rcases h with ⟨rfl,rfl⟩
    exact ⟨by simp,hl⟩
  all_goals
    simp only [next] at h
    repeat' first | split at h | (simp at h; done)
    all_goals
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩
      simp_all [Inv,allowed]

theorem next_sound (s t : State) (k : Nat) (hs : Inv s) (h : next s = some (k,t)) :
    0 < k ∧ run k (decode s) = some (decode t) := by
  rcases s with ⟨q,l,u⟩
  rcases hs with ⟨ha,hl⟩
  cases q
  · have hu : u = [] := ha rfl
    subst u
    simp [next] at h
    rcases h with ⟨rfl,rfl⟩
    simp [decode,right,run,rawStep,goR,goL]
  all_goals
    simp only [next] at h
    repeat' first | split at h | (simp at h; done)
    all_goals
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩
      try simp_all [allowed]
      all_goals simp [decode,right,run,rawStep,goR,goL]

theorem none_sound (s : State) (h : next s = none) : rawStep (decode s) = none := by
  rcases s with ⟨q,l,u⟩
  cases q <;> simp only [next] at h
  all_goals
    repeat' first | split at h | (simp at h; done)
    all_goals simp [decode,right,rawStep,goL,goR]

/-- The clock is preserved under composition. -/
theorem run_add (a b : Nat) (s : Raw) : run (a+b) s = (run a s).bind (run b) := by
  induction a generalizing s with
  | zero => simp [run]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [run]
    cases rawStep s with
    | none => rfl
    | some t => exact ih t

theorem run_prefix (a b : Nat) (s t : Raw) (h : run (a+b) s = some t) :
    ∃ u, run a s = some u := by
  rw [run_add] at h
  cases e : run a s with
  | none => simp [e] at h
  | some u => exact ⟨u,rfl⟩

inductive Reach : Nat → State → Prop where
  | root : Reach 0 start
  | step {n k s t} : Reach n s → next s = some (k,t) → Reach (n+k) t

theorem reach_sound {n s} (h : Reach n s) : Inv s ∧ run n (decode start) = some (decode s) := by
  induction h with
  | root => exact ⟨start_inv,rfl⟩
  | step _ hn ih =>
    refine ⟨inv_step _ _ _ ih.1 hn,?_⟩
    rw [run_add,ih.2]
    exact (next_sound _ _ _ ih.1 hn).2

/-- n is the number of ordinary instructions before the first undefined instruction. -/
def RawHalt (n : Nat) (s : Raw) : Prop := run n s ≠ none ∧ run (n+1) s = none

theorem rawHalt_after {n k s t} (h : RawHalt n s) (hr : run k s = some t) :
    k ≤ n ∧ RawHalt (n-k) t := by
  have hk : k ≤ n := by
    by_cases hn : k ≤ n
    · exact hn
    exfalso
    have e : k = (n+1)+(k-(n+1)) := by omega
    obtain ⟨u,hu⟩ := run_prefix (n+1) (k-(n+1)) s t (e ▸ hr)
    rw [h.2] at hu
    contradiction
  refine ⟨hk, ?_⟩
  have en : n = k+(n-k) := by omega
  have es : n+1 = k+(n-k+1) := by omega
  constructor
  · intro hn
    apply h.1
    rw [en,run_add,hr,Option.bind_some,hn]
  · have hh := h.2
    rw [es,run_add,hr,Option.bind_some] at hh
    exact hh

/-- An exact-clock macro execution which ends at the missing instruction. -/
inductive MacroHalt : Nat → State → Prop where
  | stop {s} : next s = none → MacroHalt 0 s
  | step {s t k n} : next s = some (k,t) → MacroHalt n t → MacroHalt (k+n) s

theorem macroHalt_sound {n s} (hs : Inv s) (h : MacroHalt n s) : RawHalt n (decode s) := by
  induction h with
  | stop h => exact ⟨by simp [run],by simp [run,none_sound _ h]⟩
  | @step s t k n ht _ ih =>
    have hrun := (next_sound s t k hs ht).2
    have hh := ih (inv_step s t k hs ht)
    constructor
    · rw [run_add,hrun,Option.bind_some]
      exact hh.1
    · rw [Nat.add_assoc,run_add,hrun,Option.bind_some]
      exact hh.2

theorem macroHalt_complete (n : Nat) (s : State) (hs : Inv s) (h : RawHalt n (decode s)) : MacroHalt n s := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    cases e : next s with
    | none =>
      have hn : n = 0 := by
        by_cases hn : n = 0
        · exact hn
        exfalso
        obtain ⟨m,rfl⟩ : ∃ m, n=m+1 := ⟨n-1,by omega⟩
        exact h.1 (by simp [run,none_sound _ e])
      subst n
      exact .stop e
    | some x =>
      obtain ⟨k,t⟩ := x
      have ⟨hp,hr⟩ := next_sound s t k hs e
      have ⟨hk,hh⟩ := rawHalt_after h hr
      have hm := ih (n-k) (by omega) t (inv_step s t k hs e) hh
      have he : n = k+(n-k) := by omega
      rw [he]
      exact .step e hm

theorem exact_clock (n : Nat) : RawHalt n (decode start) ↔ MacroHalt n start :=
  ⟨macroHalt_complete n start start_inv, macroHalt_sound start_inv⟩

#print axioms exact_clock
#print axioms reach_sound
end H369Separator
