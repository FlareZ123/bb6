namespace F368
inductive Q where | A | B | C | D | E | F deriving DecidableEq, Repr
open Q
abbrev Tape := Nat → Bool
def cons (b : Bool) (t : Tape) : Tape
  | 0 => b
  | n+1 => t n
def tail (t : Tape) : Tape := fun n => t (n+1)
def pre (bits : List Bool) (t : Tape) : Tape := bits.foldr cons t
structure Config where
  q : Q
  l : Tape
  r : Tape
def moveR (q : Q) (b : Bool) (l r : Tape) : Config := ⟨q,cons b l,tail r⟩
def moveL (q : Q) (b : Bool) (l r : Tape) : Config := ⟨q,tail l,cons (l 0) (cons b (tail r))⟩
def step (c : Config) : Option Config :=
  let ⟨q,l,r⟩ := c
  match q,r 0 with
  | A,false => some (moveR B true l r)
  | A,true => some (moveR C false l r)
  | B,false => some (moveL A false l r)
  | B,true => some (moveR A false l r)
  | C,false => some (moveL D false l r)
  | C,true => some (moveR A false l r)
  | D,false => some (moveL E true l r)
  | D,true => none
  | E,false => some (moveL F false l r)
  | E,true => some (moveL B true l r)
  | F,false => some (moveL A true l r)
  | F,true => some (moveL D true l r)
def run : Nat → Config → Option Config
  | 0,c => some c
  | n+1,c => (step c).bind (run n)
def a (l r : Tape) : Config := ⟨A,l,r⟩
def d (l r : Tape) : Config := ⟨D,l,cons false r⟩
def blank : Tape := fun _ => false

theorem A1 (l r : Tape) (b : Bool) : run 2 (a l (pre [b,true] r)) = some (a (pre [false,!b] l) r) := by cases b <;> rfl
theorem A00 (l r : Tape) : run 4 (a l (pre [false,false] r)) = some (d l (cons false r)) := rfl
theorem A10 (l r : Tape) : run 2 (a l (pre [true,false] r)) = some (d l (cons false r)) := rfl
theorem D010 (l r : Tape) : run 3 (d (pre [false,true,false] l) r) = some (d l (pre [true,false,true] r)) := rfl
theorem D011 (l r : Tape) : run 4 (d (pre [false,true,true] l) r) = none := rfl
theorem D100 (l r : Tape) : run 7 (d (pre [true,false,false] l) r) = some (d l (pre [false,true,true] r)) := rfl
theorem D101 (l r : Tape) : run 5 (d (pre [true,false,true] l) r) = some (d l (pre [false,true,true] r)) := rfl
theorem D00 (l r : Tape) (b : Bool) : run 7 (d (pre [false,false,b] l) r) = some (a (pre [false,true,false,!b] l) r) := by cases b <;> rfl
theorem D11 (l r : Tape) : run 5 (d (pre [true,true] l) r) = some (a (pre [false,false,false] l) r) := rfl

theorem run_add (n m : Nat) (c : Config) : run (n+m) c = (run n c).bind (run m) := by
  induction n generalizing c with
  | zero => simp [run]
  | succ n ih => simp [Nat.succ_add,run]; cases step c <;> simp [ih]

def dBlock (b : Bool) : List Bool := [false,true,false,true,false,b]
def rBlock : List Bool := [false,true,true,true,false,true]
def aBlock : List Bool := [false,true,false,false,false,true]
-- The six-cell block sweep is independent of the unread tape tails.
theorem Dblock (l r : Tape) (b : Bool) : run (if b then 8 else 10) (d (pre (dBlock b) l) r) = some (d l (pre rBlock r)) := by cases b <;> rfl
theorem Ablock (l r : Tape) : run 6 (a l (pre rBlock r)) = some (a (pre aBlock l) r) := rfl

def blocks (w : List Bool) : List Bool := w.flatMap dBlock
def repeats (w : List Bool) (n : Nat) : List Bool := (List.replicate n w).flatten
def cost (w : List Bool) : Nat := (w.map (fun b => if b then 8 else 10)).sum

theorem pre_append (u v : List Bool) (t : Tape) : pre (u++v) t = pre u (pre v t) := by induction u <;> simp [pre, *]

theorem repeats_comm (w : List Bool) (n : Nat) : repeats w n ++ w = w ++ repeats w n := by
  induction n with
  | zero => simp [repeats]
  | succ n ih =>
    simp only [repeats,List.replicate_succ,List.flatten_cons] at *
    rw [List.append_assoc,ih]

theorem Dblocks (w : List Bool) (l r : Tape) : run (cost w) (d (pre (blocks w) l) r) = some (d l (pre (repeats rBlock w.length) r)) := by
  induction w generalizing l r with
  | nil => rfl
  | cons b w ih =>
    simp only [cost,List.map_cons,List.sum_cons,blocks,List.flatMap_cons,pre_append]
    rw [run_add]
    rw [Dblock]
    simp only [Option.bind_some]
    have h := ih l (pre rBlock r)
    change run (cost w) (d (pre (blocks w) l) (pre rBlock r)) = _
    rw [h]
    congr 2
    rw [← pre_append, repeats_comm]
    rfl

theorem Ablocks (n : Nat) (l r : Tape) : run (6*n) (a l (pre (repeats rBlock n) r)) = some (a (pre (repeats aBlock n) l) r) := by
  induction n generalizing l r with
  | zero => rfl
  | succ n ih =>
    simp only [Nat.mul_succ,Nat.add_comm (6*n) 6,repeats,List.replicate_succ,List.flatten_cons,pre_append]
    rw [run_add,Ablock]
    simp only [Option.bind_some]
    have h := ih (pre aBlock l) r
    change run (6*n) (a (pre aBlock l) (pre (repeats rBlock n) r)) = _
    rw [h]
    congr 2
    rw [← pre_append,repeats_comm]
    rw [pre_append]
    rfl

-- Macro boundary D stores its right tail, omitting the known scanned zero.
inductive Boundary where
  | A (l r : Tape)
  | D (l r : Tape)

def Boundary.config : Boundary → Config
  | .A l r => a l r
  | .D l r => d l r

def drop (n : Nat) (t : Tape) : Tape := fun i => t (i+n)

theorem split2 (t : Tape) : pre [t 0,t 1] (drop 2 t) = t := by
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => rfl
    | succ n => rfl

theorem split3 (t : Tape) : pre [t 0,t 1,t 2] (drop 3 t) = t := by
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ n => rfl

def macroStep : Boundary → Nat × Option Boundary
  | .A l r =>
    if r 1 then (2,some (.A (pre [false,!(r 0)] l) (drop 2 r)))
    else (if r 0 then 2 else 4,some (.D l (cons false (drop 2 r))))
  | .D l r =>
    match l 0,l 1,l 2 with
    | false,true,false => (3,some (.D (drop 3 l) (pre [true,false,true] r)))
    | false,true,true => (4,none)
    | true,false,b => (if b then 5 else 7,some (.D (drop 3 l) (pre [false,true,true] r)))
    | false,false,b => (7,some (.A (pre [false,true,false,!b] (drop 3 l)) r))
    | true,true,_ => (5,some (.A (pre [false,false,false] (drop 2 l)) r))

theorem macro_sound (b : Boundary) : run (macroStep b).1 b.config = (macroStep b).2.map Boundary.config := by
  cases b with
  | A l r =>
    have h := split2 r
    cases h0 : r 0 <;> cases h1 : r 1 <;>
      simp only [h0,h1] at h <;>
      simp [macroStep,h0,h1,Boundary.config] <;>
      rw [← h] <;> rfl
  | D l r =>
    have h := split3 l
    cases h0 : l 0 <;> cases h1 : l 1 <;> cases h2 : l 2 <;>
      simp only [h0,h1,h2] at h <;>
      simp [macroStep,h0,h1,h2,Boundary.config] <;>
      rw [← h] <;> rfl

theorem macro_positive (b : Boundary) : 0 < (macroStep b).1 := by
  cases b with
  | A l r => cases h0 : r 0 <;> cases h1 : r 1 <;> simp [macroStep,h0,h1]
  | D l r => cases h0 : l 0 <;> cases h1 : l 1 <;> cases h2 : l 2 <;> simp [macroStep,h0,h1,h2]

def macroRun : Nat → Boundary → Nat × Option Boundary
  | 0,b => (0,some b)
  | k+1,b =>
    let (c,b') := macroStep b
    match b' with
    | none => (c,none)
    | some b' =>
      let (t,z) := macroRun k b'
      (c+t,z)

theorem macroRun_sound (k : Nat) (b : Boundary) : run (macroRun k b).1 b.config = (macroRun k b).2.map Boundary.config := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    have h := macro_sound b
    rcases e : macroStep b with ⟨c,z⟩
    cases z with
    | none => simpa [macroRun,e] using h
    | some b' =>
      simp only [e,Option.map_some] at h
      simp only [macroRun,e]
      rw [run_add,h]
      exact ih b'

theorem macroRun_enough (k : Nat) (b : Boundary) (h : (macroRun k b).2.isSome = true) : k ≤ (macroRun k b).1 := by
  induction k generalizing b with
  | zero => simp [macroRun]
  | succ k ih =>
    have hp := macro_positive b
    rcases e : macroStep b with ⟨c,z⟩
    rw [e] at hp
    cases z with
    | none => simp [macroRun,e] at h
    | some b' =>
      simp only [macroRun,e] at h ⊢
      have h' := ih b' h
      omega

theorem no_primitive_halt_iff (b : Boundary) :
    (∀ n, (run n b.config).isSome = true) ↔
      (∀ k, (macroRun k b).2.isSome = true) := by
  constructor
  · intro h k
    have h' := h (macroRun k b).1
    rw [macroRun_sound] at h'
    cases e : (macroRun k b).2 <;> simp [e] at h' ⊢
  · intro h n
    have he := macroRun_enough n b (h n)
    have hs := macroRun_sound n b
    have hs' : (run (macroRun n b).1 b.config).isSome = true := by
      rw [hs]
      have hz := h n
      cases e : (macroRun n b).2 <;> simp [e] at hz ⊢
    cases e : run n b.config with
    | some c => rfl
    | none =>
      have hEq : (macroRun n b).1 = n + ((macroRun n b).1 - n) := by omega
      rw [hEq,run_add,e] at hs'
      simp at hs'

#print axioms macroRun_sound
#print axioms no_primitive_halt_iff
#print axioms Dblocks
#print axioms Ablocks
#print axioms macro_sound
end F368
