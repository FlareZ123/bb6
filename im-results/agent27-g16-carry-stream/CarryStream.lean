import Std
import Lean

/-!
Local arithmetic model of G16's pinned Rocq Spec.v.
The source table equivalence is external; no TM theorem is asserted here.
A carry signal c is r_prev / 2, i.e. JS's signed offset k + 2.
-/
namespace Agent27.G16

inductive Signal where
  | quiet
  | add (n : Nat)
  | carry (c : Nat)
  deriving DecidableEq, Repr

def ordinary (x : Nat) : Signal → Nat × Signal
  | .quiet => (x, .quiet)
  | .add n => (x+n, .quiet)
  | .carry c =>
    let r := x+c-2
    if r % 2 = 0 then (r/2+2, .carry (r/2))
    else ((r+9)/2, .add ((r+3)/2))

-- Literal natural-number translation of Spec.v.
def top : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, p =>
    if p % 2 = 0 then (p/2+1) :: top fuel (p/2-1)
    else [(p+1)/2+3, (p+1)/2]

def carrySource : Nat → List Nat → List Nat
  | _, [] => []
  | r, [a] =>
    if r % 2 = 0 then (r/2+2) :: top (a+r/2) (a+r/2)
    else [(r+9)/2, a+(r+3)/2]
  | r, a::b::xs =>
    if r % 2 = 0 then (r/2+2) :: carrySource (a+r/2-2) (b::xs)
    else ((r+9)/2) :: (a+(r+3)/2) :: b :: xs

def carryPSource : Nat → List Nat → Option Nat
  | _, [] => none
  | r, [a] => if r % 2 = 0 then some (a+r/2) else none
  | r, a::b::xs =>
    if r % 2 = 0 then carryPSource (a+r/2-2) (b::xs)
    else none

def sourceStep : List Nat → List Nat
  | [] => []
  | x::xs => carrySource (x+2) xs

def sourceTopP : List Nat → Option Nat
  | [] => none
  | x::xs => carryPSource (x+2) xs

def drive : Signal → List Nat → List Nat × Option Nat
  | _, [] => ([], none)
  | .quiet, a::xs => (a::xs, none)
  | .add n, a::xs => ((a+n)::xs, none)
  | .carry c, [a] => (top (a+c) (a+c), some (a+c))
  | .carry c, a::b::xs =>
    (carrySource (a+c-2) (b::xs), carryPSource (a+c-2) (b::xs))

theorem source_drive (a b : Nat) (xs : List Nat) :
    drive (.carry 4) (a::b::xs) =
      (sourceStep (a::b::xs), sourceTopP (a::b::xs)) := by
  have h : a+4-2 = a+2 := by omega
  simp [drive, sourceStep, sourceTopP, h]

theorem drive_cons (a b : Nat) (xs : List Nat) (e : Signal) :
    drive e (a::b::xs) =
      let o := ordinary a e
      let d := drive o.2 (b::xs)
      (o.1 :: d.1, d.2) := by
  cases e with
  | quiet => rfl
  | add n => rfl
  | carry c =>
    cases xs <;>
      by_cases h : (a+c-2)%2 = 0 <;>
      simp [drive, ordinary, carrySource, carryPSource, h]

def runOrd : Nat → List Signal → Nat × List Signal
  | x, [] => (x, [])
  | x, e::es =>
    let o := ordinary x e
    let r := runOrd o.1 es
    (r.1, o.2 :: r.2)

theorem runOrd_append (x : Nat) (u v : List Signal) :
    runOrd x (u++v) =
      ((runOrd (runOrd x u).1 v).1,
        (runOrd x u).2 ++ (runOrd (runOrd x u).1 v).2) := by
  induction u generalizing x with
  | nil => simp [runOrd]
  | cons e es ih => simp [runOrd, ih]

def repeatWord (w : List Signal) : Nat → List Signal
  | 0 => []
  | n+1 => w ++ repeatWord w n

theorem periodic_replay (x : Nat) (w z : List Signal)
    (h : runOrd x w = (x,z)) (n : Nat) :
    runOrd x (repeatWord w n) = (x, repeatWord z n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [repeatWord, runOrd_append, h, ih]

def isCarry : Signal → Bool
  | .carry _ => true
  | _ => false

def weight : Signal → Nat
  | .quiet => 0
  | .add n => n
  | .carry c => c+9

def weights : List Signal → Nat
  | [] => 0
  | e::es => weight e + weights es

theorem ordinary_bound (x : Nat) (e : Signal) :
    (ordinary x e).1 ≤ x + weight e := by
  cases e with
  | quiet => simp [ordinary, weight]
  | add n => simp [ordinary, weight]
  | carry c =>
    by_cases h : (x+c-2)%2=0 <;>
      simp [ordinary, weight, h] <;> omega

theorem ordinary_half (x c : Nat) :
    (ordinary x (.carry c)).1 ≤ x/2 + weight (.carry c) := by
  by_cases h : (x+c-2)%2=0 <;>
    simp [ordinary, weight, h] <;> omega

theorem runOrd_bound (x : Nat) (w : List Signal) :
    (runOrd x w).1 ≤ x + weights w := by
  induction w generalizing x with
  | nil => simp [runOrd, weights]
  | cons e es ih =>
    have h1 := ordinary_bound x e
    have h2 := ih (ordinary x e).1
    simp only [runOrd, weights]
    omega

theorem runOrd_half (x : Nat) (w : List Signal)
    (h : w.any isCarry = true) :
    (runOrd x w).1 ≤ x/2 + weights w := by
  induction w generalizing x with
  | nil => simp at h
  | cons e es ih =>
    cases e with
    | quiet =>
      have he : es.any isCarry = true := by simpa [List.any, isCarry] using h
      simpa [runOrd, ordinary, weights, weight] using ih x he
    | add n =>
      have he : es.any isCarry = true := by simpa [List.any, isCarry] using h
      have h2 := ih (x+n) he
      simp only [runOrd, ordinary, weights, weight]
      omega
    | carry c =>
      have h1 := ordinary_half x c
      have h2 := runOrd_bound (ordinary x (.carry c)).1 es
      simp only [runOrd, weights]
      omega

theorem period_bound (x B : Nat) (w : List Signal)
    (h : w.any isCarry = true) (hx : x ≤ B) (hB : 2*weights w ≤ B) :
    (runOrd x w).1 ≤ B := by
  have hh := runOrd_half x w h
  omega

def CarryFree (w : List Signal) : Prop :=
  ∀ e, e ∈ w → isCarry e = false

theorem drive_noCarry (e : Signal) (s : List Nat)
    (h : isCarry e = false) : (drive e s).2 = none := by
  cases e <;> cases s <;> simp_all [isCarry, drive]

def traceTop : List Nat → List Signal → List (Option Nat)
  | _, [] => []
  | s, e::es =>
    let d := drive e s
    d.2 :: traceTop d.1 es

theorem traceTop_free (s : List Nat) (w : List Signal)
    (h : CarryFree w) :
    traceTop s w = List.replicate w.length none := by
  induction w generalizing s with
  | nil => rfl
  | cons e es ih =>
    have he : isCarry e = false := h e (by simp)
    have ht : CarryFree es := by
      intro a ha
      exact h a (by simp [ha])
    simp [traceTop, drive_noCarry e s he, ih _ ht, List.replicate_succ]

theorem repeat_free (w : List Signal) (h : CarryFree w) (n : Nat) :
    CarryFree (repeatWord w n) := by
  induction n with
  | zero => intro e he; simp [repeatWord] at he
  | succ n ih =>
    intro e he
    simp only [repeatWord, List.mem_append] at he
    exact he.elim (h e) (ih e)

theorem periodic_trap (x : Nat) (w z : List Signal) (s : List Nat)
    (h : runOrd x w = (x,z)) (hz : CarryFree z) (n : Nat) :
    traceTop s (runOrd x (repeatWord w n)).2 =
      List.replicate (repeatWord z n).length none := by
  rw [periodic_replay x w z h n]
  exact traceTop_free s _ (repeat_free z hz n)

end Agent27.G16

#print axioms Agent27.G16.source_drive
#print axioms Agent27.G16.drive_cons
#print axioms Agent27.G16.runOrd_append
#print axioms Agent27.G16.periodic_replay
#print axioms Agent27.G16.runOrd_half
#print axioms Agent27.G16.period_bound
#print axioms Agent27.G16.periodic_trap
