import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent50OneLF10427
open BB6Coverage BB6Coverage.Agent31Pump

/-- 1RB0RC0LA---1LD0RE1LE1LC1LF0LD1RA1RF. B1 is unspecified. -/
def table : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,2⟩)
  | 1,false => some (some ⟨false,false,0⟩)
  | 2,false => some (some ⟨true,false,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,4⟩)
  | 3,true => some (some ⟨true,false,2⟩)
  | 4,false => some (some ⟨true,false,5⟩)
  | 4,true => some (some ⟨false,false,3⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | 5,true => some (some ⟨true,true,5⟩)
  | _,_ => none

abbrev F (L R : List Bool) : Z0 := ⟨5,false::L,R⟩
abbrev D (L R : List Bool) : Z0 := ⟨3,L,R⟩
abbrev H (R : List Bool) : Z0 := ⟨5,[],R⟩
abbrev A : List Bool := [false,true]
abbrev B : List Bool := [true,true,true]
abbrev Bout : List Bool := [false,true,false]

def Step (a b : Z0) : Prop := ∃ k : Nat, 0 < k ∧ run0 table k a = some b
theorem stepOf {k : Nat} {a b : Z0} (hp : 0 < k)
    (h : run0 table k a = some b) : Step a b := ⟨k,hp,h⟩
theorem Step.trans {a b c : Z0} (h : Step a b) (g : Step b c) : Step a c := by
  obtain ⟨n,hn,h⟩ := h
  obtain ⟨k,hk,g⟩ := g
  exact ⟨n+k,by omega,join0 h g⟩

/- Exact forward and return macros. Left list includes the scanned cell;
   the transferred blocks are in nearest-first order on each side. -/
theorem pushA (L R : List Bool) :
    Step (F L (true::true::false::R)) (F (A++L) (true::R)) :=
  stepOf (k:=4) (by decide) (by rfl)
theorem pushB (L R : List Bool) :
    Step (F L (true::true::true::R)) (F (B++L) R) :=
  stepOf (k:=9) (by decide) (by rfl)
theorem popA (L R : List Bool) :
    Step (D (A++L) R) (D L (A++R)) :=
  stepOf (k:=2) (by decide) (by rfl)
theorem popB (L R : List Bool) :
    Step (D (B++L) R) (D L (Bout++R)) :=
  stepOf (k:=5) (by decide) (by rfl)
theorem terminal0 (L R : List Bool) :
    Step (F L (false::false::R)) (D L (false::true::true::R)) :=
  stepOf (k:=7) (by decide) (by rfl)
theorem terminal1 (L R : List Bool) :
    Step (F L (true::false::R)) (D L (false::true::true::R)) :=
  stepOf (k:=5) (by decide) (by rfl)
theorem leave (R : List Bool) : Step (D [] R) (H (true::true::R)) :=
  stepOf (k:=2) (by decide) (by rfl)
theorem enter {R : List Bool} {z : Z0} (h : Step (F [] R) z) :
    Step (H R) z := by
  obtain ⟨k,hk,h⟩ := h
  cases k with
  | zero => omega
  | succ k =>
    exact ⟨k+1,hk,h⟩

/-- Base cases plus four digit phases. No bounded iteration is used. -/
inductive Tree where
  | t0 | t1 | t2 | t3
  | p0 (t : Tree) | p1 (t : Tree) | p2 (t : Tree) | p3 (t : Tree)

def enc : Tree → List Bool
  | .t0 => []
  | .t1 => [true,true]
  | .t2 => [true,false,true,true]
  | .t3 => [true,true,true,true]
  | .p0 t => [true,false,false,true,true] ++ enc t
  | .p1 t => [true,true,false,true,true] ++ enc t
  | .p2 t => [true,false,true,false,false] ++ enc t
  | .p3 t => [true,true,true,false,false] ++ enc t

def next : Tree → Tree
  | .t0 => .t1
  | .t1 => .t2
  | .t2 => .t3
  | .t3 => .p0 .t0
  | .p0 t => .p1 t
  | .p1 t => .p2 (next t)
  | .p2 t => .p3 t
  | .p3 t => .p0 t

/-- An unbounded carry scan: arbitrary untouched left stack L is preserved.
    The extra leading zero is the first bit of the return word. -/
theorem scan (t : Tree) (L : List Bool) :
    Step (F L (enc t)) (D L (false::enc (next t))) := by
  induction t generalizing L with
  | t0 => exact stepOf (k:=7) (by decide) (by rfl)
  | t1 => exact stepOf (k:=11) (by decide) (by rfl)
  | t2 => exact stepOf (k:=5) (by decide) (by rfl)
  | t3 => exact stepOf (k:=19) (by decide) (by rfl)
  | p0 t ih => exact stepOf (k:=5) (by decide) (by rfl)
  | p1 t ih =>
    have h0 := pushA L (true::true::enc t)
    have h1 := pushB (A++L) (enc t)
    have h2 := ih (B++A++L)
    have h3 := popB (A++L) (false::enc (next t))
    have h4 := popA L (Bout++false::enc (next t))
    simpa only [enc,next,List.cons_append,List.nil_append,List.append_assoc] using
      h0.trans (h1.trans (h2.trans (h3.trans h4)))
  | p2 t ih => exact stepOf (k:=5) (by decide) (by rfl)
  | p3 t ih => exact stepOf (k:=21) (by decide) (by rfl)

/-- Move through an arbitrary alternating prefix and restore it during return. -/
theorem liftAlt (T U : List Bool)
    (core : ∀ L, Step (F L (true::true::T)) (D L U))
    (n : Nat) (L : List Bool) :
    Step (F L (true::true::(rep A n++T))) (D L (rep A n++U)) := by
  induction n generalizing L with
  | zero => simpa only [rep,List.nil_append] using core L
  | succ n ih =>
    have h0 := pushA L (true::(rep A n++T))
    have h1 := ih (A++L)
    have h2 := popA L (rep A n++U)
    simpa only [rep,List.append_assoc,List.cons_append,List.nil_append] using
      h0.trans (h1.trans h2)

theorem coreP (t : Tree) (L : List Bool) :
    Step (F L (true::true::true::enc t))
      (D L (A++false::false::enc (next t))) := by
  have h0 := pushB L (enc t)
  have h1 := scan t (B++L)
  have h2 := popB L (false::enc (next t))
  exact h0.trans (h1.trans h2)

theorem coreQ (t : Tree) (L : List Bool) :
    Step (F L (true::true::false::false::enc t))
      (D L (A++A++true::enc t)) :=
  stepOf (k:=11) (by decide) (by rfl)

theorem rep_add (n m : Nat) : rep A n ++ rep A m = rep A (n+m) := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    rw [show n+1+m=(n+m)+1 by omega]
    simp only [rep,List.append_assoc,ih]

def home (n : Nat) (t : Tree) : Z0 :=
  H (true::true::(rep A n++true::enc t))
def mid (n : Nat) (t : Tree) : Z0 :=
  H (true::true::(rep A n++false::false::enc t))

theorem firstHalf (n : Nat) (t : Tree) :
    Step (home n t) (mid (n+1) (next t)) := by
  have h := liftAlt (true::enc t) (A++false::false::enc (next t)) (coreP t) n []
  have h2 := leave (rep A n ++ (A++false::false::enc (next t)))
  have hh := (enter h).trans h2
  change Step (home n t) (H (true::true::(rep A n++(rep A 1++false::false::enc (next t))))) at hh
  rw [← List.append_assoc,rep_add] at hh
  exact hh

theorem secondHalf (n : Nat) (t : Tree) :
    Step (mid n t) (home (n+2) t) := by
  have h := liftAlt (false::false::enc t) (A++A++true::enc t) (coreQ t) n []
  have h2 := leave (rep A n ++ (A++A++true::enc t))
  have hh := (enter h).trans h2
  change Step (mid n t) (H (true::true::(rep A n++(rep A 2++true::enc t)))) at hh
  rw [← List.append_assoc,rep_add] at hh
  exact hh

theorem advance (n : Nat) (t : Tree) :
    Step (home n t) (home (n+3) (next t)) := by
  simpa only [Nat.add_assoc] using (firstHalf n t).trans (secondHalf (n+1) (next t))

theorem first : run0 table 6 ⟨0,[],[]⟩ = some (home 0 .t0) := by decide

/-- All 25 choices for B1, including halt, are irrelevant to the blank run. -/
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  have arbitrary : ∀ k : Nat, ∃ t n d, k ≤ t ∧ run0 table t ⟨0,[],[]⟩ = some (home n d) := by
    intro k
    induction k with
    | zero => exact ⟨6,0,.t0,by omega,first⟩
    | succ k ih =>
      obtain ⟨t,n,d,ht,hr⟩ := ih
      obtain ⟨c,hc,he⟩ := advance n d
      exact ⟨t+c,n+3,next d,by omega,join0 hr he⟩
  intro n
  obtain ⟨t,k,d,ht,hr⟩ := arbitrary n
  have hz : (BB6Coverage.Agent50Zipper.zrun table t start).map project = some (home k d) :=
    (run_project table t start).trans hr
  cases h : BB6Coverage.Agent50Zipper.zrun table t start with
  | none => simp [h] at hz
  | some z =>
    have HH := BB6Coverage.Agent50Zipper.zrun_sound table m hm t start z h
    rw [start_embed] at HH
    rw [show t=n+(t-n) by omega,run_append] at HH
    cases he : run m n blank with
    | none => simp [he] at HH
    | some c => rfl

#print axioms scan
#print axioms advance
#print axioms never
end BB6.Agent50OneLF10427
