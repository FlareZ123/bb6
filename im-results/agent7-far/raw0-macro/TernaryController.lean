import SweepPumping
import Lean.Elab.Tactic.Omega

namespace BB6.Agent7F344Controller
open BB6Coverage BB6Coverage.Agent31Pump

-- Literal F344. The sole undefined entry is D1.
def table : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true  => some (some ⟨false,true,2⟩)
  | 1,false => some (some ⟨false,false,0⟩)
  | 1,true  => some (some ⟨false,false,2⟩)
  | 2,false => some (some ⟨true,false,3⟩)
  | 2,true  => some (some ⟨false,true,1⟩)
  | 3,false => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨true,true,5⟩)
  | 4,true  => some (some ⟨false,false,1⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | 5,true  => some (some ⟨false,true,5⟩)
  | _,_ => none

abbrev A : Fin 6 := 0
abbrev B : Fin 6 := 1
abbrev C : Fin 6 := 2
abbrev D : Fin 6 := 3
abbrev F : Fin 6 := 5

def digit (d : Nat) : List Bool :=
  [d / 8 % 2 == 1, d / 4 % 2 == 1, d / 2 % 2 == 1, d % 2 == 1]

def sixes : Nat → List Bool
  | 0 => []
  | n+1 => digit 6 ++ sixes n

-- Entry from the physical right, entry from the physical left,
-- and exit to the physical left respectively.
def ent (q : Fin 6) (d : Nat) (l r : List Bool) : Z0 :=
  ⟨q, digit d ++ l, r⟩
def leftIn (q : Fin 6) (d : Nat) (l r : List Bool) : Z0 :=
  ⟨q, (digit d).getLast! :: l, (digit d).dropLast.reverse ++ r⟩
def outL (q : Fin 6) (d : Nat) (l r : List Bool) : Z0 :=
  ⟨q, l, (digit d).reverse ++ r⟩
def outR (q : Fin 6) (d : Nat) (l r : List Bool) (b : Bool) : Z0 :=
  ⟨q, b :: (digit d ++ l), r⟩

-- Nonempty finite live execution.
def Exec (x y : Z0) : Prop := ∃ t : Nat, 0 < t ∧ run0 table t x = some y

theorem compose {x y z : Z0} (h : Exec x y) (g : Exec y z) : Exec x z := by
  obtain ⟨n,hn,h⟩ := h
  obtain ⟨m,hm,g⟩ := g
  exact ⟨n+m,by omega,join0 h g⟩

instance : Trans Exec Exec Exec where trans := compose

-- All finite rules hold for arbitrary untouched left and right tails.
theorem enterP (l r : List Bool) :
    Exec (ent B 6 (false::l) r) (outL D 13 (false::l) r) :=
  ⟨10,by decide,rfl⟩
theorem enterR (l r : List Bool) :
    Exec (ent C 2 (false::l) r) (outL D 13 (false::l) r) :=
  ⟨8,by decide,rfl⟩
theorem enterQ (l r : List Bool) :
    Exec (ent D 6 l r) (outL D 9 l r) :=
  ⟨4,by decide,rfl⟩
theorem finishBase (l r : List Bool) (b : Bool) :
    Exec (leftIn F 13 l (b::r)) (outR B 2 l r b) :=
  ⟨4,by decide,rfl⟩
theorem midBase (l r : List Bool) :
    Exec (leftIn F 9 (false::l) r) (outL D 13 (false::l) r) :=
  ⟨17,by decide,rfl⟩
theorem bridgeP (l r : List Bool) :
    Exec (leftIn B 13 (digit 2 ++ l) r) (outL C 12 (digit 2 ++ l) r) :=
  ⟨1,by decide,rfl⟩
theorem bridgeQ (l r : List Bool) :
    Exec (leftIn B 9 (digit 2 ++ l) r) (outL C 8 (digit 2 ++ l) r) :=
  ⟨1,by decide,rfl⟩
theorem finishP (l r : List Bool) (b : Bool) :
    Exec (leftIn B 12 (digit 2 ++ l) (b::r)) (outR B 2 (digit 6 ++ l) r b) :=
  ⟨12,by decide,rfl⟩
theorem midQ (l r : List Bool) :
    Exec (leftIn B 8 (digit 2 ++ l) r) (outL D 13 (digit 6 ++ l) r) :=
  ⟨25,by decide,rfl⟩

-- Exact 11-step finalization, including the formerly blank new block.
theorem finishFrontier (l r : List Bool) :
    Exec (outR B 2 l (false::false::false::r) false)
      (ent B 6 (digit 6 ++ l) r) :=
  ⟨11,by decide,rfl⟩

infix:50 " ⟶ " => Exec

def P (s : Nat → List Bool) (n : Nat) : Prop :=
  ∀ i b r, ent B 6 (sixes n ++ s i) (b::r) ⟶
    outR B 2 (sixes n ++ s (i+3^n)) r b

def Q (s : Nat → List Bool) (n : Nat) : Prop :=
  ∀ i b r, ent D 6 (sixes n ++ s i) (b::r) ⟶
    outR B 2 (sixes n ++ s (i+2*3^n)) r b

def R (s : Nat → List Bool) (n : Nat) : Prop :=
  ∀ i b r, ent C 2 (sixes n ++ s i) (b::r) ⟶
    outR B 2 (sixes n ++ s (i+3^n)) r b

def G (s : Nat → List Bool) : Prop :=
  ∀ i b r, (⟨D,s i,b::r⟩ : Z0) ⟶ ⟨F,b::s (i+1),r⟩

theorem p_base (t : Nat → List Bool) (g : G (fun i => false::t i)) :
    P (fun i => false::t i) 0 := by
  intro i b r
  change ent B 6 (false::t i) (b::r) ⟶ outR B 2 (false::t (i+1)) r b
  calc
    _ ⟶ outL D 13 (false::t i) (b::r) := enterP _ _
    _ ⟶ leftIn F 13 (false::t (i+1)) (b::r) := g i true (false::true::true::b::r)
    _ ⟶ _ := finishBase _ _ _

theorem r_base (t : Nat → List Bool) (g : G (fun i => false::t i)) :
    R (fun i => false::t i) 0 := by
  intro i b r
  change ent C 2 (false::t i) (b::r) ⟶ outR B 2 (false::t (i+1)) r b
  calc
    _ ⟶ outL D 13 (false::t i) (b::r) := enterR _ _
    _ ⟶ leftIn F 13 (false::t (i+1)) (b::r) := g i true (false::true::true::b::r)
    _ ⟶ _ := finishBase _ _ _

theorem q_base (t : Nat → List Bool) (g : G (fun i => false::t i)) :
    Q (fun i => false::t i) 0 := by
  intro i b r
  change ent D 6 (false::t i) (b::r) ⟶ outR B 2 (false::t (i+2)) r b
  calc
    _ ⟶ outL D 9 (false::t i) (b::r) := enterQ _ _
    _ ⟶ leftIn F 9 (false::t (i+1)) (b::r) := g i true (false::false::true::b::r)
    _ ⟶ outL D 13 (false::t (i+1)) (b::r) := midBase _ _
    _ ⟶ leftIn F 13 (false::t (i+2)) (b::r) := g (i+1) true (false::true::true::b::r)
    _ ⟶ _ := finishBase _ _ _

-- Common post-entry execution of P and R at the next size.
theorem pr_body (s : Nat → List Bool) (n i : Nat) (b : Bool) (r : List Bool)
    (hq : Q s n) (hr : R s n) :
    outL D 13 (digit 6 ++ (sixes n ++ s i)) (b::r) ⟶
    outR B 2 (sixes (n+1) ++ s (i+3^(n+1))) r b := by
  have hi : i+2*3^n+3^n = i+3^(n+1) := by rw [Nat.pow_succ]; omega
  have h := calc
    outL D 13 (digit 6 ++ (sixes n ++ s i)) (b::r) ⟶ leftIn B 13 (digit 2 ++ (sixes n ++ s (i+2*3^n))) (b::r) :=
      hq i true (false::true::true::b::r)
    _ ⟶ outL C 12 (digit 2 ++ (sixes n ++ s (i+2*3^n))) (b::r) := bridgeP _ _
    _ ⟶ leftIn B 12 (digit 2 ++ (sixes n ++ s (i+2*3^n+3^n))) (b::r) :=
      hr (i+2*3^n) false (false::true::true::b::r)
    _ ⟶ outR B 2 (digit 6 ++ (sixes n ++ s (i+2*3^n+3^n))) r b := finishP _ _ _
  rw [hi] at h
  exact h

theorem p_step (s : Nat → List Bool) (n : Nat) (hq : Q s n) (hr : R s n) :
    P s (n+1) := by
  intro i b r
  exact compose (enterP (true::true::false::(sixes n ++ s i)) (b::r))
    (pr_body s n i b r hq hr)

theorem r_step (s : Nat → List Bool) (n : Nat) (hq : Q s n) (hr : R s n) :
    R s (n+1) := by
  intro i b r
  exact compose (enterR (true::true::false::(sixes n ++ s i)) (b::r))
    (pr_body s n i b r hq hr)

theorem q_step (s : Nat → List Bool) (n : Nat) (hq : Q s n) (hr : R s n) :
    Q s (n+1) := by
  intro i b r
  have hi : i+2*3^n+3^n+3^(n+1) = i+2*3^(n+1) := by rw [Nat.pow_succ]; omega
  have h := calc
    ent D 6 (digit 6 ++ (sixes n ++ s i)) (b::r) ⟶
      outL D 9 (digit 6 ++ (sixes n ++ s i)) (b::r) := enterQ _ _
    _ ⟶ leftIn B 9 (digit 2 ++ (sixes n ++ s (i+2*3^n))) (b::r) :=
      hq i true (false::false::true::b::r)
    _ ⟶ outL C 8 (digit 2 ++ (sixes n ++ s (i+2*3^n))) (b::r) := bridgeQ _ _
    _ ⟶ leftIn B 8 (digit 2 ++ (sixes n ++ s (i+2*3^n+3^n))) (b::r) :=
      hr (i+2*3^n) false (false::false::true::b::r)
    _ ⟶ outL D 13 (digit 6 ++ (sixes n ++ s (i+2*3^n+3^n))) (b::r) := midQ _ _
    _ ⟶ outR B 2 (sixes (n+1) ++ s (i+2*3^n+3^n+3^(n+1))) r b :=
      pr_body s n (i+2*3^n+3^n) b r hq hr
  rw [hi] at h
  exact h

theorem all_sizes (t : Nat → List Bool) (g : G (fun i => false::t i)) (n : Nat) :
    P (fun i => false::t i) n ∧ Q (fun i => false::t i) n ∧ R (fun i => false::t i) n := by
  induction n with
  | zero => exact ⟨p_base t g,q_base t g,r_base t g⟩
  | succ n ih =>
    exact ⟨p_step _ n ih.2.1 ih.2.2,q_step _ n ih.2.1 ih.2.2,r_step _ n ih.2.1 ih.2.2⟩

theorem finishBaseEmpty (l : List Bool) :
    leftIn F 13 l [] ⟶ outR B 2 l [] false := ⟨4,by decide,rfl⟩
theorem finishPEmpty (l : List Bool) :
    leftIn B 12 (digit 2 ++ l) [] ⟶ outR B 2 (digit 6 ++ l) [] false :=
  ⟨12,by decide,rfl⟩
theorem finishFrontierEmpty (l : List Bool) :
    outR B 2 l [] false ⟶ ent B 6 (digit 6 ++ l) [] := ⟨11,by decide,rfl⟩

theorem p_empty (t : Nat → List Bool) (g : G (fun i => false::t i)) (n i : Nat) :
    ent B 6 (sixes n ++ false::t i) [] ⟶
    outR B 2 (sixes n ++ false::t (i+3^n)) [] false := by
  cases n with
  | zero =>
    change ent B 6 (false::t i) [] ⟶ outR B 2 (false::t (i+1)) [] false
    calc
      _ ⟶ outL D 13 (false::t i) [] := enterP _ _
      _ ⟶ leftIn F 13 (false::t (i+1)) [] := g i true [false,true,true]
      _ ⟶ _ := finishBaseEmpty _
  | succ n =>
    let s : Nat → List Bool := fun j => false::t j
    have hq := (all_sizes t g n).2.1
    have hr := (all_sizes t g n).2.2
    have hi : i+2*3^n+3^n = i+3^(n+1) := by rw [Nat.pow_succ]; omega
    have h := calc
      ent B 6 (digit 6 ++ (sixes n ++ s i)) [] ⟶
        outL D 13 (digit 6 ++ (sixes n ++ s i)) [] :=
        enterP (true::true::false::(sixes n ++ s i)) []
      _ ⟶ leftIn B 13 (digit 2 ++ (sixes n ++ s (i+2*3^n))) [] :=
        hq i true [false,true,true]
      _ ⟶ outL C 12 (digit 2 ++ (sixes n ++ s (i+2*3^n))) [] := bridgeP _ _
      _ ⟶ leftIn B 12 (digit 2 ++ (sixes n ++ s (i+2*3^n+3^n))) [] :=
        hr (i+2*3^n) false [false,true,true]
      _ ⟶ outR B 2 (digit 6 ++ (sixes n ++ s (i+2*3^n+3^n))) [] false := finishPEmpty _
    rw [hi] at h
    exact h

/-- n+1 consecutive 6-blocks become n+2, advancing the suffix index by 3^n. -/
theorem frontier (t : Nat → List Bool) (g : G (fun i => false::t i)) (n i : Nat) :
    ent B 6 (sixes n ++ false::t i) [] ⟶
    ent B 6 (sixes (n+1) ++ false::t (i+3^n)) [] :=
  compose (p_empty t g n i) (finishFrontierEmpty _)

#print axioms all_sizes
#print axioms frontier
end BB6.Agent7F344Controller
