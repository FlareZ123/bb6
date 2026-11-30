import Std

/-!
Arithmetic strengthening of the upstream source-accepted #424 acceleration:
1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_---1RE.
Upstream pin 745c4e27153c4f748f3304625e65228bec127145, module
BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_HHH1RE.lean.
This file proves the new quotient of the published arithmetic rules, not a
second primitive-source verification or a verdict about the authentic root.
-/
set_option maxHeartbeats 0
namespace BB6.Agent7FloorClock

inductive State where
  | a (left alternating right : Nat)
  | run (left : Nat)
  | halt
  deriving DecidableEq, Repr

def reduced (a c d : Nat) : State :=
  if a = 0 then
    if d = 0 then .halt
    else if d = 1 then .a (2*c+1) 0 0
    else .a (2*c+1) 1 (d-2)
  else if c % 2 = 0 then
    if d = 0 then .run 1
    else if d = 1 then .a 2 0 (3*c+6)
    else .a (3*c+7) 0 (d-2)
  else
    if d = 0 then .a 2 0 (3*c+4)
    else .a (3*c+5) 0 (d-1)

/-- Exact upstream next, with the absent successor represented by an
absorbing halt marker. -/
def next : State → State
  | .a a c d =>
      if 2 ≤ a then .a (a-2) (c+1) d
      else reduced a c d
  | .run a => .run (a+1)
  | .halt => .halt

inductive Reach : State → State → Prop
  | refl (s) : Reach s s
  | step (s) : Reach s (next s)
  | trans {s t u} : Reach s t → Reach t u → Reach s u

theorem strip (k a c d : Nat) :
    Reach (.a (2*k+a) c d) (.a a (c+k) d) := by
  induction k generalizing c with
  | zero => simpa using Reach.refl (.a a c d)
  | succ k ih =>
    have h : next (.a (2*(k+1)+a) c d) = .a (2*k+a) (c+1) d := by
      simp [next, show 2 ≤ 2*(k+1)+a by omega, show 2*(k+1)+a-2=2*k+a by omega]
    have e := Reach.step (.a (2*(k+1)+a) c d)
    rw [h] at e
    have q := ih (c+1)
    rw [show c+1+k=c+(k+1) by omega] at q
    exact Reach.trans e q

def stripNext (a c d : Nat) : State := reduced (a%2) (c+a/2) d

theorem stripNext_reach (a c d : Nat) : Reach (.a a c d) (stripNext a c d) := by
  have h := strip (a/2) (a%2) c d
  rw [show 2*(a/2)+a%2=a by omega] at h
  have q := Reach.step (.a (a%2) (c+a/2) d)
  have e : ¬ 2 ≤ a%2 := by omega
  simp only [next, if_neg e] at q
  exact Reach.trans h q

theorem stripNext_even (k c d : Nat) :
    stripNext (2*k) c d = reduced 0 (c+k) d := by
  simp [stripNext, show 2*k%2=0 by omega, show 2*k/2=k by omega]

theorem stripNext_odd (k c d : Nat) :
    stripNext (2*k+1) c d = reduced 1 (c+k) d := by
  simp [stripNext, show (2*k+1)%2=1 by omega, show (2*k+1)/2=k by omega]

/-- An even initial left counter takes two reduced phases (unless it
halts); an odd initial left counter takes just one. -/
def burst (a d : Nat) : State :=
  if a%2 = 0 then
    match stripNext a 0 d with
    | .a a' c' d' => stripNext a' c' d'
    | s => s
  else stripNext a 0 d

theorem burst_reach (a d : Nat) : Reach (.a a 0 d) (burst a d) := by
  by_cases h0 : a%2=0
  · cases h1 : stripNext a 0 d with
    | a a' c' d' =>
      have h := stripNext_reach a 0 d
      rw [h1] at h
      simpa [burst,h0,h1] using Reach.trans h (stripNext_reach a' c' d')
    | run a' =>
      have h := stripNext_reach a 0 d
      simpa [burst,h0,h1] using h
    | halt =>
      have h := stripNext_reach a 0 d
      simpa [burst,h0,h1] using h
  · simpa [burst,h0] using stripNext_reach a 0 d

theorem burst0 (k d : Nat) :
    burst (4*k) d =
      if d=0 then .halt else if d=1 then .run 1
      else if d=2 then .a 2 0 (6*k+7)
      else .a (6*k+8) 0 (d-3) := by
  have h0 : (4*k)%2=0 := by omega
  have h1 : (4*k)/2=2*k := by omega
  have h2 : (2*(2*k)+1)%2=1 := by omega
  have h3 : (2*(2*k)+1)/2=2*k := by omega
  have h4 : (1+2*k)%2=1 := by omega
  have h5 : (2*k)%2=0 := by omega
  by_cases d0 : d=0
  · simp [burst,stripNext,reduced,h0,h1,d0]
  by_cases d1 : d=1
  · simp [burst,stripNext,reduced,h0,h1,h2,h3,h5,d0,d1]
  by_cases d2 : d=2
  · simp [burst,stripNext,reduced,h0,h1,h2,h3,h4,d0,d1,d2]
    omega
  have h6 : d-2 ≠ 0 := by omega
  simp [burst,stripNext,reduced,h0,h1,h2,h3,h4,d0,d1,d2,h6]
  omega

theorem burst1 (k d : Nat) :
    burst (4*k+1) d =
      if d=0 then .run 1 else if d=1 then .a 2 0 (6*k+6)
      else .a (6*k+7) 0 (d-2) := by
  have h0 : (4*k+1)%2=1 := by omega
  have h1 : (4*k+1)/2=2*k := by omega
  have h2 : (2*k)%2=0 := by omega
  by_cases d0 : d=0 <;> by_cases d1 : d=1 <;>
    simp [burst,stripNext,reduced,h0,h1,h2,d0,d1] <;> omega

theorem burst2 (k d : Nat) :
    burst (4*k+2) d =
      if d=0 then .halt else if d=1 then .a 2 0 (6*k+7)
      else if d=2 then .run 1 else if d=3 then .a 2 0 (6*k+12)
      else .a (6*k+13) 0 (d-4) := by
  have h0 : (4*k+2)%2=0 := by omega
  have h1 : (4*k+2)/2=2*k+1 := by omega
  have h2 : (2*(2*k+1)+1)%2=1 := by omega
  have h3 : (2*(2*k+1)+1)/2=2*k+1 := by omega
  have h4 : (1+(2*k+1))%2=0 := by omega
  have h5 : (2*k+1)%2=1 := by omega
  by_cases d0 : d=0
  · simp [burst,stripNext,reduced,h0,h1,d0]
  by_cases d1 : d=1
  · simp [burst,stripNext,reduced,h0,h1,h2,h3,h5,d0,d1]
    omega
  by_cases d2 : d=2
  · simp [burst,stripNext,reduced,h0,h1,h2,h3,h4,d0,d1,d2]
  by_cases d3 : d=3
  · simp [burst,stripNext,reduced,h0,h1,h2,h3,h4,d0,d1,d2,d3]
    omega
  have h6 : d-2 ≠ 0 := by omega
  have h7 : d-2 ≠ 1 := by omega
  simp [burst,stripNext,reduced,h0,h1,h2,h3,h4,d0,d1,d2,d3,h6,h7]
  omega

theorem burst3 (k d : Nat) :
    burst (4*k+3) d =
      if d=0 then .a 2 0 (6*k+7)
      else .a (6*k+8) 0 (d-1) := by
  have h0 : (4*k+3)%2=1 := by omega
  have h1 : (4*k+3)/2=2*k+1 := by omega
  have h2 : (2*k+1)%2=1 := by omega
  by_cases d0 : d=0 <;>
    simp [burst,stripNext,reduced,h0,h1,h2,d0] <;> omega

def znext (z : Nat) : Nat := 3*z/2
def e (z : Nat) : Nat := z%2
def w (z : Nat) : Nat := 3-e z
def left (z : Nat) : Nat := 3*z-16+2*e z
def enc (z B : Nat) : State := .a (left z) 0 (B-e z)

/-- Terminal type and exact reset counter, evaluated only when the
adjusted fuel B is below w(z)+e(znext z) and at least e(z). -/
def terminal (z B : Nat) : State :=
  if z%4=0 then
    if B=0 then .halt else if B=1 then .run 1
    else .a 2 0 (3*znext z-17)
  else if z%4=1 then
    if B=1 then .run 1 else .a 2 0 (3*znext z-15)
  else if z%4=2 then
    if B=0 then .halt else if B=1 then .a 2 0 (3*znext z-20)
    else if B=2 then .run 1 else .a 2 0 (3*znext z-15)
  else .a 2 0 (3*znext z-17)

def clock (z B : Nat) : State :=
  if w z+e (znext z) ≤ B then enc (znext z) (B-w z)
  else terminal z B

theorem clock_eq (z B : Nat) (hz : 6 ≤ z) (hb : e z ≤ B) :
    burst (left z) (B-e z) = clock z B := by
  let k := left z / 4
  have hk : left z = 4*k + z%4 := by
    simp only [left,e,k]
    omega
  have hm : z%4 < 4 := Nat.mod_lt _ (by decide)
  have hres : z%4=0 ∨ z%4=1 ∨ z%4=2 ∨ z%4=3 := by omega
  rcases hres with h|h|h|h
  · have h0 : e z=0 := by simp only [e]; omega
    have h1 : e (znext z)=0 := by simp only [e,znext]; omega
    have h2 : left z=4*k := by omega
    have h3 : left (znext z)=6*k+8 := by simp only [left,h1,h0,znext,e,k] at *; omega
    have h4 : 3*znext z-17=6*k+7 := by simp only [left,h0,znext,e,k] at *; omega
    rw [h2,h0,Nat.sub_zero,burst0]
    by_cases hh : 3 ≤ B
    · have b0 : B ≠ 0 := by omega
      have b1 : B ≠ 1 := by omega
      have b2 : B ≠ 2 := by omega
      simp [clock,w,h0,h1,enc,h3,terminal,h,h4,hh,b0,b1,b2]
    · have q : B=0 ∨ B=1 ∨ B=2 := by omega
      rcases q with rfl|rfl|rfl <;> simp [clock,w,h0,h1,enc,h3,terminal,h,h4]
  · have h0 : e z=1 := by simp only [e]; omega
    have h1 : e (znext z)=1 := by simp only [e,znext]; omega
    have h2 : left z=4*k+1 := by omega
    have h3 : left (znext z)=6*k+7 := by simp only [left,h1,h0,znext,e,k] at *; omega
    have h4 : 3*znext z-15=6*k+6 := by simp only [left,h0,znext,e,k] at *; omega
    rw [h2,h0,burst1]
    by_cases hh : 3 ≤ B
    · have b0 : B-1 ≠ 0 := by omega
      have b1 : B-1 ≠ 1 := by omega
      simp [clock,w,h0,h1,enc,h3,terminal,h,h4,hh,b0,b1]
      omega
    · have q : B=1 ∨ B=2 := by omega
      rcases q with rfl|rfl <;> simp [clock,w,h0,h1,enc,h3,terminal,h,h4]
  · have h0 : e z=0 := by simp only [e]; omega
    have h1 : e (znext z)=1 := by simp only [e,znext]; omega
    have h2 : left z=4*k+2 := by omega
    have h3 : left (znext z)=6*k+13 := by simp only [left,h1,h0,znext,e,k] at *; omega
    have h4 : 3*znext z-20=6*k+7 := by simp only [left,h0,znext,e,k] at *; omega
    have h5 : 3*znext z-15=6*k+12 := by simp only [left,h0,znext,e,k] at *; omega
    rw [h2,h0,Nat.sub_zero,burst2]
    by_cases hh : 4 ≤ B
    · have b0 : B ≠ 0 := by omega
      have b1 : B ≠ 1 := by omega
      have b2 : B ≠ 2 := by omega
      have b3 : B ≠ 3 := by omega
      simp [clock,w,h0,h1,enc,h3,terminal,h,h4,h5,hh,b0,b1,b2,b3]
      omega
    · have q : B=0 ∨ B=1 ∨ B=2 ∨ B=3 := by omega
      rcases q with rfl|rfl|rfl|rfl <;> simp [clock,w,h0,h1,enc,h3,terminal,h,h4,h5]
  · have h0 : e z=1 := by simp only [e]; omega
    have h1 : e (znext z)=0 := by simp only [e,znext]; omega
    have h2 : left z=4*k+3 := by omega
    have h3 : left (znext z)=6*k+8 := by simp only [left,h1,h0,znext,e,k] at *; omega
    have h4 : 3*znext z-17=6*k+7 := by simp only [left,h0,znext,e,k] at *; omega
    rw [h2,h0,burst3]
    by_cases hh : 2 ≤ B
    · have b0 : B-1 ≠ 0 := by omega
      simp [clock,w,h0,h1,enc,h3,terminal,h,h4,hh,b0]
      omega
    · have q : B=1 := by omega
      subst B
      simp [clock,w,h0,h1,enc,h3,terminal,h,h4]

theorem clock_reach (z B : Nat) (hz : 6 ≤ z) (hb : e z ≤ B) :
    Reach (enc z B) (clock z B) := by
  rw [← clock_eq z B hz hb]
  exact burst_reach _ _

theorem restart_enc (d : Nat) : enc 6 d = .a 2 0 d := rfl

/-- Exact finite first-return procedure. Since w≥2, the supplied fuel
is a proven decreasing bound, not an experimental cutoff. -/
def endpoint : Nat → Nat → Nat → State
  | 0,z,B => terminal z B
  | fuel+1,z,B =>
      if w z+e (znext z) ≤ B then endpoint fuel (znext z) (B-w z)
      else terminal z B

theorem endpoint_reach (fuel z B : Nat) (hz : 6 ≤ z) (hb : e z ≤ B)
    (hf : B ≤ fuel) : Reach (enc z B) (endpoint fuel z B) := by
  induction fuel generalizing z B with
  | zero =>
    have h : ¬ w z+e (znext z) ≤ B := by simp only [w,e,znext] at *; omega
    simpa [endpoint,clock,h] using clock_reach z B hz hb
  | succ fuel ih =>
    by_cases h : w z+e (znext z) ≤ B
    · have hz' : 6 ≤ znext z := by simp only [znext]; omega
      have hb' : e (znext z) ≤ B-w z := by omega
      have hf' : B-w z ≤ fuel := by simp only [w,e] at *; omega
      have q := clock_reach z B hz hb
      rw [clock,if_pos h] at q
      simpa [endpoint,h] using Reach.trans q (ih (znext z) (B-w z) hz' hb' hf')
    · simpa [endpoint,clock,h] using clock_reach z B hz hb

def firstReturn (d : Nat) : State := endpoint d 6 d

theorem firstReturn_reach (d : Nat) : Reach (.a 2 0 d) (firstReturn d) := by
  simpa [firstReturn,restart_enc] using endpoint_reach d 6 d (by decide) (by simp [e]) (by omega)

theorem root_prefix : firstReturn 1 = .a 2 0 7 ∧
    firstReturn 7 = .a 2 0 42 ∧ firstReturn 42 = .a 2 0 16170 := by decide

#print axioms clock_eq
#print axioms firstReturn_reach
#print axioms root_prefix
end BB6.Agent7FloorClock
