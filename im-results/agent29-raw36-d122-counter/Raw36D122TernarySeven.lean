import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent29D122TernarySeven
open BB6Coverage BB6Coverage.Agent31Pump

/-- 1RB1LD_1RC0RF_0RD---_0LD1RE_1LA1RF_1LF0RB. -/
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,3⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => none
  | 3,false => some (some ⟨false,false,3⟩)
  | 3,true => some (some ⟨true,true,4⟩)
  | 4,false => some (some ⟨true,false,0⟩)
  | 4,true => some (some ⟨true,true,5⟩)
  | 5,false => some (some ⟨true,false,5⟩)
  | 5,true => some (some ⟨false,true,1⟩)
  | _,_ => none

def zeros (n : Nat) := rep [false] n
def E (R : List Bool) : Z0 := ⟨4,[false,true,true],R⟩
def F (n : Nat) (R : List Bool) : Z0 := ⟨5,true::(zeros n++[true,true]),R⟩
def D (n : Nat) (R : List Bool) : Z0 := ⟨3,zeros n++[true,true],R⟩
def a : List Bool := [false,false,false,false,false,false,false]
def b : List Bool := [true,true,false,false,false,false,false]
def c : List Bool := [false,false,true,true,false,false,false]
def short1 : List Bool := [true,true,false]
def short2 : List Bool := [false,false,true,true,false]
def Live (x y : Z0) : Prop := ∃ t, 0 < t ∧ run0 table t x = some y

theorem live_run {x y : Z0} {t : Nat} (ht : 0 < t) (h : run0 table t x = some y) : Live x y := ⟨t,ht,h⟩
theorem live_join {x y z : Z0} (h : Live x y) (g : Live y z) : Live x z := by
  obtain ⟨t,ht,h⟩ := h
  obtain ⟨u,hu,g⟩ := g
  exact ⟨t+u,by omega,join0 h g⟩
theorem zeros_add (n k : Nat) (R : List Bool) : zeros (n+k)++R = zeros n++(zeros k++R) := by
  induction n with
  | zero => simp [zeros,rep]
  | succ n ih =>
    rw [show n+1+k=n+k+1 by omega]
    simp only [zeros,rep,List.cons_append,List.nil_append] at *
    exact congrArg (false :: ·) ih

theorem startF (R : List Bool) : run0 table 4 (E R) = some (F 0 R) := by rfl
theorem carry (n : Nat) (R : List Bool) : run0 table 27 (F n (c++R)) = some (F (n+7) R) := by rfl

theorem d_one (L R : List Bool) : run0 table 1 ⟨3,false::L,R⟩ = some ⟨3,L,false::R⟩ := by rfl
theorem reset (n : Nat) (R : List Bool) : run0 table (n+2) (D (n+1) R) = some (E (zeros n++R)) := by
  have h := sweepL table 3 [] [] [false] [false] 1
    d_one (n+1) [true,true] R
  have h' : run0 table (n+1) (D (n+1) R) = some ⟨3,[true,true],false::(zeros n++R)⟩ := by
    simpa only [D,zeros,rep,Nat.one_mul,List.nil_append,List.cons_append] using h
  have g : run0 table 1 ⟨3,[true,true],false::(zeros n++R)⟩ = some (E (zeros n++R)) := by rfl
  rw [show n+2=(n+1)+1 by omega]
  exact join0 h' g

theorem branch0 (n : Nat) (R : List Bool) : Live (F n (a++R)) (E (zeros n++(b++R))) := by
  have h : run0 table 8 (F n (a++R)) = some (D (n+1) (b++R)) := by rfl
  exact live_run (by omega) (join0 h (reset n (b++R)))
theorem branch1 (n : Nat) (R : List Bool) : Live (F n (b++R)) (E (zeros n++(c++R))) := by
  have h : run0 table 10 (F n (b++R)) = some (D (n+3) ([true,true,false,false,false]++R)) := by rfl
  have H := join0 h (reset (n+2) ([true,true,false,false,false]++R))
  exact ⟨10+(n+2+2),by omega,by rw [zeros_add] at H; exact H⟩
theorem terminal0 (n : Nat) : Live (F n [false]) (E (zeros n++short1)) := by
  have h : run0 table 8 (F n [false]) = some (D (n+1) short1) := by rfl
  exact live_run (by omega) (join0 h (reset n short1))
theorem terminal1 (n : Nat) : Live (F n short1) (E (zeros n++short2)) := by
  have h : run0 table 10 (F n short1) = some (D (n+3) short1) := by rfl
  have H := join0 h (reset (n+2) short1)
  exact ⟨10+(n+2+2),by omega,by rw [zeros_add] at H; exact H⟩
theorem terminal2 (n : Nat) : run0 table 27 (F n short2) = some (F (n+7) []) := by rfl
theorem empty (n : Nat) : Live (F n []) (E (zeros n++short1)) := by
  have h : run0 table 8 (F n []) = some (D (n+1) short1) := by rfl
  exact live_run (by omega) (join0 h (reset n short1))

inductive Tri where
  | z | one | two
  | d0 : Tri → Tri | d1 : Tri → Tri | d2 : Tri → Tri

def enc : Tri → List Bool
  | .z => [false]
  | .one => short1
  | .two => short2
  | .d0 q => a++enc q
  | .d1 q => b++enc q
  | .d2 q => c++enc q

def inc : Tri → Tri
  | .z => .one
  | .one => .two
  | .two => .d0 .one
  | .d0 q => .d1 q
  | .d1 q => .d2 q
  | .d2 q => .d0 (inc q)

theorem step (q : Tri) (n : Nat) : Live (F n (enc q)) (E (zeros n++enc (inc q))) := by
  induction q generalizing n with
  | z => exact terminal0 n
  | one => exact terminal1 n
  | two =>
    have h := live_join (live_run (by omega) (terminal2 n)) (empty (n+7))
    obtain ⟨t,ht,h⟩ := h
    rw [zeros_add] at h
    exact ⟨t,ht,h⟩
  | d0 q => exact branch0 n (enc q)
  | d1 q => exact branch1 n (enc q)
  | d2 q ih =>
    have h := live_join (live_run (by omega) (carry n (enc q))) (ih (n+7))
    obtain ⟨t,ht,h⟩ := h
    rw [zeros_add] at h
    exact ⟨t,ht,h⟩

theorem entry : run0 table 6 ⟨0,[],[]⟩ = some (E (enc .z)) := by rfl
def iter : Nat → Tri
  | 0 => .z
  | n+1 => inc (iter n)

theorem arbitrary (n : Nat) : ∃ t, n ≤ t ∧ run0 table t ⟨0,[],[]⟩ = some (E (enc (iter n))) := by
  induction n with
  | zero => exact ⟨6,by omega,entry⟩
  | succ n ih =>
    obtain ⟨t,ht,h⟩ := ih
    obtain ⟨u,hu,g⟩ := live_join (live_run (by omega) (startF (enc (iter n)))) (step (iter n) 0)
    exact ⟨t+u,by omega,join0 h g⟩

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨t,ht,h⟩ := arbitrary n
  have hz : (Agent50Zipper.zrun table t start).map project = some (E (enc (iter n))) :=
    (run_project table t start).trans h
  cases he : Agent50Zipper.zrun table t start with
  | none => simp [he] at hz
  | some w =>
    have H := Agent50Zipper.zrun_sound table m hm t start w he
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he' : run m n blank with
    | none => simp [he'] at H
    | some c => rfl
#print axioms step
#print axioms never
end BB6.Agent29D122TernarySeven
