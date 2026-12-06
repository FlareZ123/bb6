import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.E01LF1987
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,false,5⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨true,false,5⟩)
  | 5,false => some (some ⟨true,false,0⟩)
  | 5,true => some (some ⟨false,false,5⟩)
  | _,_ => none

def P : List Bool := [true,false,true,false]
def Q : List Bool := [false,true,false,true]
def S : List Bool := [false,true]
def tail (b : Bool) : List Bool := if b then [true,true,true] else [true]
def home (n : Nat) (b : Bool) : Z0 := ⟨0,[],rep P (n+1)++tail b⟩

theorem setup (R : List Bool) : run0 table 4 ⟨0,[],P++R⟩ = some ⟨0,false::Q,R⟩ := by rfl
theorem forward (L R : List Bool) : run0 table 4 ⟨0,false::L,P++R⟩ = some ⟨0,false::(Q++L),R⟩ := by rfl
theorem short (L : List Bool) : run0 table 8 ⟨0,false::L,tail false⟩ = some ⟨0,true::S++L,tail true⟩ := by rfl
theorem long (L : List Bool) : run0 table 2 ⟨0,false::L,tail true⟩ = some ⟨0,true::S++L,tail false⟩ := by rfl
theorem back (L R : List Bool) : run0 table 4 ⟨0,true::S++Q++L,R⟩ = some ⟨0,true::S++L,P++R⟩ := by rfl
theorem finish (R : List Bool) : run0 table 4 ⟨0,true::S,R⟩ = some ⟨0,[],P++R⟩ := by rfl

theorem rep_snoc_local (W : List Bool) (n : Nat) : rep W n++W = W++rep W n := by
  induction n with
  | zero => simp [rep]
  | succ n ih => simp only [rep,List.append_assoc,ih]

theorem scan (n : Nat) (L R : List Bool) : run0 table (4*n) ⟨0,false::L,rep P n++R⟩ = some ⟨0,false::(rep Q n++L),R⟩ := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm (4*n) 4]
    have h := join0 (forward L (rep P n++R)) (ih (Q++L))
    simpa only [rep,List.append_assoc,← List.append_assoc (rep Q n) Q L,rep_snoc_local Q n] using h

theorem drain (n : Nat) (R : List Bool) : run0 table (4*n) ⟨0,true::S++rep Q n,R⟩ = some ⟨0,true::S,rep P n++R⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm (4*n) 4]
    have h := join0 (back (rep Q n) R) (ih (P++R))
    simpa only [rep,List.append_assoc,← List.append_assoc (rep P n) P R,rep_snoc_local P n] using h

def phaseCost (n : Nat) (b : Bool) := 4+4*n+(if b then 2 else 8)+4*(n+1)+4

theorem phase (n : Nat) (b : Bool) : run0 table (phaseCost n b) (home n b) = some (home (n+1) (!b)) := by
  have h1 := setup (rep P n++tail b)
  have h2 := scan n Q (tail b)
  have H := join0 h1 h2
  rw [rep_snoc_local Q n] at H
  have h3 : run0 table (if b then 2 else 8) ⟨0,false::rep Q (n+1),tail b⟩ = some ⟨0,true::S++rep Q (n+1),tail (!b)⟩ := by
    cases b
    · exact short _
    · exact long _
  have h4 := drain (n+1) (tail (!b))
  have h5 := finish (rep P (n+1)++tail (!b))
  have hh := join0 (join0 (join0 H h3) h4) h5
  simpa only [phaseCost,home,rep,List.append_assoc] using hh

def family (n : Nat) := home (22+2*n) false
def cost (n : Nat) := phaseCost (22+2*n) false + phaseCost (22+2*n+1) true

theorem entry : run0 table 3145 ⟨0,[],[]⟩ = some (family 0) := by rfl

theorem growth (n : Nat) : run0 table (cost n) (family n) = some (family (n+1)) := by
  have H := join0 (phase (22+2*n) false) (phase (22+2*n+1) true)
  simpa only [cost,family,Bool.not_true,show 22+2*n+1+1=22+2*(n+1) by omega] using H

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 3145 cost entry
    (by intro n; unfold cost phaseCost; omega) growth m hm

#print axioms phase
#print axioms growth
#print axioms never
end BB6.Agent19Raw40.E01LF1987
