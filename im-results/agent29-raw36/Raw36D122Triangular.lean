import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent29D122Triangular
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true  => some (some ⟨true,false,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true  => some (some ⟨false,false,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true  => none
  | 3,false => some (some ⟨false,false,3⟩)
  | 3,true  => some (some ⟨true,true,4⟩)
  | 4,false => some (some ⟨false,false,0⟩)
  | 4,true  => some (some ⟨true,true,5⟩)
  | 5,false => some (some ⟨true,true,3⟩)
  | 5,true  => some (some ⟨false,true,1⟩)
  | _,_ => none

def U (n : Nat) : List Bool := rep [true] n

def X (a b : Nat) : Z0 :=
  ⟨2,[false,true,false] ++ U (4*a+4), U (4*b) ++ [false]⟩

def Y (a b : Nat) : Z0 :=
  ⟨2,[false,true,false] ++ U (4*a+4), U (4*b+1) ++ [false,false]⟩

theorem entry : run0 table 54 ⟨0,[],[]⟩ = some (X 0 0) := by rfl

theorem transfer (L R : List Bool) :
    run0 table 26 ⟨2,[false,true,false,true] ++ L,[true,true,true,true] ++ R⟩ =
    some ⟨2,[false,true,false,true,true,true,true,true] ++ L,R⟩ := by rfl

theorem x_transfer (a b : Nat) :
    run0 table 26 (X a (b+1)) = some (X (a+1) b) := by
  exact transfer (U (4*a+3)) (U (4*b) ++ [false])

theorem y_transfer (a b : Nat) :
    run0 table 26 (Y a (b+1)) = some (Y (a+1) b) := by
  exact transfer (U (4*a+3)) (U (4*b+1) ++ [false,false])

theorem a_sweep_one (L R : List Bool) :
    run0 table 1 ⟨0,true::L,R⟩ = some ⟨0,L,true::R⟩ := by rfl

theorem a_sweep (n : Nat) (R : List Bool) :
    run0 table n ⟨0,U n,R⟩ = some ⟨0,[],U n ++ R⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h := join0 (a_sweep_one (U n) R) (ih (true::R))
    rw [show 1+n=n+1 by omega] at h
    have ht : U n ++ true::R = U (n+1) ++ R := by
      change rep [true] n ++ ([true] ++ R) = ([true] ++ rep [true] n) ++ R
      rw [← List.append_assoc,rep_snoc]
    rw [ht] at h
    exact h

theorem x_first (a : Nat) :
    run0 table 13 (X a 0) = some ⟨0,U (4*a+6),[false,false]⟩ := by rfl

theorem y_first (a : Nat) :
    run0 table 24 (Y a 0) = some ⟨0,U (4*a+9),[false]⟩ := by rfl

theorem tail (R : List Bool) :
    run0 table 21 ⟨0,[],[true,true,true,true,true,true]++R⟩ =
    some ⟨2,[false,true,false,true,true,true,true],true::R⟩ := by rfl

theorem x_end (a : Nat) :
    run0 table (40+4*a) (X a 0) = some (Y 0 a) := by
  rw [show 40+4*a=13+(4*a+6)+21 by omega]
  exact join0 (join0 (x_first a) (a_sweep (4*a+6) [false,false]))
    (tail (U (4*a) ++ [false,false]))

theorem y_end (a : Nat) :
    run0 table (54+4*a) (Y a 0) = some (X 0 (a+1)) := by
  rw [show 54+4*a=24+(4*a+9)+21 by omega]
  exact join0 (join0 (y_first a) (a_sweep (4*a+9) [false]))
    (tail (U (4*a+3) ++ [false]))

theorem x_all (a b : Nat) :
    run0 table (26*b) (X a b) = some (X (a+b) 0) := by
  induction b generalizing a with
  | zero => rfl
  | succ b ih =>
    rw [show 26*(b+1)=26+26*b by omega, show a+(b+1)=(a+1)+b by omega]
    exact join0 (x_transfer a b) (ih (a+1))

theorem y_all (a b : Nat) :
    run0 table (26*b) (Y a b) = some (Y (a+b) 0) := by
  induction b generalizing a with
  | zero => rfl
  | succ b ih =>
    rw [show 26*(b+1)=26+26*b by omega, show a+(b+1)=(a+1)+b by omega]
    exact join0 (y_transfer a b) (ih (a+1))

theorem epoch (n : Nat) :
    run0 table (120+60*n) (X n 0) = some (X (n+1) 0) := by
  rw [show 120+60*n=(40+4*n)+(26*n)+(54+4*n)+(26*(n+1)) by omega]
  have h1 := x_end n
  have h2 : run0 table (26*n) (Y 0 n) = some (Y n 0) := by simpa using y_all 0 n
  have h3 := y_end n
  have h4 : run0 table (26*(n+1)) (X 0 (n+1)) = some (X (n+1) 0) := by simpa using x_all 0 (n+1)
  exact join0 (join0 (join0 h1 h2) h3) h4

def epochTime (n : Nat) : Nat := 54 + 90*n + 30*n*n

theorem epoch_time (n : Nat) :
    run0 table (epochTime n) ⟨0,[],[]⟩ = some (X n 0) := by
  induction n with
  | zero => exact entry
  | succ n ih =>
    have h := join0 ih (epoch n)
    have ht : epochTime (n+1) = epochTime n + (120+60*n) := by
      simp only [epochTime,Nat.mul_succ,Nat.add_mul]
      omega
    rw [ht]
    exact h

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table (fun n => X n 0) 54 (fun n => 120+60*n)
    entry (by intro n; omega) epoch m hm

#print axioms entry
#print axioms transfer
#print axioms x_end
#print axioms y_end
#print axioms epoch
#print axioms epoch_time
#print axioms never
end BB6.Agent29D122Triangular
