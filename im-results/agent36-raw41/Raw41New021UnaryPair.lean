import SweepPumping

namespace BB6.Agent36Raw41Child021
open BB6Coverage BB6Coverage.Agent31Pump
set_option maxRecDepth 10000
set_option maxHeartbeats 0

/-- The two literal tables differ only in F1; F0 is the sole hole. -/
def table (b : Bool) : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,3⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,true,0⟩)
  | 4,false => some (some ⟨false,true,2⟩)
  | 4,true => some (some ⟨true,true,5⟩)
  | 5,true => if b then some (some ⟨true,false,1⟩) else some (some ⟨false,false,2⟩)
  | _,_ => none

abbrev Z (n : Nat) := List.replicate n false
abbrev O (n : Nat) := List.replicate n true

def E (a : Nat) (L : List Bool) : Z0 := ⟨4,Z a ++ true :: L,[]⟩
def F (a c : Nat) (L : List Bool) : Z0 := ⟨4,true :: Z a ++ true :: true :: L,O c⟩

private theorem rep_add (b : Bool) (n k : Nat) :
    List.replicate (n+k) b = List.replicate n b ++ List.replicate k b :=
  List.replicate_append_replicate.symm

private theorem zadd (n k : Nat) : Z (n+k) = Z n ++ Z k := rep_add false n k
private theorem oadd (n k : Nat) : O (n+k) = O n ++ O k := rep_add true n k

private theorem dSweep (b : Bool) (n : Nat) (L R : List Bool) :
    run0 (table b) n ⟨3,Z n ++ L,R⟩ = some ⟨3,L,O n ++ R⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h : run0 (table b) 1 ⟨3,Z (n+1) ++ L,R⟩ = some ⟨3,Z n ++ L,true::R⟩ := by rfl
    have h' := join0 h (ih (true::R))
    have eq : O n ++ true::R = O (n+1) ++ R := by
      rw [oadd n 1]
      exact (List.append_assoc (O n) [true] R).symm
    simpa only [eq, Nat.add_comm 1 n] using h'

/-- Common setup: two right steps, zero-to-one D sweep, six steps into E1.
The untouched tail and the right run length are arbitrary. -/
theorem setup (b : Bool) (a : Nat) (L : List Bool) :
    run0 (table b) (a+12) (E (a+2) L) = some (F 2 a L) := by
  have h0 : run0 (table b) 2 (E (a+2) L) = some ⟨3,Z (a+4) ++ true::L,[]⟩ := by
    unfold E
    rw [show a+2=2+a by omega,show a+4=4+a by omega,zadd 2 a,zadd 4 a]
    rfl
  have h1 := dSweep b (a+4) (true::L) []
  have h2 : run0 (table b) 6 ⟨3,true::L,O (a+4) ++ []⟩ = some (F 2 a L) := by
    rw [List.append_nil,show a+4=4+a by omega,oadd 4 a]
    rfl
  simpa only [show 2+(a+4)+6=a+12 by omega] using join0 (join0 h0 h1) h2

private theorem pump20_one (L R : List Bool) :
    run0 (table false) 5 ⟨4,true::L,true::true::true::R⟩ =
      some ⟨4,true::false::false::false::L,R⟩ := by rfl

private theorem pump21_one (L R : List Bool) :
    run0 (table true) 4 ⟨4,true::L,true::true::R⟩ =
      some ⟨4,true::false::false::L,R⟩ := by rfl

private theorem pump20 (n a c : Nat) (L : List Bool) :
    run0 (table false) (5*n) (F a (3*n+c) L) = some (F (a+3*n) c L) := by
  induction n generalizing a with
  | zero => simp [F,run0]
  | succ n ih =>
    have h := pump20_one (Z a ++ true::true::L) (O (3*n+c))
    have h' : run0 (table false) 5 (F a (3*(n+1)+c) L) = some (F (a+3) (3*n+c) L) := by
      rw [show 3*(n+1)+c=3+(3*n+c) by omega,show a+3=3+a by omega]
      unfold F
      rw [oadd, zadd]
      exact h
    simpa only [show 5*(n+1)=5+5*n by omega,show a+3+3*n=a+3*(n+1) by omega] using join0 h' (ih (a+3))

private theorem pump21 (n a c : Nat) (L : List Bool) :
    run0 (table true) (4*n) (F a (2*n+c) L) = some (F (a+2*n) c L) := by
  induction n generalizing a with
  | zero => simp [F,run0]
  | succ n ih =>
    have h := pump21_one (Z a ++ true::true::L) (O (2*n+c))
    have h' : run0 (table true) 4 (F a (2*(n+1)+c) L) = some (F (a+2) (2*n+c) L) := by
      rw [show 2*(n+1)+c=2+(2*n+c) by omega,show a+2=2+a by omega]
      unfold F
      rw [oadd, zadd]
      exact h
    simpa only [show 4*(n+1)=4+4*n by omega,show a+2+2*n=a+2*(n+1) by omega] using join0 h' (ih (a+2))

private theorem finish20_1 (a : Nat) (L : List Bool) :
    run0 (table false) 3 (F a 1 L) = some (E (a+2) (true::L)) := by
  rw [show a+2=2+a by omega]
  unfold F E
  rw [zadd]
  rfl

private theorem finish20_2 (a : Nat) (L : List Bool) :
    run0 (table false) 5 (F a 2 L) = some (E (a+4) (true::L)) := by
  rw [show a+4=4+a by omega]
  unfold F E
  rw [zadd]
  rfl

private theorem finish21 (a : Nat) (L : List Bool) :
    run0 (table true) 4 (F a 1 L) = some (E (a+3) (true::L)) := by
  rw [show a+3=3+a by omega]
  unfold F E
  rw [zadd]
  rfl

/-- Exact two residue classes of leaf20's surviving recurrence. -/
theorem return20_0 (n : Nat) (L : List Bool) :
    run0 (table false) (8*n+16) (E (3*n+3) L) = some (E (3*n+4) (true::L)) := by
  have h0 := setup false (3*n+1) L
  have h1 := pump20 n 2 1 L
  have h2 := finish20_1 (2+3*n) L
  simpa only [show 3*n+1+2=3*n+3 by omega,show 2+3*n+2=3*n+4 by omega,show (3*n+1+12)+5*n+3=8*n+16 by omega] using join0 (join0 h0 h1) h2

theorem return20_1 (n : Nat) (L : List Bool) :
    run0 (table false) (8*n+19) (E (3*n+4) L) = some (E (3*(n+1)+3) (true::L)) := by
  have h0 := setup false (3*n+2) L
  have h1 := pump20 n 2 2 L
  have h2 := finish20_2 (2+3*n) L
  simpa only [show 3*n+2+2=3*n+4 by omega,show 2+3*n+4=3*(n+1)+3 by omega,show (3*n+2+12)+5*n+5=8*n+19 by omega] using join0 (join0 h0 h1) h2

/-- Exact odd-zero-count recurrence for leaf21. -/
theorem return21 (n : Nat) (L : List Bool) :
    run0 (table true) (6*n+17) (E (2*n+3) L) = some (E (2*(n+1)+3) (true::L)) := by
  have h0 := setup true (2*n+1) L
  have h1 := pump21 n 2 1 L
  have h2 := finish21 (2+2*n) L
  simpa only [show 2*n+1+2=2*n+3 by omega,show 2+2*n+3=2*(n+1)+3 by omega,show (2*n+1+12)+4*n+4=6*n+17 by omega] using join0 (join0 h0 h1) h2

def family20 (n : Nat) : Z0 := E (3*n+3) (O (2*n+3))
def family21 (n : Nat) : Z0 := E (2*n+3) (O (n+3))

theorem growth20 (n : Nat) : run0 (table false) (16*n+35) (family20 n) = some (family20 (n+1)) := by
  have h := join0 (return20_0 n (O (2*n+3))) (return20_1 n (true::O (2*n+3)))
  simpa only [family20,show (8*n+16)+(8*n+19)=16*n+35 by omega,show 2*(n+1)+3=(2*n+3)+2 by omega,List.replicate_succ] using h

theorem growth21 (n : Nat) : run0 (table true) (6*n+17) (family21 n) = some (family21 (n+1)) := by
  simpa only [family21,show n+1+3=(n+3)+1 by omega,List.replicate_succ] using return21 n (O (n+3))

theorem never20 (m : Machine) (hm : compatible (table false) m) : NeverHalts m := by
  apply never_of_growth (table false) family20 20 (fun n => 16*n+35) _ _ growth20 m hm
  · rfl
  · intro n; omega

theorem never21 (m : Machine) (hm : compatible (table true) m) : NeverHalts m := by
  apply never_of_growth (table true) family21 20 (fun n => 6*n+17) _ _ growth21 m hm
  · rfl
  · intro n; omega

#print axioms return20_0
#print axioms return20_1
#print axioms return21
#print axioms never20
#print axioms never21
end BB6.Agent36Raw41Child021
