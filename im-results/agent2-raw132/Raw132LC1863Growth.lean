import FARCheck
import SweepPumping
import Agent46CanonicalCut

namespace BB6.Agent2Raw132LC1863
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
set_option maxRecDepth 10000
set_option maxHeartbeats 0

def table : PartialMachine := FAR.fromCodes [7,20,11,6,13,21,17,23,10,24,2,0]
def O (n : Nat) : List Bool := List.replicate n true

theorem O_add (n m : Nat) : O (n+m) = O n ++ O m := by
  induction n with
  | zero => simp [O]
  | succ n ih =>
    rw [show n+1+m=(n+m)+1 by omega]
    simp only [O, List.replicate_succ, List.cons_append] at *
    exact congrArg (true :: ·) ih

theorem right_start (R : List Bool) :
  run0 table 4 ⟨1,[],[true,true] ++ R⟩ = some ⟨1,[false,true,true],R⟩ := by rfl

theorem right_pair (L R : List Bool) :
  run0 table 4 ⟨1,false::L,[true,true] ++ R⟩ = some ⟨1,false::true::true::L,R⟩ := by rfl

theorem right_sweep (k : Nat) (L R : List Bool) :
  run0 table (4*k) ⟨1,false::L,O (2*k) ++ R⟩ = some ⟨1,false::(O (2*k) ++ L),R⟩ := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    have h := join0 (right_pair L (O (2*k) ++ R)) (ih (true::true::L))
    rw [show 4*(k+1)=4+4*k by omega, show 2*(k+1)=2+2*k by omega, O_add]
    have e : O (2*k) ++ [true,true] = O 2 ++ O (2*k) := by
      change O (2*k) ++ O 2 = O 2 ++ O (2*k)
      rw [← O_add, ← O_add, Nat.add_comm]
    have he : O (2*k) ++ true::true::L = (O 2 ++ O (2*k)) ++ L := by
      rw [← e, List.append_assoc]; rfl
    rw [he] at h
    simpa only [show O 2 = [true,true] by rfl,List.append_assoc] using h

theorem left_one (L R : List Bool) :
  run0 table 1 ⟨1,true::L,R⟩ = some ⟨1,L,true::R⟩ := by rfl

theorem left_sweep (k : Nat) (R : List Bool) :
  run0 table k ⟨1,O k,R⟩ = some ⟨1,[],O k ++ R⟩ := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    have h := join0 (left_one (O k) R) (ih (true::R))
    rw [show k+1=1+k by omega, O_add]
    have he : O k ++ true::R = (O 1 ++ O k) ++ R := by
      rw [show true::R = O 1 ++ R by rfl, ← List.append_assoc, ← O_add, Nat.add_comm k 1, O_add]
    rw [he] at h
    exact h

theorem middle_even (L : List Bool) :
  run0 table 10 ⟨1,false::L,[]⟩ = some ⟨1,true::true::true::L,[false,true]⟩ := by rfl

theorem middle_odd (L : List Bool) :
  run0 table 4 ⟨1,false::L,[true,false,true]⟩ = some ⟨1,true::true::true::L,[true]⟩ := by rfl

theorem right_all (k : Nat) (R : List Bool) :
  run0 table (4+4*k) ⟨1,[],O (2*k+2) ++ R⟩ = some ⟨1,false::O (2*k+2),R⟩ := by
  have h := join0 (right_start (O (2*k) ++ R)) (right_sweep k [true,true] R)
  have he : O (2*k) ++ [true,true] = O (2*k+2) := by
    rw [O_add]; rfl
  rw [he] at h
  have hi : O (2*k+2) ++ R = [true,true] ++ (O (2*k) ++ R) := by
    rw [show 2*k+2=2+2*k by omega, O_add, List.append_assoc]; rfl
  rw [hi]; exact h

def even (k : Nat) : Z0 := ⟨1,[],O (2*k+2)⟩
def odd (k : Nat) : Z0 := ⟨1,[],O (2*k+5) ++ [false,true]⟩

theorem even_to_odd (k : Nat) : run0 table (6*k+19) (even k) = some (odd k) := by
  have h1 := right_all k []
  simp only [List.append_nil] at h1
  have h2 := middle_even (O (2*k+2))
  have h12 := join0 h1 h2
  have he : true::true::true::O (2*k+2) = O (2*k+5) := by
    rw [show 2*k+5=3+(2*k+2) by omega, O_add 3 (2*k+2)]; rfl
  rw [he] at h12
  have h := join0 h12 (left_sweep (2*k+5) [false,true])
  rw [show 4+4*k+10+(2*k+5)=6*k+19 by omega] at h
  exact h

theorem odd_to_even (k : Nat) : run0 table (6*k+19) (odd k) = some (even (k+3)) := by
  have h1 := right_all (k+1) [true,false,true]
  have he : O (2*k+5) ++ [false,true] = O (2*(k+1)+2) ++ [true,false,true] := by
    rw [show 2*k+5=(2*(k+1)+2)+1 by omega, O_add, List.append_assoc]; rfl
  have h2 := middle_odd (O (2*(k+1)+2))
  have h12 := join0 h1 h2
  rw [← he] at h12
  have hleft : true::true::true::O (2*(k+1)+2) = O (2*k+7) := by
    rw [show 2*k+7=3+(2*(k+1)+2) by omega, O_add 3 (2*(k+1)+2)]; rfl
  rw [hleft] at h12
  have h := join0 h12 (left_sweep (2*k+7) [true])
  rw [show 4+4*(k+1)+4+(2*k+7)=6*k+19 by omega] at h
  have hout : O (2*k+7) ++ [true] = O (2*(k+3)+2) := by
    rw [show 2*(k+3)+2=(2*k+7)+1 by omega, O_add (2*k+7) 1]; rfl
  rw [hout] at h
  exact h

def family (n : Nat) : Z0 := even (15+3*n)
theorem entry : run0 table 808 ⟨0,[],[]⟩ = some (family 0) := by rfl

theorem growth (n : Nat) : run0 table (218+36*n) (family n) = some (family (n+1)) := by
  have h := join0 (even_to_odd (15+3*n)) (odd_to_even (15+3*n))
  rw [show 6*(15+3*n)+19+(6*(15+3*n)+19)=218+36*n by omega,
      show 15+3*n+3=15+3*(n+1) by omega] at h
  exact h

theorem cover (B : Nat) : Cover (WeightedBound B) (FAR.fromCodes [7,20,11,6,13,21,17,23,10,24,2,0]) := by
  apply Cover.leaf
  intro m hm
  exact weighted_of_never B m (never_of_growth table family 808 (fun n => 218+36*n) entry (by intro n; omega) growth m hm)

#print axioms entry
#print axioms growth
#print axioms cover
end BB6.Agent2Raw132LC1863
