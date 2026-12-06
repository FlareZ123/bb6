import SweepPumping
namespace BB6.Agent32Raw30OneREOneLAR41
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
set_option maxHeartbeats 400000
set_option maxRecDepth 10000
def table : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,3⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => none
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨true,false,5⟩)
  | 4,false => some (some ⟨true,false,0⟩)
  | 4,true => some (some ⟨true,true,4⟩)
  | 5,false => some (some ⟨false,true,5⟩)
  | 5,true => some (some ⟨true,true,0⟩)
  | _,_ => none

def o : Nat → List Bool
  | 0 => []
  | n+1 => true::o n
def z : Nat → List Bool
  | 0 => []
  | n+1 => false::z n

theorem o_add (a b : Nat) : o (a+b) = o a ++ o b := by
  induction a with
  | zero => simp [o]
  | succ a ih =>
    rw [show a+1+b=(a+b)+1 by omega,o,o,ih]
    rfl
theorem z_add (a b : Nat) : z (a+b) = z a ++ z b := by
  induction a with
  | zero => simp [z]
  | succ a ih =>
    rw [show a+1+b=(a+b)+1 by omega,z,z,ih]
    rfl

def tailWord : List Bool := [false,true,true,true,false]
def S : List Bool := [false,true]++tailWord
def Q : List Bool := o 5++tailWord
def A (L R : List Bool) : Z0 := ⟨0,L,R⟩
def C (R : List Bool) : Z0 := ⟨2,Q,R⟩
def Efront (L R : List Bool) : Z0 := ⟨4,R.headD false::L,R.tail⟩
theorem enter (R : List Bool) : run0 table 1 (C R) = some (Efront Q R) := rfl
theorem Escan1 (L R : List Bool) :
    run0 table 1 (Efront L (true::R)) = some (Efront (true::L) R) := rfl
theorem Escan (k : Nat) (L R : List Bool) :
    run0 table k (Efront L (o k++R)) = some (Efront (o k++L) R) := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    have h := join0 (Escan1 L (o k++R)) (ih (true::L))
    rw [show 1+k=k+1 by omega] at h
    have hh : o k++true::L = o (k+1)++L := by
      rw [o_add,List.append_assoc]; rfl
    rw [hh] at h
    exact h
theorem Efinish (L R : List Bool) (h : R.headD false = false) :
    run0 table 1 (Efront L R) = some (A L (true::R.tail)) := by
  cases R with
  | nil => rfl
  | cons b R =>
    cases b
    · rfl
    · contradiction
theorem erase1 (L R : List Bool) :
    run0 table 3 (A (true::true::true::L) R) = some (A (true::true::L) (false::R)) := rfl
theorem erase (k : Nat) (L R : List Bool) :
    run0 table (3*k) (A (o (k+2)++L) R) =
      some (A (true::true::L) (z k++R)) := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    have h1 := erase1 (o k++L) R
    have h2 := ih (false::R)
    have hL : o (k+2)++L = true::true::(o k++L) := by
      rw [show k+2=2+k by omega,o_add,List.append_assoc]; rfl
    rw [hL] at h2
    have hh := join0 h1 h2
    rw [show 3+3*k=3*(k+1) by omega] at hh
    have hz : z k++false::R = z (k+1)++R := by
      rw [z_add,List.append_assoc]; rfl
    rw [hz] at hh
    have hL2 : o (k+1+2)++L = true::true::true::(o k++L) := by
      rw [show k+1+2=3+k by omega,o_add,List.append_assoc]; rfl
    rw [hL2]
    exact hh
theorem finish (R : List Bool) :
    run0 table 4 (A (true::true::tailWord) R) = some (A S R) := rfl
theorem setup (R : List Bool) :
    run0 table 5 (A S (z 3++R)) = some (C R) := rfl

def lead : List Bool → Nat
  | true::R => 1+lead R
  | _ => 0
def suffix : List Bool → List Bool
  | true::R => suffix R
  | R => R
def inc : List Bool → List Bool
  | [] => [true]
  | false::R => true::R
  | true::R => false::inc R

theorem split (R : List Bool) : R = o (lead R)++suffix R := by
  induction R with
  | nil => rfl
  | cons b R ih =>
    cases b
    · rfl
    · change true::R = o (1+lead R)++suffix R
      rw [show 1+lead R=lead R+1 by omega,o]
      exact congrArg (List.cons true) ih

theorem inc_split (R : List Bool) :
    inc R = z (lead R)++true::(suffix R).tail := by
  induction R with
  | nil => rfl
  | cons b R ih =>
    cases b
    · rfl
    · change false::inc R = z (1+lead R)++true::(suffix R).tail
      rw [show 1+lead R=lead R+1 by omega,z]
      exact congrArg (List.cons false) ih

theorem suffix_zero (R : List Bool) : (suffix R).headD false = false := by
  induction R with
  | nil => rfl
  | cons b R ih => cases b <;> first | rfl | exact ih

theorem returnStep (R : List Bool) :
    run0 table (20+4*lead R) (C R) = some (C (inc R)) := by
  let k := lead R
  let U := suffix R
  have h1 := enter R
  have h2 := Escan k Q U
  have hr := split R
  change R = o k++U at hr
  rw [← hr] at h2
  have h3 := Efinish (o k++Q) U (suffix_zero R)
  have h4 := erase (k+3) tailWord (true::U.tail)
  have hL : o (k+3+2)++tailWord = o k++Q := by
    unfold Q
    rw [show k+3+2=k+5 by omega,o_add,List.append_assoc]
  rw [hL] at h4
  have h5 := finish (z (k+3)++true::U.tail)
  have h6 := setup (inc R)
  have hz : z (k+3)++true::U.tail = z 3++inc R := by
    rw [show k+3=3+k by omega,z_add,List.append_assoc,inc_split]
  rw [hz] at h5
  rw [hz] at h4
  have h := join0 (join0 (join0 (join0 (join0 h1 h2) h3) h4) h5) h6
  rw [show 1+k+1+3*(k+3)+4+5=20+4*k by omega] at h
  exact h

def word : Nat → List Bool
  | 0 => []
  | n+1 => inc (word n)
def family (n : Nat) : Z0 := C (word n)
def clock (n : Nat) := 20+4*lead (word n)
theorem seed : run0 table 28 ⟨0,[],[]⟩ = some (family 0) := rfl
theorem pump (n : Nat) : run0 table (clock n) (family n) = some (family (n+1)) :=
  returnStep (word n)
theorem positive (n : Nat) : 0 < clock n := by unfold clock; omega
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 28 clock seed positive pump m hm
#print axioms returnStep
#print axioms never
end BB6.Agent32Raw30OneREOneLAR41
