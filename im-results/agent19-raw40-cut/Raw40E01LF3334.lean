import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.E01LF3334
open BB6Coverage BB6Coverage.Agent31Pump

def table (f : Bool) : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,0⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨true,false,5⟩)
  | 5,false => some (some ⟨true,true,if f then 5 else 2⟩)
  | 5,true => some (some ⟨false,true,0⟩)
  | _,_ => none

def Z : List Bool := [false]
def O : List Bool := [true]
def ZZ : List Bool := [false,false]
def OO : List Bool := [true,true]
def OOO : List Bool := [true,true,true]
def D : List Bool := [true,true,false]
def E : List Bool := [false,true,true]
def M : List Bool := [false,true,true,true]
def K : List Bool := [false,true,true]
def home (n : Nat) : Z0 := ⟨0,[true,false,true],[false,false,true,true,true]++rep Z (2*n)++rep OOO (2*n)++M⟩

theorem setup (f : Bool) (R : List Bool) : run0 (table f) 44 ⟨0,[true,false,true],[false,false,true,true,true]++R⟩ = some ⟨0,[false,false,true,true,true,true,false,true,true],true::R⟩ := by cases f <;> rfl
theorem zpair (f : Bool) (L R : List Bool) : run0 (table f) 14 ⟨0,[false,false,true,true]++L,[true,false,false]++R⟩ = some ⟨0,[false,false,true,true]++OO++L,true::R⟩ := by cases f <;> rfl
theorem opair (f : Bool) (L R : List Bool) : run0 (table f) 7 ⟨0,ZZ++L,[true,true,true,true]++R⟩ = some ⟨0,ZZ++D++L,true::R⟩ := by cases f <;> rfl
theorem turn (f : Bool) (L : List Bool) : run0 (table f) 60 ⟨0,ZZ++OO++E++L,[true,false,true,true,true]⟩ = some ⟨0,[false,false,true,true,true]++E++E++L,[false,false,false,false,true,true,true]⟩ := by cases f <;> rfl
theorem drainBlock (f : Bool) (L R : List Bool) : run0 (table f) 19 ⟨0,[false,false,true,true,true]++E++L,[false,false,false]++R⟩ = some ⟨0,[false,false,true,true,true]++L,[false,false,false]++OOO++R⟩ := by cases f <;> rfl
theorem fill (f : Bool) (L R : List Bool) : run0 (table f) 6 ⟨0,ZZ++L,[false,false,false]++R⟩ = some ⟨0,[true,false]++L,OOO++R⟩ := by cases f <;> rfl
theorem drainOne (f : Bool) (L R : List Bool) : run0 (table f) 3 ⟨0,[true,false,true]++L,R⟩ = some ⟨0,[true,false]++L,false::R⟩ := by cases f <;> rfl
theorem finish (f : Bool) (R : List Bool) : run0 (table f) 16 ⟨0,[true,false,false,true,true],[false,false,false]++R⟩ = some ⟨0,[true,false,true],[false,false,true,true,true]++R⟩ := by cases f <;> rfl

theorem rep_add (P : List Bool) (m n : Nat) : rep P (m+n) = rep P m++rep P n := by
  induction m with
  | zero => simp [rep]
  | succ m ih => rw [show m+1+n=m+n+1 by omega]; simp only [rep,ih,List.append_assoc]
theorem rep_snoc_local (P : List Bool) (n : Nat) : rep P n++P = P++rep P n := by
  induction n with
  | zero => simp [rep]
  | succ n ih => simp only [rep,List.append_assoc,ih]
theorem rep_double (P : List Bool) (n : Nat) : rep (P++P) n = rep P (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2+2*n by omega,rep_add P 2 (2*n)]
    change (P++P)++rep (P++P) n = rep P 2++rep P (2*n)
    rw [ih]
    simp only [rep,List.append_nil]
theorem rot (n : Nat) : rep D n++OO = OO++rep E n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rep,List.append_assoc,ih]
    rfl

theorem scanZeros (f : Bool) (n : Nat) (L R : List Bool) : run0 (table f) (14*n) ⟨0,[false,false,true,true]++L,true::(rep ZZ n++R)⟩ = some ⟨0,[false,false,true,true]++rep OO n++L,true::R⟩ := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm (14*n) 14]
    have h := join0 (zpair f L (rep ZZ n++R)) (ih (OO++L))
    simpa only [rep,List.append_assoc,← List.append_assoc (rep OO n) OO L,rep_snoc_local OO n,ZZ,List.cons_append,List.nil_append] using h

theorem scanOnes (f : Bool) (n : Nat) (L R : List Bool) : run0 (table f) (7*n) ⟨0,ZZ++L,true::(rep OOO n++R)⟩ = some ⟨0,ZZ++rep D n++L,true::R⟩ := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm (7*n) 7]
    have h := join0 (opair f L (rep OOO n++R)) (ih (D++L))
    simpa only [rep,List.append_assoc,← List.append_assoc (rep D n) D L,rep_snoc_local D n,OOO,List.cons_append,List.nil_append] using h

theorem drainBlocks (f : Bool) (n : Nat) (L R : List Bool) : run0 (table f) (19*n) ⟨0,[false,false,true,true,true]++rep E n++L,[false,false,false]++R⟩ = some ⟨0,[false,false,true,true,true]++L,[false,false,false]++rep OOO n++R⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm (19*n) 19]
    have h := join0 (drainBlock f (rep E n++L) R) (ih (OOO++R))
    simpa only [rep,List.append_assoc,← List.append_assoc (rep OOO n) OOO R,rep_snoc_local OOO n] using h

theorem drainOnes (f : Bool) (n : Nat) (L R : List Bool) : run0 (table f) (3*n) ⟨0,[true,false]++rep O n++L,R⟩ = some ⟨0,[true,false]++L,rep Z n++R⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm (3*n) 3]
    have h := join0 (drainOne f (rep O n++L) R) (ih (false::R))
    change run0 (table f) (3+3*n) _ = some ⟨0,[true,false]++L, rep Z n++(Z++R)⟩ at h
    simpa only [rep,List.append_assoc,← List.append_assoc (rep Z n) Z R,rep_snoc_local Z n,O,List.cons_append,List.nil_append] using h

def leftTail (n : Nat) := rep OO (n+1)++K

def cost (n : Nat) := 44+14*n+7*(2*n)+60+19*(2*n+1)+6+3*(2*n+5)+16

theorem growth (f : Bool) (n : Nat) (hn : 0<n) : run0 (table f) (cost n) (home n) = some (home (n+1)) := by
  have hz : rep Z (2*n) = rep ZZ n := (rep_double Z n).symm
  have ho : rep OO (n+1) = rep O (2*n+2) := by rw [show 2*n+2=2*(n+1) by omega]; exact rep_double O (n+1)
  have h1 := setup f (rep ZZ n++(rep OOO (2*n)++M))
  have h2 := scanZeros f n (OO++K) (rep OOO (2*n)++M)
  have h12 := join0 h1 h2
  have h12' : run0 (table f) (44+14*n) (home n) = some ⟨0,ZZ++OO++leftTail n,true::(rep OOO (2*n)++M)⟩ := by
    have hh : rep OO n++(OO++K) = OO++(rep OO n++K) := by
      rw [← List.append_assoc,rep_snoc_local OO n,List.append_assoc]
    change run0 (table f) (44+14*n) _ = some ⟨0,(ZZ++OO)++(rep OO n++(OO++K)),true::(rep OOO (2*n)++M)⟩ at h12
    rw [hh] at h12
    simpa only [home,hz,leftTail,rep,List.append_assoc] using h12
  have h3 := scanOnes f (2*n) (OO++leftTail n) M
  have h123 := join0 h12' h3
  have h123' : run0 (table f) (44+14*n+7*(2*n)) (home n) = some ⟨0,ZZ++OO++rep E (2*n)++leftTail n,[true,false,true,true,true]⟩ := by
    simpa only [List.append_assoc,← List.append_assoc (rep D (2*n)) OO (leftTail n),rot,M] using h123
  have h4 := turn f (rep E (2*n-1)++leftTail n)
  have h4' : run0 (table f) 60 ⟨0,ZZ++OO++rep E (2*n)++leftTail n,[true,false,true,true,true]⟩ = some ⟨0,[false,false,true,true,true]++rep E (2*n+1)++leftTail n,[false,false,false]++M⟩ := by
    rw [show 2*n=2*n-1+1 by omega,show 2*n-1+1+1=2*n-1+2 by omega]
    simpa only [rep,List.append_assoc,M,List.cons_append,List.nil_append] using h4
  have h5 := drainBlocks f (2*n+1) (leftTail n) M
  have h6 := fill f (OOO++leftTail n) (rep OOO (2*n+1)++M)
  have h7 : run0 (table f) (3*(2*n+5)) ⟨0,[true,false]++OOO++leftTail n,OOO++rep OOO (2*n+1)++M⟩ = some ⟨0,[true,false]++K,rep Z (2*n+5)++rep OOO (2*n+2)++M⟩ := by
    have H := drainOnes f (2*n+5) K (rep OOO (2*n+2)++M)
    have he : rep O (2*n+5) = OOO++rep OO (n+1) := by
      rw [show 2*n+5=3+(2*n+2) by omega,rep_add O 3 (2*n+2),← ho]
      rfl
    rw [he] at H
    simpa only [leftTail,List.append_assoc,show 2*n+2=(2*n+1)+1 by omega,rep] using H
  have h8 : run0 (table f) 16 ⟨0,[true,false]++K,rep Z (2*n+5)++rep OOO (2*n+2)++M⟩ = some (home (n+1)) := by
    rw [show 2*n+5=3+(2*n+2) by omega,rep_add Z 3 (2*n+2)]
    simpa only [home,rep,List.append_assoc,show 2*(n+1)=2*n+2 by omega,Z,K,List.cons_append,List.nil_append] using finish f (rep Z (2*n+2)++(rep OOO (2*n+2)++M))
  have h := join0 (join0 (join0 (join0 (join0 h123' h4') h5) h6) h7) h8
  exact h

def family (n : Nat) := home (n+1)
theorem entry (f : Bool) : run0 (table f) 238 ⟨0,[],[]⟩ = some (family 0) := by cases f <;> rfl
theorem growthFamily (f : Bool) (n : Nat) : run0 (table f) (cost (n+1)) (family n) = some (family (n+1)) := growth f (n+1) (by omega)

theorem never (f : Bool) (m : Machine) (hm : compatible (table f) m) : NeverHalts m :=
  never_of_growth (table f) family 238 (fun n => cost (n+1)) (entry f)
    (fun n => by unfold cost; omega) (growthFamily f) m hm

#print axioms growth
#print axioms never
end BB6.Agent19Raw40.E01LF3334
