import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent32Raw30ZeroRELD57
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,2⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨false,false,5⟩)
  | 4,false => some (some ⟨true,false,3⟩)
  | 4,true => some (some ⟨true,true,4⟩)
  | 5,true => some (some ⟨true,false,0⟩)
  | _,_ => none

def O (n : Nat) := rep [true] n
theorem Oadd (a b : Nat) : O a ++ O b = O (a+b) := by
  induction a with
  | zero => simp [O,rep]
  | succ a ih =>
    rw [show a+1+b=a+b+1 by omega]
    change true::(O a ++ O b) = true::O (a+b)
    rw [ih]

theorem eSweep (n : Nat) (L R : List Bool) :
    run0 table n ⟨4,true::L,O n++R⟩ = some ⟨4,true::(O n++L),R⟩ := by
  simpa only [O,List.cons_append,List.nil_append,Nat.one_mul] using
    sweepR table 4 [true] [] [true] [true] 1 (by intro L R; rfl) n L R

theorem bSweep (n : Nat) (L R : List Bool) :
    run0 table (5*n) ⟨1,O n++L,true::R⟩ =
      some ⟨1,L,true::(O n++R)⟩ := by
  simpa only [O,List.cons_append,List.nil_append] using
    sweepL table 1 [] [true] [true] [true] 5 (by intro L R; rfl) n L R

theorem high (n : Nat) (L X : List Bool) (hx : X.headD false = false) :
    run0 table (6*n+13) ⟨2,true::true::L,O (n+4)++X⟩ =
      some ⟨2,true::true::true::L,O (n+2)++false::true::X.tail⟩ := by
  have a : run0 table 1 ⟨2,true::true::L,O (n+4)++X⟩ =
    some ⟨4,true::false::true::L,O (n+3)++X⟩ := rfl
  have b := eSweep (n+3) (false::true::L) X
  have c : run0 table 8 ⟨4,true::(O (n+3)++false::true::L),X⟩ =
      some ⟨1,O n++false::true::L,true::true::true::false::true::X.tail⟩ := by
    cases X with
    | nil => rfl
    | cons h t => cases h <;> first | rfl | simp at hx
  have d := bSweep n (false::true::L) (true::true::false::true::X.tail)
  have e : run0 table 1 ⟨1,false::true::L,true::(O n++true::true::false::true::X.tail)⟩ =
      some ⟨2,true::true::true::L,O (n+2)++false::true::X.tail⟩ := by
    have H := Oadd n 2
    change O n ++ [true,true] = O (n+2) at H
    rw [← H,List.append_assoc]
    rfl
  have H := join0 (join0 (join0 (join0 a b) c) d) e
  rwa [show 1+(n+3)+8+5*n+1=6*n+13 by omega] at H

def C (a b c : Nat) : Z0 :=
  ⟨2,O (a+2),O (2*b+2)++false::O (c+1)⟩

theorem dec (a b c : Nat) :
    run0 table (12*b+13) (C a (b+1) c) = some (C (a+1) b (c+1)) := by
  have H := high (2*b) (O a) (false::O (c+1)) rfl
  unfold C
  rw [show 2*(b+1)+2=2*b+4 by omega,show a+1+2=a+3 by omega,
      show c+1+1=c+2 by omega,show 6*(2*b)+13=12*b+13 by omega] at *
  exact H

def downCost : Nat → Nat
  | 0 => 0
  | k+1 => 12*k+13+downCost k

theorem down (k a c : Nat) :
    run0 table (downCost k) (C a k c) = some (C (a+k) 0 (c+k)) := by
  induction k generalizing a c with
  | zero => simp [downCost,run0]
  | succ k ih =>
    have H := join0 (dec a k c) (ih (a+1) (c+1))
    simpa only [downCost,show a+1+k=a+(k+1) by omega,
      show c+1+k=c+(k+1) by omega] using H

theorem low (a c : Nat) :
    run0 table 14 (C a 0 c) = some ⟨1,O (a+4),O (c+2)⟩ := rfl

def family (k : Nat) : Z0 := ⟨1,[true],O (2*k+4)⟩
def cost (k : Nat) := 6+(12*k+13)+downCost k+14+5*(k+4)
theorem first : run0 table 18 ⟨0,[],[]⟩ = some (family 0) := rfl
theorem growth (k : Nat) :
    run0 table (cost k) (family k) = some (family (k+1)) := by
  have a : run0 table 6 (family k) = some ⟨2,[true,true],O (2*k+4)⟩ := rfl
  have b : run0 table (12*k+13) ⟨2,[true,true],O (2*k+4)⟩ = some (C 1 k 0) := by
    have H := high (2*k) [] [] rfl
    simpa only [C,O,List.append_nil,List.tail_nil,rep,List.cons_append,List.nil_append,
      show 6*(2*k)+13=12*k+13 by omega] using H
  have c := down k 1 0
  have d := low (1+k) (0+k)
  have e : run0 table (5*(k+4)) ⟨1,O (1+k+4),O (0+k+2)⟩ =
      some (family (k+1)) := by
    have H := bSweep (k+4) [true] (O (k+1))
    have h1 := Oadd (k+4) 1
    have h2 := Oadd (k+4) (k+1)
    change O (k+4) ++ [true] = O (k+4+1) at h1
    rw [h1,h2] at H
    have hL : O (k+4+1) = O (1+k+4) := by
      rw [show k+4+1=1+k+4 by omega]
    have hR : true::O (k+1) = O (0+k+2) := by
      rw [show 0+k+2=k+1+1 by omega]
      rfl
    have hT : true::O (k+4+(k+1)) = O (2*(k+1)+4) := by
      rw [show 2*(k+1)+4=k+4+(k+1)+1 by omega]
      rfl
    rw [hL,hR,hT] at H
    exact H
  exact join0 (join0 (join0 (join0 a b) c) d) e

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 18 cost first (by intro k; unfold cost; omega) growth m hm
#print axioms never
end BB6.Agent32Raw30ZeroRELD57
