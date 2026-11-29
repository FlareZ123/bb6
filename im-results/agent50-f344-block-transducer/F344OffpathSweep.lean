import SweepPumping
import Lean.Elab.Tactic.Omega
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent50F344OffpathSweep
open BB6Coverage BB6Coverage.Agent31Pump

inductive Variant where | re | rf | le
  deriving DecidableEq

def mvC1 : Variant → Move
  | .re => ⟨false,true,4⟩
  | .rf => ⟨false,true,5⟩
  | .le => ⟨true,false,4⟩

def table (v : Variant) : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,2⟩)
  | 1,false => some (some ⟨false,false,0⟩)
  | 2,false => some (some ⟨true,false,3⟩)
  | 2,true => some (some (mvC1 v))
  | 3,false => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨true,true,5⟩)
  | 4,true => some (some ⟨false,false,1⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | 5,true => some (some ⟨false,true,5⟩)
  | _,_ => none

def P : List Bool := [true,true,false]
def J : List Bool := [false,true,true]
def K : List Bool := [true,false,false]
def H : List Bool := [false,false,true]
def U : List Bool := [true,true]
def Z : List Bool := [false,false,false]

def family (k : Nat) : Z0 := ⟨4,[],rep P k ++ U⟩

theorem rep_rotate (A B : List Bool) (n : Nat) :
    rep (A++B) n ++ A = A ++ rep (B++A) n := by
  induction n with
  | zero => simp [rep]
  | succ n ih => simp only [rep,List.append_assoc,ih]

theorem rotP (n : Nat) : rep P n ++ U = U ++ rep J n :=
  rep_rotate U [false] n

theorem rotK (n : Nat) : rep K n ++ [true] = [true] ++ rep H n :=
  rep_rotate [true] [false,false] n

theorem rep_double (A : List Bool) (n : Nat) : rep (A++A) n = rep A (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+2 by omega]
    simp only [rep,ih,List.append_assoc]

theorem first (v : Variant) : run0 (table v) 28 ⟨0,[],[]⟩ = some (family 2) := by
  cases v <;> rfl

theorem startRE (R : List Bool) : run0 (table .re) 6 ⟨4,[],P++P++R⟩ =
    some ⟨4,Z++K++[true],R⟩ := by rfl

theorem oneRE (L R : List Bool) : run0 (table .re) 6 ⟨4,Z++L,(P++P)++R⟩ =
    some ⟨4,Z++(K++K)++L,R⟩ := by rfl

theorem startRF (R : List Bool) : run0 (table .rf) 3 ⟨4,[],P++R⟩ =
    some ⟨5,Z++[true],R⟩ := by rfl

theorem oneRF (L R : List Bool) : run0 (table .rf) 3 ⟨5,Z++L,P++R⟩ =
    some ⟨5,Z++K++L,R⟩ := by rfl

theorem turnRE (L : List Bool) : run0 (table .re) 9 ⟨4,Z++L,U⟩ =
    some ⟨4,K++K++L,U⟩ := by rfl

theorem turnRF (L : List Bool) : run0 (table .rf) 9 ⟨5,Z++L,U⟩ =
    some ⟨4,K++K++L,U⟩ := by rfl

theorem oneLeft (v : Variant) (L R : List Bool) :
    run0 (table v) 7 ⟨4,[true]++H++L,R⟩ = some ⟨4,[true]++L,P++R⟩ := by
  cases v <;> rfl

theorem endTurn (v : Variant) (R : List Bool) :
    run0 (table v) 7 ⟨4,[true],U++R⟩ = some ⟨4,[],P++U++R⟩ := by
  cases v <;> rfl

theorem leftMany (v : Variant) (k : Nat) :
    run0 (table v) (7*k) ⟨4,[true]++rep H k,U⟩ =
      some ⟨4,[true],rep P k++U⟩ := by
  simpa only [List.append_nil,List.nil_append] using
    (sweepL (table v) 4 [true] [] H P 7 (oneLeft v) k [] U)

theorem finish (v : Variant) (k : Nat) :
    run0 (table v) 7 ⟨4,[true],rep P k++U⟩ = some (family (k+1)) := by
  have h := endTurn v (rep J k)
  rw [List.append_assoc P U (rep J k), ← rotP k] at h
  simpa only [family,rep,List.append_assoc] using h

theorem rightRE (n : Nat) :
    run0 (table .re) (6*(n+1)) (family (2*n+2)) =
      some ⟨4,Z++rep K (2*n+1)++[true],U⟩ := by
  have h0 := startRE (rep P (2*n)++U)
  have h1 := sweepR (table .re) 4 Z [] (P++P) (K++K) 6 oneRE n (K++[true]) U
  simp only [List.nil_append,rep_double] at h1
  have hh := join0 h0 h1
  have hc : 6+6*n=6*(n+1) := by omega
  rw [hc] at hh
  have hL : rep K (2*n) ++ (K++[true]) = rep K (2*n+1)++[true] := by
    rw [← List.append_assoc,rep_snoc]; rfl
  simpa only [family,rep,List.append_assoc,hL] using hh

theorem rightRF (k : Nat) :
    run0 (table .rf) (3*(k+1)) (family (k+1)) =
      some ⟨5,Z++rep K k++[true],U⟩ := by
  have h0 := startRF (rep P k++U)
  have h1 := sweepR (table .rf) 5 Z [] P K 3 oneRF k [true] U
  simp only [List.nil_append] at h1
  have hh := join0 h0 h1
  rw [show 3+3*k=3*(k+1) by omega] at hh
  simpa only [family,rep,List.append_assoc] using hh

theorem zeroTurnRE (k : Nat) :
    run0 (table .re) 9 ⟨4,Z++rep K k++[true],U⟩ =
      some ⟨4,[true]++rep H (k+2),U⟩ := by
  have h := turnRE (rep K k++[true])
  have he : K++K++(rep K k++[true]) = [true]++rep H (k+2) := by
    rw [← rotK (k+2)]
    simp only [rep,List.append_assoc]
  simpa only [List.append_assoc,he] using h

theorem zeroTurnRF (k : Nat) :
    run0 (table .rf) 9 ⟨5,Z++rep K k++[true],U⟩ =
      some ⟨4,[true]++rep H (k+2),U⟩ := by
  have h := turnRF (rep K k++[true])
  have he : K++K++(rep K k++[true]) = [true]++rep H (k+2) := by
    rw [← rotK (k+2)]
    simp only [rep,List.append_assoc]
  simpa only [List.append_assoc,he] using h

theorem startLE (R : List Bool) : run0 (table .le) 6 ⟨4,[],P++U++R⟩ =
    some ⟨4,[false,true]++H,[true]++R⟩ := by rfl

theorem oneLER (L R : List Bool) :
    run0 (table .le) 5 ⟨4,[false,true]++L,[true]++J++R⟩ =
      some ⟨4,[false,true]++J++L,[true]++R⟩ := by rfl

theorem turnLE (L : List Bool) :
    run0 (table .le) 8 ⟨4,[false,true]++L,[true]⟩ =
      some ⟨4,[true]++J++L,U⟩ := by rfl

theorem oneLEL (L R : List Bool) :
    run0 (table .le) 5 ⟨4,[true]++J++L,R⟩ =
      some ⟨4,[true]++L,P++R⟩ := by rfl

theorem rightLE (k : Nat) :
    run0 (table .le) (6+5*k) (family (k+1)) =
      some ⟨4,[false,true]++rep J k++H,[true]⟩ := by
  have h0 := startLE (rep J k)
  have h0' : run0 (table .le) 6 (family (k+1)) =
      some ⟨4,[false,true]++H,[true]++rep J k⟩ := by
    unfold family
    rw [rep,List.append_assoc,rotP k]
    simpa only [List.append_assoc] using h0
  have h1 := sweepR (table .le) 4 [false,true] [true] J J 5 oneLER k H []
  simp only [List.append_nil] at h1
  exact join0 h0' h1

theorem growthLE (k : Nat) :
    run0 (table .le) (10*(k+1)+23) (family (k+1)) = some (family (k+3)) := by
  have h0 := rightLE k
  have h1 : run0 (table .le) 8 ⟨4,[false,true]++rep J k++H,[true]⟩ =
      some ⟨4,[true]++rep J (k+1)++H,U⟩ := by
    simpa only [rep,List.append_assoc] using turnLE (rep J k++H)
  have h2 := sweepL (table .le) 4 [true] [] J P 5 oneLEL (k+1) H U
  simp only [List.nil_append] at h2
  have h3 := oneLeft .le [] (rep P (k+1)++U)
  simp only [List.append_nil] at h3
  have h3' : run0 (table .le) 7 ⟨4,[true]++H,rep P (k+1)++U⟩ =
      some ⟨4,[true],rep P (k+2)++U⟩ := by
    simpa only [rep,List.append_assoc] using h3
  have h4 := finish .le (k+2)
  have h := join0 (join0 (join0 (join0 h0 h1) h2) h3') h4
  rwa [show 6+5*k+8+5*(k+1)+7+7=10*(k+1)+23 by omega] at h

theorem growthRE (n : Nat) :
    run0 (table .re) (10*(2*n+2)+23) (family (2*n+2)) = some (family (2*n+4)) := by
  have h0 := rightRE n
  have h1 := zeroTurnRE (2*n+1)
  have h2 := leftMany .re (2*n+3)
  have h3 := finish .re (2*n+3)
  have h := join0 (join0 (join0 h0 h1) h2) h3
  rwa [show 6*(n+1)+9+7*(2*n+3)+7=10*(2*n+2)+23 by omega] at h

theorem growthRF (k : Nat) :
    run0 (table .rf) (10*(k+1)+23) (family (k+1)) = some (family (k+3)) := by
  have h0 := rightRF k
  have h1 := zeroTurnRF k
  have h2 := leftMany .rf (k+2)
  have h3 := finish .rf (k+2)
  have h := join0 (join0 (join0 h0 h1) h2) h3
  rwa [show 3*(k+1)+9+7*(k+2)+7=10*(k+1)+23 by omega] at h

def fam (n : Nat) : Z0 := family (2*n+2)
def cost (n : Nat) : Nat := 20*n+43

theorem growth (v : Variant) (n : Nat) :
    run0 (table v) (cost n) (fam n) = some (fam (n+1)) := by
  cases v with
  | re => simpa only [cost,fam,show 2*(n+1)+2=2*n+4 by omega,show 10*(2*n+2)+23=20*n+43 by omega] using growthRE n
  | rf => simpa only [cost,fam,show 2*(n+1)+2=2*n+4 by omega,show 10*(2*n+1+1)+23=20*n+43 by omega] using growthRF (2*n+1)
  | le => simpa only [cost,fam,show 2*(n+1)+2=2*n+4 by omega,show 10*(2*n+1+1)+23=20*n+43 by omega] using growthLE (2*n+1)

theorem never (v : Variant) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) fam 28 cost (first v) (by intro n; unfold cost; omega) (growth v) m hm

#print axioms first
#print axioms growth
#print axioms never
end BB6.Agent50F344OffpathSweep
