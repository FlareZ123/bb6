import SweepPumping
import CanonicalPartial

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent4Raw56.LE0LAMacro
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open BB6Coverage.Agent10ZipAudit BB6.Agent13BlankDelay BB6.Agent50TNFPilot
open BB6.Agent31ThreeHole BB6.Agent10ZipAudit

inductive Variant where
  | ld | le | lf | rc | re | oneRC
  deriving DecidableEq, Repr

def table (v : Variant) : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,3⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,5⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨false,false,0⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,false => some (some (match v with
      | .ld => ⟨false,false,3⟩
      | .le => ⟨false,false,4⟩
      | .lf => ⟨false,false,5⟩
      | .rc => ⟨false,true,2⟩
      | .re => ⟨false,true,4⟩
      | .oneRC => ⟨true,true,2⟩))
  | 5,true => some (some ⟨false,true,0⟩)
  | _,_ => none

abbrev T := rep [true]
abbrev P : List Bool := [false,true,true]
abbrev Q : List Bool := [false,false,false,true,true]
abbrev E (L R : List Bool) : Z0 := ⟨4,L,R⟩

theorem rep_add (w : List Bool) (a b : Nat) : rep w (a+b) = rep w a ++ rep w b := by
  induction a with
  | zero => simp [rep]
  | succ a ih => rw [show a+1+b=a+b+1 by omega]; simp only [rep,ih,List.append_assoc]

theorem Tadd (a b : Nat) : T (a+b) = T a ++ T b := rep_add [true] a b

theorem triples (w : List Bool) (n : Nat) : rep (w++w++w) n = rep w (3*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (w++w++w) ++ rep (w++w++w) n = rep w (3*(n+1))
    rw [ih, show 3*(n+1)=3+3*n by omega, rep_add]
    simp only [rep,List.append_nil,List.append_assoc]

theorem popOne (v : Variant) (L R : List Bool) :
    run0 (table v) 5 (E (P++L) R) = some (E L (T 3++R)) := by cases v <;> rfl

theorem popMany (v : Variant) (n : Nat) (L R : List Bool) :
    run0 (table v) (5*n) (E (rep P n++L) R) = some (E L (T (3*n)++R)) := by
  have h := sweepL (table v) 4 [] [] P [true,true,true] 5 (popOne v) n L R
  have hh : rep [true,true,true] n = T (3*n) := triples [true] n
  rw [hh] at h
  simpa only [List.nil_append,List.append_assoc] using h

theorem scanOne (v : Variant) (L R : List Bool) :
    run0 (table v) 7 (E (Q++L) (T 4++R)) = some (E (Q++P++L) (true::R)) := by cases v <;> rfl

theorem scanFirst (v : Variant) (R : List Bool) :
    run0 (table v) 7 (E [] (T 4++R)) = some (E Q (true::R)) := by cases v <;> rfl

theorem scanMany (v : Variant) (n : Nat) (L R : List Bool) :
    run0 (table v) (7*n) (E (Q++L) (T (3*n+1)++R)) = some (E (Q++rep P n++L) (true::R)) := by
  have h := sweepR (table v) 4 Q [true] [true,true,true] P 7 (scanOne v) n L R
  have hh : rep [true,true,true] n = T (3*n) := triples [true] n
  rw [hh] at h
  rw [show 3*n+1=1+3*n by omega,Tadd]
  simpa only [rep,List.nil_append,List.cons_append,List.append_assoc] using h

theorem scanFromBlank (v : Variant) (n : Nat) (R : List Bool) :
    run0 (table v) (7*(n+1)) (E [] (T (3*(n+1)+1)++R)) =
    some (E (Q++rep P n) (true::R)) := by
  have h1 := scanFirst v (T (3*n)++R)
  have h2 := scanMany v n [] R
  rw [show 3*n+1=1+3*n by omega,Tadd] at h2
  have h := join0 h1 (by simpa only [rep,List.nil_append,List.cons_append,List.append_assoc,List.append_nil] using h2)
  rw [show 3*(n+1)+1=4+3*n by omega,Tadd]
  rw [show 7*(n+1)=7+7*n by omega]
  simpa only [List.append_assoc,Q,List.cons_append,List.nil_append] using h

theorem turnQ (v : Variant) (L R : List Bool) :
    run0 (table v) 12 (E (Q++L) (T 3++false::R)) = some (E (P++L) (false::(T 5++R))) := by cases v <;> rfl

theorem turnBlank (v : Variant) (R : List Bool) :
    run0 (table v) 12 (E [] (T 3++false::R)) = some (E [] (false::(T 5++R))) := by cases v <;> rfl

theorem turnQEnd (v : Variant) (L : List Bool) :
    run0 (table v) 12 (E (Q++L) (T 3)) = some (E (P++L) (false::T 5)) := by cases v <;> rfl

theorem turnBlankEnd (v : Variant) :
    run0 (table v) 12 (E [] (T 3)) = some (E [] (false::T 5)) := by cases v <;> rfl

theorem transferOne (v : Variant) (n : Nat) (R : List Bool) :
    run0 (table v) (12*(n+1)) (E [] (T (3*(n+1))++false::R)) =
    some (E [] (T (3*n)++false::(T 5++R))) := by
  cases n with
  | zero => exact turnBlank v R
  | succ n =>
    have h1 := scanFromBlank v n (T 2++false::R)
    have h2 := turnQ v (rep P n) R
    have h3 := popMany v (n+1) [] (false::(T 5++R))
    have h1' : run0 (table v) (7*(n+1)) (E [] (T (3*(n+1+1))++false::R)) =
        some (E (Q++rep P n) (T 3++false::R)) := by
      rw [show 3*(n+1+1)=3*(n+1)+1+2 by omega,Tadd]
      simpa only [rep,List.nil_append,List.cons_append,List.append_assoc] using h1
    have h := join0 (join0 h1' h2) (by simpa only [rep,List.append_nil] using h3)
    rw [show 12*(n+1+1)=7*(n+1)+12+5*(n+1) by omega]
    exact h

theorem transferOneEnd (v : Variant) (n : Nat) :
    run0 (table v) (12*(n+1)) (E [] (T (3*(n+1)))) =
    some (E [] (T (3*n)++false::T 5)) := by
  cases n with
  | zero => exact turnBlankEnd v
  | succ n =>
    have h1 := scanFromBlank v n (T 2)
    have h2 := turnQEnd v (rep P n)
    have h3 := popMany v (n+1) [] (false::T 5)
    have h1' : run0 (table v) (7*(n+1)) (E [] (T (3*(n+1+1)))) =
        some (E (Q++rep P n) (T 3)) := by
      rw [show 3*(n+1+1)=3*(n+1)+1+2 by omega,Tadd]
      simpa only [rep,List.nil_append,List.cons_append,List.append_assoc] using h1
    have h := join0 (join0 h1' h2) (by simpa only [rep,List.append_nil] using h3)
    rw [show 12*(n+1+1)=7*(n+1)+12+5*(n+1) by omega]
    exact h

def transferCost (n : Nat) : Nat := 6*n*(n+1)

theorem transferCost_succ (n : Nat) : transferCost (n+1) = 12*(n+1)+transferCost n := by
  unfold transferCost
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one]
  omega

/-- Triangular-cost exact transfer of all complete triples across one zero. -/
theorem transfer (v : Variant) (n : Nat) (R : List Bool) :
    run0 (table v) (transferCost n) (E [] (T (3*n)++false::R)) =
    some (E [] (false::(T (5*n)++R))) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h := join0 (transferOne v n R) (ih (T 5++R))
    rw [transferCost_succ,show 5*(n+1)=5*n+5 by omega,Tadd]
    simpa only [List.append_assoc] using h

theorem transferEnd (v : Variant) (n : Nat) :
    run0 (table v) (transferCost (n+1)) (E [] (T (3*(n+1)))) =
    some (E [] (false::T (5*(n+1)))) := by
  have h := join0 (transferOneEnd v n) (transfer v n (T 5))
  rw [transferCost_succ,show 5*(n+1)=5*n+5 by omega,Tadd]
  exact h

#print axioms transfer
#print axioms transferEnd
end BB6.Agent4Raw56.LE0LAMacro
