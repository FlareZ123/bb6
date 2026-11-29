import SweepPumping
import Lean.Elab.Tactic.Omega

namespace BB6.Agent36Raw41Child033Counter5
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,true,0⟩)
  | 4,false => some (some ⟨true,false,5⟩)
  | 4,true => some (some ⟨false,true,0⟩)
  | 5,false => some (some ⟨false,false,1⟩)
  | 5,true => some (some ⟨false,true,0⟩)
  | _,_ => none

def P : List Bool := [false,true,false,false]
def Q : List Bool := [true,true,false,true]
def W : List Bool := [true,false,false,true]
def R (n : Nat) : List Bool := rep P n ++ [false,false]
def B (l r : List Bool) : Z0 := ⟨1,l,r⟩

theorem sweepOne (L T : List Bool) :
    run0 table 4 (B (false::L) (P++T)) = some (B (false::(Q++L)) T) := by rfl

theorem sweep (n : Nat) (L : List Bool) :
    run0 table (4*n) (B (false::L) (R n)) = some (B (false::(rep Q n++L)) [false,false]) := by
  simpa [B,R] using sweepR table 1 [false] [] P Q 4 (fun L T => sweepOne L T) n L [false,false]

theorem rewriteOne (L T : List Bool) :
    run0 table 4 (B (true::(Q++L)) T) = some (B (false::(W++L)) T) := by rfl

theorem turn (L : List Bool) :
    run0 table 18 (B (false::(Q++L)) [false,false]) = some (B (true::L) (R 1)) := by rfl

theorem carry (L T : List Bool) :
    run0 table 4 (B (true::(W++L)) T) = some (B (true::L) (P++T)) := by rfl

def c : Nat → Nat
  | 0 => 30
  | n+1 => 2*c n+4

def foldCost (j : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => c j + foldCost (j+1) n

theorem fold_snoc (j n : Nat) : foldCost j (n+1) = foldCost j n + c (j+n) := by
  induction n generalizing j with
  | zero => simp [foldCost]
  | succ n ih =>
    change c j + foldCost (j+1) (n+1) = (c j + foldCost (j+1) n) + c (j+(n+1))
    rw [ih (j+1),show j+1+n=j+(n+1) by omega]
    omega

theorem c_eq (n : Nat) : c n = 4*(n+1)+26+foldCost 0 n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [c,fold_snoc]; simp only [Nat.zero_add]; omega

theorem clearMany (bound : Nat)
    (H : ∀ j, j < bound → ∀ L : List Bool,
      run0 table (c j) (B (true::(Q++L)) (R (j+1))) = some (B (true::L) (R (j+2))))
    (n j : Nat) (h : j+n ≤ bound) (L : List Bool) :
    run0 table (foldCost j n) (B (true::(rep Q n++L)) (R (j+1))) =
      some (B (true::L) (R (j+n+1))) := by
  induction n generalizing j with
  | zero => simp [foldCost,rep,run0]
  | succ n ih =>
    have h1 := H j (by omega) (rep Q n++L)
    have h2 := ih (j+1) (by omega)
    have hh := join0 h1 h2
    simpa only [foldCost,rep,List.append_assoc,show j+1+1=j+2 by omega,
      show j+1+n+1=j+(n+1)+1 by omega] using hh

theorem clear (n : Nat) (L : List Bool) :
    run0 table (c n) (B (true::(Q++L)) (R (n+1))) =
      some (B (true::L) (R (n+2))) := by
  induction n using Nat.strongRecOn generalizing L with
  | ind n ih =>
    have h1 := rewriteOne L (R (n+1))
    have h2 := sweep (n+1) (W++L)
    have h3 := turn (rep Q n++W++L)
    have h23 : run0 table (4*(n+1)+18) (B (false::(W++L)) (R (n+1))) =
        some (B (true::(rep Q n++W++L)) (R 1)) := by
      have h3' : run0 table 18 (B (false::(rep Q (n+1)++(W++L))) [false,false]) =
          some (B (true::(rep Q n++W++L)) (R 1)) := by
        simpa only [rep,List.append_assoc] using h3
      exact join0 h2 h3'
    have h4 := clearMany n ih n 0 (by omega) (W++L)
    have h5 := carry L (R (n+1))
    have h5' : run0 table 4 (B (true::(W++L)) (R (n+1))) =
        some (B (true::L) (R (n+2))) := by
      simpa only [R,rep,List.append_assoc] using h5
    have h4' : run0 table (foldCost 0 n) (B (true::(rep Q n++W++L)) (R 1)) =
        some (B (true::(W++L)) (R (n+1))) := by
      simpa only [Nat.zero_add,List.append_assoc] using h4
    have hh := join0 (join0 (join0 h1 h23) h4') h5'
    have hc : c n = 4+(4*(n+1)+18)+foldCost 0 n+4 := by rw [c_eq]; omega
    simpa only [hc] using hh

theorem sweepEmptyOne (T : List Bool) :
    run0 table 4 (B [] (P++T)) = some (B (false::Q) T) := by rfl

theorem sweepEmpty (n : Nat) :
    run0 table (4*(n+1)) (B [] (R (n+1))) = some (B (false::rep Q (n+1)) [false,false]) := by
  have h1 := sweepEmptyOne (R n)
  have h2 := sweep n Q
  have h := join0 h1 h2
  rw [show 4*(n+1)=4+4*n by omega]
  simpa only [R,rep,List.append_assoc,rep_snoc] using h

theorem reset (T : List Bool) : run0 table 2 (B [true] T) = some (B [false,true] T) := by rfl

theorem exit (T : List Bool) : run0 table 4 (B [true,true] T) = some (B [] (P++T)) := by rfl

def family (n : Nat) : Z0 := B [] (R (n+2))
def cost (n : Nat) : Nat := 8*(n+2)+42+2*foldCost 0 (n+1)

theorem returnGrowth (n : Nat) : run0 table (cost n) (family n) = some (family (n+1)) := by
  have h1 := sweepEmpty (n+1)
  have h2 := turn (rep Q (n+1))
  have h12 : run0 table (4*(n+2)+18) (family n) =
      some (B (true::rep Q (n+1)) (R 1)) := by
    unfold family
    have h2' : run0 table 18 (B (false::rep Q (n+2)) [false,false]) =
        some (B (true::rep Q (n+1)) (R 1)) := by
      simpa only [rep] using h2
    exact join0 h1 h2'
  have h3 := clearMany (n+1) (fun j _ => clear j) (n+1) 0 (by omega) []
  have h3' : run0 table (foldCost 0 (n+1)) (B (true::rep Q (n+1)) (R 1)) =
      some (B [true] (R (n+2))) := by simpa only [List.append_nil,Nat.zero_add] using h3
  have h4 := reset (R (n+2))
  have h5 := sweep (n+2) [true]
  have h6 := turn (rep Q (n+1)++[true])
  have h56 : run0 table (4*(n+2)+18) (B [false,true] (R (n+2))) =
      some (B (true::(rep Q (n+1)++[true])) (R 1)) := by
    have h6' : run0 table 18 (B (false::(rep Q (n+2)++[true])) [false,false]) =
        some (B (true::(rep Q (n+1)++[true])) (R 1)) := by
      simpa only [rep,List.append_assoc] using h6
    exact join0 h5 h6'
  have h7 := clearMany (n+1) (fun j _ => clear j) (n+1) 0 (by omega) [true]
  have h7' : run0 table (foldCost 0 (n+1)) (B (true::(rep Q (n+1)++[true])) (R 1)) =
      some (B [true,true] (R (n+2))) := by simpa only [Nat.zero_add] using h7
  have h8 := exit (R (n+2))
  have h8' : run0 table 4 (B [true,true] (R (n+2))) = some (family (n+1)) := by
    simpa only [family,R,rep,List.append_assoc,show n+1+2=n+2+1 by omega] using h8
  have hh := join0 (join0 (join0 (join0 (join0 h12 h3') h4) h56) h7') h8'
  have hc : cost n = 4*(n+2)+18+foldCost 0 (n+1)+2+(4*(n+2)+18)+foldCost 0 (n+1)+4 := by unfold cost; omega
  simpa only [hc] using hh

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  apply never_of_growth table family 66 cost _ _ returnGrowth m hm
  · decide +kernel
  · intro n; unfold cost; omega

#print axioms clear
#print axioms returnGrowth
#print axioms never
end BB6.Agent36Raw41Child033Counter5
