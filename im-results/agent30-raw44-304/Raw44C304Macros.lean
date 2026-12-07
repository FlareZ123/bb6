import SweepPumping
set_option maxHeartbeats 0
namespace BB6.Agent30Raw44C304
open BB6Coverage Agent31Pump

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,true => some (some ⟨true,true,5⟩)
  | 5,false => some (some ⟨false,true,2⟩)
  | 5,true => some (some ⟨true,true,0⟩)
  | _,_ => none

-- L excludes the scanned cell, R includes it.
def view (q : Fin 6) (L R : List Bool) : Z0 :=
  ⟨q,R.headD false :: L,R.tail⟩
def C (L R : List Bool) : Z0 := view 2 L R
def zeros (n : Nat) := rep [false] n
def ones (n : Nat) := rep [true] n

theorem entry : run0 table 2 ⟨0,[],[]⟩ = some (C [true,true] [false]) := rfl

theorem ce (L R : List Bool) :
    run0 table 2 (C L (true::true::R)) =
      some (view 5 (true::false::L) R) := rfl

theorem faPair (L R : List Bool) :
    run0 table 2 (view 5 L (true::true::R)) =
      some (view 5 (true::true::L) R) := rfl

theorem repRotate (P : List Bool) (n : Nat) :
    rep P n ++ P = P ++ rep P n := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    simp only [rep,List.append_assoc]
    rw [ih]

theorem faMany (n : Nat) (L R : List Bool) :
    run0 table (2*n) (view 5 L (rep [true,true] n ++ R)) =
      some (view 5 (rep [true,true] n ++ L) R) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h := join0 (faPair L (rep [true,true] n ++ R)) (ih (true::true::L))
    have rot : rep [true,true] n ++ true::true::L =
        true::true::(rep [true,true] n ++ L) := by
      change rep [true,true] n ++ ([true,true] ++ L) =
        [true,true] ++ (rep [true,true] n ++ L)
      rw [← List.append_assoc,repRotate,List.append_assoc]
    rw [rot,show 2+2*n=2*(n+1) by omega] at h
    change run0 table (2*(n+1)) (view 5 L (true::true::(rep [true,true] n ++ R))) =
      some (view 5 (true::true::(rep [true,true] n ++ L)) R)
    exact h

theorem bScan (n : Nat) (L R : List Bool) :
    run0 table n ⟨1,ones n ++ L,R⟩ =
      some ⟨1,L,zeros n ++ R⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h1 : run0 table 1 ⟨1,ones (n+1) ++ L,R⟩ =
        some ⟨1,ones n ++ L,false::R⟩ := rfl
    have h := join0 h1 (ih (false::R))
    have rot : zeros n ++ false::R = zeros (n+1) ++ R := by
      change rep [false] n ++ ([false] ++ R) = ([false] ++ rep [false] n) ++ R
      rw [← List.append_assoc,repRotate]
    rw [rot,show 1+n=n+1 by omega] at h
    exact h

theorem dScan (n : Nat) (L R : List Bool) :
    run0 table n ⟨3,zeros n ++ L,R⟩ =
      some ⟨3,L,ones n ++ R⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h1 : run0 table 1 ⟨3,zeros (n+1) ++ L,R⟩ =
        some ⟨3,zeros n ++ L,true::R⟩ := rfl
    have h := join0 h1 (ih (true::R))
    have rot : ones n ++ true::R = ones (n+1) ++ R := by
      change rep [true] n ++ ([true] ++ R) = ([true] ++ rep [true] n) ++ R
      rw [← List.append_assoc,repRotate]
    rw [rot,show 1+n=n+1 by omega] at h
    exact h

theorem pairOnes (n : Nat) : rep [true,true] n = ones (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+2 by omega]
    simp only [rep,ones] at *
    rw [ih]
    rfl

theorem oneZero (L R : List Bool) :
    run0 table 3 (C L (false::true::R)) =
      some (C (true::L) (true::R)) := rfl

theorem evenRun (n : Nat) (L R : List Bool) :
    run0 table (2*n+3) (C L (true::true::(rep [true,true] n ++ false::R))) =
      some (C (false::(rep [true,true] n ++ true::false::L)) R) := by
  have h1 := ce L (rep [true,true] n ++ false::R)
  have h2 := faMany n (true::false::L) (false::R)
  have h3 : run0 table 1 (view 5 (rep [true,true] n ++ true::false::L) (false::R)) =
      some (C (false::(rep [true,true] n ++ true::false::L)) R) := rfl
  rw [show 2*n+3=2+2*n+1 by omega]
  exact join0 (join0 h1 h2) h3

theorem oddZero (n : Nat) (L R : List Bool) :
    run0 table (2*n+5) (C L (true::true::(rep [true,true] n ++ true::false::false::R))) =
      some (C (true::true::true::(rep [true,true] n ++ true::false::L)) R) := by
  have h1 := ce L (rep [true,true] n ++ true::false::false::R)
  have h2 := faMany n (true::false::L) (true::false::false::R)
  have h3 : run0 table 3 (view 5 (rep [true,true] n ++ true::false::L) (true::false::false::R)) =
      some (C (true::true::true::(rep [true,true] n ++ true::false::L)) R) := rfl
  rw [show 2*n+5=2+2*n+3 by omega]
  exact join0 (join0 h1 h2) h3

theorem oddOne (n : Nat) (L R : List Bool) :
    run0 table (4*n+9) (C L (true::true::(rep [true,true] n ++ true::false::true::R))) =
      some (C (true::L) (zeros (2*n+4) ++ R)) := by
  have h1 := ce L (rep [true,true] n ++ true::false::true::R)
  have h2 := faMany n (true::false::L) (true::false::true::R)
  have h3 : run0 table 2 (view 5 (rep [true,true] n ++ true::false::L) (true::false::true::R)) =
      some ⟨1,true::true::true::(rep [true,true] n ++ true::false::L),R⟩ := rfl
  have h4 : true::true::true::(rep [true,true] n ++ true::false::L) =
      ones (2*n+4) ++ false::L := by
    rw [pairOnes]
    have t : ones (2*n) ++ true::false::L =
        true::(ones (2*n) ++ false::L) := by
      change rep [true] (2*n) ++ ([true] ++ false::L) =
        [true] ++ (rep [true] (2*n) ++ false::L)
      rw [← List.append_assoc,repRotate,List.append_assoc]
    rw [t]
    rfl
  rw [h4] at h3
  have h5 := bScan (2*n+4) (false::L) R
  have h6 : run0 table 1 ⟨1,false::L,zeros (2*n+4) ++ R⟩ =
      some (C (true::L) (zeros (2*n+4) ++ R)) := rfl
  rw [show 4*n+9=2+2*n+2+(2*n+4)+1 by omega]
  exact join0 (join0 (join0 (join0 h1 h2) h3) h5) h6

theorem doubleZero (k m : Nat) (L R : List Bool) :
    run0 table (k+m+5) (C (zeros k ++ ones (m+1) ++ false::L) (false::false::R)) =
      some (C (true::L) (zeros m ++ true::(ones k ++ true::true::R))) := by
  have h1 : run0 table 3 (C (zeros k ++ ones (m+1) ++ false::L) (false::false::R)) =
      some ⟨3,zeros k ++ ones (m+1) ++ false::L,true::true::R⟩ := rfl
  have h2 := dScan k (ones (m+1) ++ false::L) (true::true::R)
  have h1' : run0 table 3 (C (zeros k ++ ones (m+1) ++ false::L) (false::false::R)) =
      some ⟨3,zeros k ++ (ones (m+1) ++ false::L),true::true::R⟩ := by
    simpa only [List.append_assoc] using h1
  have h3 : run0 table 1 ⟨3,ones (m+1) ++ false::L,ones k ++ true::true::R⟩ =
      some ⟨1,ones m ++ false::L,true::(ones k ++ true::true::R)⟩ := rfl
  have h4 := bScan m (false::L) (true::(ones k ++ true::true::R))
  have h5 : run0 table 1 ⟨1,false::L,zeros m ++ true::(ones k ++ true::true::R)⟩ =
      some (C (true::L) (zeros m ++ true::(ones k ++ true::true::R))) := rfl
  rw [show k+m+5=3+k+1+m+1 by omega]
  exact join0 (join0 (join0 (join0 h1' h2) h3) h4) h5

theorem singleton (L R : List Bool) :
    run0 table 2 (C L (true::false::R)) = none := rfl

#print axioms entry
#print axioms oneZero
#print axioms evenRun
#print axioms oddZero
#print axioms oddOne
#print axioms doubleZero
#print axioms singleton
end BB6.Agent30Raw44C304
