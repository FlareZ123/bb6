import SweepPumping
import Lean.Elab.Tactic.Omega

namespace BB6.Agent36Raw41Child033PhasePair
open BB6Coverage BB6Coverage.Agent31Pump
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- false is leaf54 (F1=0LE); true is leaf56 (F1=1LE). -/
def table (b : Bool) : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,true,0⟩)
  | 4,false => some (some ⟨true,false,5⟩)
  | 4,true => some (some ⟨false,true,0⟩)
  | 5,false => some (some ⟨true,false,0⟩)
  | 5,true => some (some ⟨b,false,4⟩)
  | _,_ => none

def P : List Bool := [true,true,false]
def Q : List Bool := [false,false,true]
def S0 : List Bool := [true,false,true,true]
def S1 : List Bool := [true,true,true,true]
def S2 : List Bool := [true]
def S3 : List Bool := [true,true]
def S4 : List Bool := [true,true,true,true,false,true,true]
def A (l r : List Bool) : Z0 := ⟨0,l,r⟩
def F (k : Nat) (s : List Bool) : Z0 := A [] (rep P k ++ s)

theorem rightOne (b : Bool) (L R : List Bool) :
    run0 (table b) 3 (A (false::L) (P++R)) = some (A (false::(Q++L)) R) := by rfl

theorem rightFirst (b : Bool) (R : List Bool) :
    run0 (table b) 3 (A [] (P++R)) = some (A (false::Q) R) := by rfl

theorem rightSweep (b : Bool) (k : Nat) (hk : 0<k) (R : List Bool) :
    run0 (table b) (3*k) (F k R) = some (A (false::rep Q k) R) := by
  cases k with
  | zero => omega
  | succ n =>
    have h1 := rightFirst b (rep P n++R)
    have h2 := sweepR (table b) 0 [false] [] P Q 3 (rightOne b) n Q R
    have h := join0 h1 h2
    rw [show 3*(n+1)=3+3*n by omega]
    simpa only [F,A,rep,List.append_nil,List.nil_append,List.append_assoc,List.cons_append,rep_snoc Q n] using h

theorem leftOne (b : Bool) (L R : List Bool) :
    run0 (table b) 3 (A (true::(Q++L)) R) = some (A (true::L) (P++R)) := by rfl

theorem leftLast (b : Bool) (R : List Bool) :
    run0 (table b) 3 (A [true] R) = some (A [] (P++R)) := by rfl

theorem leftSweep (b : Bool) (k : Nat) (R : List Bool) :
    run0 (table b) (3*k+3) (A (true::rep Q k) R) = some (F (k+1) R) := by
  have h1 := sweepL (table b) 0 [true] [] Q P 3 (leftOne b) k [] R
  have h := join0 (by simpa only [A,List.append_nil,List.nil_append,List.cons_append] using h1) (leftLast b (rep P k++R))
  simpa only [A,F,rep,List.append_assoc,List.cons_append] using h

-- Each boundary calculation is valid for every untouched left tail.
theorem turn0 (b : Bool) (L : List Bool) :
    run0 (table b) 4 (A (false::L) S0) = some (A (true::L) S1) := by cases b <;> rfl

theorem turn1 (b : Bool) (L : List Bool) :
    run0 (table b) 3 (A (false::L) S1) = some (A (true::(Q++L)) S2) := by rfl

theorem turn2 (b : Bool) (L : List Bool) :
    run0 (table b) 4 (A (false::L) S2) = some (A (true::L) S3) := by cases b <;> rfl

theorem turn3a (L : List Bool) :
    run0 (table false) 20 (A (false::L) S3) = some (A (true::L) (P++S0)) := by rfl

theorem turn3b (L : List Bool) :
    run0 (table true) 20 (A (false::L) S3) = some (A (true::L) S4) := by rfl

theorem turn4 (L : List Bool) :
    run0 (table true) 3 (A (false::L) S4) = some (A (true::(Q++L)) S0) := by rfl

theorem phase (b : Bool) (k j t : Nat) (hk : 0<k) (s s' : List Bool)
    (turn : run0 (table b) t (A (false::rep Q k) s) = some (A (true::rep Q j) s')) :
    run0 (table b) (3*k+t+(3*j+3)) (F k s) = some (F (j+1) s') :=
  join0 (join0 (rightSweep b k hk s) turn) (leftSweep b j s')

theorem pass0 (b : Bool) (k : Nat) (hk : 0<k) :
    run0 (table b) (6*k+7) (F k S0) = some (F (k+1) S1) := by
  have h := phase b k k 4 hk S0 S1 (turn0 b (rep Q k))
  simpa only [show 3*k+4+(3*k+3)=6*k+7 by omega] using h

theorem pass1 (b : Bool) (k : Nat) (hk : 0<k) :
    run0 (table b) (6*k+9) (F k S1) = some (F (k+2) S2) := by
  have h := phase b k (k+1) 3 hk S1 S2 (turn1 b (rep Q k))
  simpa only [show 3*k+3+(3*(k+1)+3)=6*k+9 by omega] using h

theorem pass2 (b : Bool) (k : Nat) (hk : 0<k) :
    run0 (table b) (6*k+7) (F k S2) = some (F (k+1) S3) := by
  have h := phase b k k 4 hk S2 S3 (turn2 b (rep Q k))
  simpa only [show 3*k+4+(3*k+3)=6*k+7 by omega] using h

theorem F_extend (k : Nat) (s : List Bool) : F k (P++s) = F (k+1) s := by
  simp only [F,rep,List.append_assoc,← List.append_assoc (rep P k) P s,rep_snoc]

theorem pass3a (k : Nat) (hk : 0<k) :
    run0 (table false) (6*k+23) (F k S3) = some (F (k+2) S0) := by
  have h := phase false k k 20 hk S3 (P++S0) (turn3a (rep Q k))
  simpa only [show 3*k+20+(3*k+3)=6*k+23 by omega,F_extend] using h

theorem pass3b (k : Nat) (hk : 0<k) :
    run0 (table true) (6*k+23) (F k S3) = some (F (k+1) S4) := by
  have h := phase true k k 20 hk S3 S4 (turn3b (rep Q k))
  simpa only [show 3*k+20+(3*k+3)=6*k+23 by omega] using h

theorem pass4 (k : Nat) (hk : 0<k) :
    run0 (table true) (6*k+9) (F k S4) = some (F (k+2) S0) := by
  have h := phase true k (k+1) 3 hk S4 S0 (turn4 (rep Q k))
  simpa only [show 3*k+3+(3*(k+1)+3)=6*k+9 by omega] using h

theorem firstThree (b : Bool) (k : Nat) (hk : 0<k) :
    run0 (table b) (18*k+47) (F k S0) = some (F (k+4) S3) := by
  have h0 := pass0 b k hk
  have h1 := pass1 b (k+1) (by omega)
  have h2 := pass2 b (k+3) (by omega)
  have h := join0 (join0 h0 h1) h2
  simpa only [show 6*k+7+(6*(k+1)+9)+(6*(k+3)+7)=18*k+47 by omega,
    show k+1+2=k+3 by omega,show k+3+1=k+4 by omega] using h

theorem cycle54 (k : Nat) (hk : 0<k) :
    run0 (table false) (24*k+94) (F k S0) = some (F (k+6) S0) := by
  have h := join0 (firstThree false k hk) (pass3a (k+4) (by omega))
  simpa only [show 18*k+47+(6*(k+4)+23)=24*k+94 by omega,show k+4+2=k+6 by omega] using h

theorem cycle56 (k : Nat) (hk : 0<k) :
    run0 (table true) (30*k+133) (F k S0) = some (F (k+7) S0) := by
  have h := join0 (join0 (firstThree true k hk) (pass3b (k+4) (by omega))) (pass4 (k+5) (by omega))
  simpa only [show 18*k+47+(6*(k+4)+23)+(6*(k+5)+9)=30*k+133 by omega,
    show k+4+1=k+5 by omega,show k+5+2=k+7 by omega] using h

def family54 (n : Nat) : Z0 := F (6*n+1) S0
def family56 (n : Nat) : Z0 := F (7*n+2) S0

theorem growth54 (n : Nat) : run0 (table false) (144*n+118) (family54 n) = some (family54 (n+1)) := by
  have h := cycle54 (6*n+1) (by omega)
  simpa only [family54,show 24*(6*n+1)+94=144*n+118 by omega,show 6*n+1+6=6*(n+1)+1 by omega] using h

theorem growth56 (n : Nat) : run0 (table true) (210*n+193) (family56 n) = some (family56 (n+1)) := by
  have h := cycle56 (7*n+2) (by omega)
  simpa only [family56,show 30*(7*n+2)+133=210*n+193 by omega,show 7*n+2+7=7*(n+1)+2 by omega] using h

theorem never54 (m : Machine) (hm : compatible (table false) m) : NeverHalts m := by
  apply never_of_growth (table false) family54 17 (fun n => 144*n+118) _ _ growth54 m hm
  · rfl
  · intro n; omega

theorem never56 (m : Machine) (hm : compatible (table true) m) : NeverHalts m := by
  apply never_of_growth (table true) family56 26 (fun n => 210*n+193) _ _ growth56 m hm
  · rfl
  · intro n; omega

#print axioms growth54
#print axioms growth56
#print axioms never54
#print axioms never56
end BB6.Agent36Raw41Child033PhasePair
