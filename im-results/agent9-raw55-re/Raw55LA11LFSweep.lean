import SweepPumping

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent9Raw55LA11LF
open BB6Coverage BB6Coverage.Agent31Pump

/-- The exact Raw55 E1=1LA, B1=1LF leaf 11. F0 is the sole unknown slot. -/
def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,2⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨false,false,1⟩)
  | 4,true => some (some ⟨true,false,0⟩)
  | 5,true => some (some ⟨false,false,0⟩)
  | _,_ => none

def bits (b : Bool) : Nat → List Bool
  | 0 => []
  | n+1 => b :: bits b n

abbrev ones := bits true
abbrev zeros := bits false

theorem bits_add (b : Bool) (a c : Nat) :
    bits b (a+c) = bits b a ++ bits b c := by
  induction a with
  | zero => simp [bits]
  | succ a ih =>
    rw [Nat.succ_add]
    simp [bits,ih]

/-- The public zipper stores the scanned symbol at the head of l. -/
def atR (q : Fin 6) (L R : List Bool) : Z0 :=
  ⟨q,R.headD false::L,R.tail⟩

theorem cscan (n : Nat) (L R : List Bool) :
    run0 table n (atR 2 L (ones n ++ R)) =
      some (atR 2 (zeros n ++ L) R) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    change run0 table n (atR 2 (false::L) (ones n ++ R)) =
      some (atR 2 (zeros (n+1) ++ L) R)
    have h := ih (false::L)
    have he : zeros (n+1) ++ L = zeros n ++ false::L := by
      change bits false (n+1) ++ L = bits false n ++ false::L
      rw [bits_add false n 1]
      simp [bits,List.append_assoc]
    simpa only [he] using h

theorem dback (n : Nat) (L R : List Bool) :
    run0 table n ⟨3,zeros n ++ L,R⟩ =
      some ⟨3,L,ones n ++ R⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    change run0 table n ⟨3,zeros n ++ L,true::R⟩ =
      some ⟨3,L,ones (n+1) ++ R⟩
    have h := ih (true::R)
    have he : ones (n+1) ++ R = ones n ++ true::R := by
      change bits true (n+1) ++ R = bits true n ++ true::R
      rw [bits_add true n 1]
      simp [bits,List.append_assoc]
    simpa only [he] using h

/-- Unbounded C1 scan and D0 return at the right blank boundary. -/
theorem endSweep (n : Nat) (L : List Bool) :
    run0 table (2*n+7) ⟨0,false::L,false::ones n⟩ =
      some ⟨0,false::true::L,ones (n+2)⟩ := by
  have h0 : run0 table 2 ⟨0,false::L,false::ones n⟩ =
      some (atR 2 (true::true::L) (ones n)) := by rfl
  have h1 : run0 table n (atR 2 (true::true::L) (ones n)) =
      some (atR 2 (zeros n ++ true::true::L) []) := by
    simpa only [List.append_nil] using cscan n (true::true::L) []
  have h2 : run0 table 1 (atR 2 (zeros n ++ true::true::L) []) =
      some ⟨3,zeros (n+2) ++ true::true::L,[]⟩ := by rfl
  have h3 : run0 table (n+2) ⟨3,zeros (n+2) ++ true::true::L,[]⟩ =
      some ⟨3,true::true::L,ones (n+2)⟩ := by
    simpa only [List.append_nil] using dback (n+2) (true::true::L) []
  have h4 : run0 table 2 ⟨3,true::true::L,ones (n+2)⟩ =
      some ⟨0,false::true::L,ones (n+2)⟩ := by rfl
  rw [show 2*n+7 = ((2+n)+1)+(n+2)+2 by omega]
  exact join0 (join0 (join0 (join0 h0 h1) h2) h3) h4

def block := [false,false,true,true]
def blocks (n : Nat) := rep block n
def pWord : List Bool := [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false]
def qWord : List Bool := [false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false]
def sectionP (n k : Nat) : Z0 :=
  ⟨0,[false] ++ pWord ++ blocks (n+1),ones (k+30)⟩
def sectionQ (n k : Nat) : Z0 :=
  ⟨0,[false] ++ qWord ++ blocks (n+1),ones (k+30)⟩

def tailP (k : Nat) : List Bool := [true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,false] ++ ones (k+35)

/-- The fixed prefix is checked for an arbitrary untouched left tail X and
    arbitrary right-run parameter k. Four long sweeps use endSweep. -/
theorem prepP_run (X : List Bool) (k : Nat) :
    run0 table (8*(k+30)+321) ⟨0,[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true] ++ X,ones (k+30)⟩ =
      some ⟨0,[false,true,false,true,true] ++ X,true::tailP k⟩ := by
  have h0 : run0 table (3) ⟨0,[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true] ++ X,ones (k+30)⟩ =
      some ⟨0,[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true] ++ X,[false] ++ ones (k+30)⟩ := by
    rfl
  have h1 : run0 table (2*(k+30)+7) ⟨0,[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true] ++ X,[false] ++ ones (k+30)⟩ =
      some ⟨0,[false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true] ++ X,ones (k+32)⟩ := by
    exact endSweep (k+30) ([false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true] ++ X)
  have h2 : run0 table (24) ⟨0,[false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true] ++ X,ones (k+32)⟩ =
      some ⟨0,[false,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true] ++ X,[false] ++ ones (k+31)⟩ := by
    rfl
  have h3 : run0 table (2*(k+31)+7) ⟨0,[false,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true] ++ X,[false] ++ ones (k+31)⟩ =
      some ⟨0,[false,true,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true] ++ X,ones (k+33)⟩ := by
    exact endSweep (k+31) ([false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true] ++ X)
  have h4 : run0 table (64) ⟨0,[false,true,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true] ++ X,ones (k+33)⟩ =
      some ⟨0,[false,false,false,false,false,true,true,false,false,true,true,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true] ++ X,[false] ++ ones (k+32)⟩ := by
    rfl
  have h5 : run0 table (2*(k+32)+7) ⟨0,[false,false,false,false,false,true,true,false,false,true,true,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true] ++ X,[false] ++ ones (k+32)⟩ =
      some ⟨0,[false,true,false,false,false,false,true,true,false,false,true,true,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true] ++ X,ones (k+34)⟩ := by
    exact endSweep (k+32) ([false,false,false,false,true,true,false,false,true,true,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true] ++ X)
  have h6 : run0 table (24) ⟨0,[false,true,false,false,false,false,true,true,false,false,true,true,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true] ++ X,ones (k+34)⟩ =
      some ⟨0,[false,false,false,true,true,false,true,true,false,false,true,true,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true] ++ X,[false] ++ ones (k+33)⟩ := by
    rfl
  have h7 : run0 table (2*(k+33)+7) ⟨0,[false,false,false,true,true,false,true,true,false,false,true,true,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true] ++ X,[false] ++ ones (k+33)⟩ =
      some ⟨0,[false,true,false,false,true,true,false,true,true,false,false,true,true,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true] ++ X,ones (k+35)⟩ := by
    exact endSweep (k+33) ([false,false,true,true,false,true,true,false,false,true,true,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true] ++ X)
  have h8 : run0 table (166) ⟨0,[false,true,false,false,true,true,false,true,true,false,false,true,true,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true] ++ X,ones (k+35)⟩ =
      some ⟨0,[false,true,false,true,true] ++ X,[true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,false] ++ ones (k+35)⟩ := by
    rfl
  rw [show 8*(k+30)+321 = ((((((((3)+(2*(k+30)+7))+(24))+(2*(k+31)+7))+(64))+(2*(k+32)+7))+(24))+(2*(k+33)+7))+(166) by omega]
  exact join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (h0) h1) h2) h3) h4) h5) h6) h7) h8

theorem finishP (X : List Bool) (k : Nat) :
    run0 table 46 ⟨0,[false,false] ++ X,[true,true,false,true] ++ tailP k⟩ =
      some ⟨0,[false] ++ qWord ++ blocks 2 ++ X,ones (k+34)⟩ := by rfl

def tailQ (k : Nat) : List Bool := [true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false] ++ ones (k+35)

/-- The fixed prefix is checked for an arbitrary untouched left tail X and
    arbitrary right-run parameter k. Four long sweeps use endSweep. -/
theorem prepQ_run (X : List Bool) (k : Nat) :
    run0 table (8*(k+30)+331) ⟨0,[false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false,true,true] ++ X,ones (k+30)⟩ =
      some ⟨0,[false,true,false,true,true] ++ X,true::tailQ k⟩ := by
  have h0 : run0 table (3) ⟨0,[false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false,true,true] ++ X,ones (k+30)⟩ =
      some ⟨0,[false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false,true,true] ++ X,[false] ++ ones (k+30)⟩ := by
    rfl
  have h1 : run0 table (2*(k+30)+7) ⟨0,[false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false,true,true] ++ X,[false] ++ ones (k+30)⟩ =
      some ⟨0,[false,true,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false,true,true] ++ X,ones (k+32)⟩ := by
    exact endSweep (k+30) ([false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false,true,true] ++ X)
  have h2 : run0 table (24) ⟨0,[false,true,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false,true,true] ++ X,ones (k+32)⟩ =
      some ⟨0,[false,false,false,true,true,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false,true,true] ++ X,[false] ++ ones (k+31)⟩ := by
    rfl
  have h3 : run0 table (2*(k+31)+7) ⟨0,[false,false,false,true,true,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false,true,true] ++ X,[false] ++ ones (k+31)⟩ =
      some ⟨0,[false,true,false,false,true,true,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false,true,true] ++ X,ones (k+33)⟩ := by
    exact endSweep (k+31) ([false,false,true,true,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false,true,true] ++ X)
  have h4 : run0 table (64) ⟨0,[false,true,false,false,true,true,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false,true,true] ++ X,ones (k+33)⟩ =
      some ⟨0,[false,false,false,false,false,true,true,false,false,true,true,false,false,false,true,true,false,false,false,false,false,false,false,false,false,true,true] ++ X,[false] ++ ones (k+32)⟩ := by
    rfl
  have h5 : run0 table (2*(k+32)+7) ⟨0,[false,false,false,false,false,true,true,false,false,true,true,false,false,false,true,true,false,false,false,false,false,false,false,false,false,true,true] ++ X,[false] ++ ones (k+32)⟩ =
      some ⟨0,[false,true,false,false,false,false,true,true,false,false,true,true,false,false,false,true,true,false,false,false,false,false,false,false,false,false,true,true] ++ X,ones (k+34)⟩ := by
    exact endSweep (k+32) ([false,false,false,false,true,true,false,false,true,true,false,false,false,true,true,false,false,false,false,false,false,false,false,false,true,true] ++ X)
  have h6 : run0 table (24) ⟨0,[false,true,false,false,false,false,true,true,false,false,true,true,false,false,false,true,true,false,false,false,false,false,false,false,false,false,true,true] ++ X,ones (k+34)⟩ =
      some ⟨0,[false,false,false,true,true,false,true,true,false,false,true,true,false,false,false,true,true,false,false,false,false,false,false,false,false,false,true,true] ++ X,[false] ++ ones (k+33)⟩ := by
    rfl
  have h7 : run0 table (2*(k+33)+7) ⟨0,[false,false,false,true,true,false,true,true,false,false,true,true,false,false,false,true,true,false,false,false,false,false,false,false,false,false,true,true] ++ X,[false] ++ ones (k+33)⟩ =
      some ⟨0,[false,true,false,false,true,true,false,true,true,false,false,true,true,false,false,false,true,true,false,false,false,false,false,false,false,false,false,true,true] ++ X,ones (k+35)⟩ := by
    exact endSweep (k+33) ([false,false,true,true,false,true,true,false,false,true,true,false,false,false,true,true,false,false,false,false,false,false,false,false,false,true,true] ++ X)
  have h8 : run0 table (176) ⟨0,[false,true,false,false,true,true,false,true,true,false,false,true,true,false,false,false,true,true,false,false,false,false,false,false,false,false,false,true,true] ++ X,ones (k+35)⟩ =
      some ⟨0,[false,true,false,true,true] ++ X,[true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false] ++ ones (k+35)⟩ := by
    rfl
  rw [show 8*(k+30)+331 = ((((((((3)+(2*(k+30)+7))+(24))+(2*(k+31)+7))+(64))+(2*(k+32)+7))+(24))+(2*(k+33)+7))+(176) by omega]
  exact join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (h0) h1) h2) h3) h4) h5) h6) h7) h8

theorem finishQ (X : List Bool) (k : Nat) :
    run0 table 46 ⟨0,[false,false] ++ X,[true,true,false,true] ++ tailQ k⟩ =
      some ⟨0,[false] ++ pWord ++ blocks 2 ++ X,ones (k+34)⟩ := by rfl

/-- One leftward transfer consumes a 0011 block and prepends 1110 to r. -/
theorem leftOne (X R : List Bool) :
    run0 table 16 ⟨0,[false,true,false,true,true] ++ block ++ X,true::R⟩ =
      some ⟨0,[false,true,false,true,true] ++ X,[true,true,true,false,true] ++ R⟩ := by rfl

theorem leftLast (R : List Bool) :
    run0 table 16 ⟨0,[false,true,false,true,true],true::R⟩ =
      some ⟨0,[false,true],[true,true,true,false,true] ++ R⟩ := by rfl

def leftOut : List Bool := [true,true,true,false]

theorem rep_add (P : List Bool) (a b : Nat) :
    rep P (a+b) = rep P a ++ rep P b := by
  induction a with
  | zero => simp [rep]
  | succ a ih =>
    rw [Nat.succ_add]
    simp [rep,ih,List.append_assoc]

/-- Exact unbounded left sweep, including the implicit blank boundary. -/
theorem leftSweep (n : Nat) (R : List Bool) :
    run0 table (16*(n+1))
      ⟨0,[false,true,false,true,true] ++ blocks n,true::R⟩ =
      some ⟨0,[false,true],rep leftOut (n+1) ++ true::R⟩ := by
  induction n generalizing R with
  | zero => exact leftLast R
  | succ n ih =>
    have h1 : run0 table 16
        ⟨0,[false,true,false,true,true] ++ blocks (n+1),true::R⟩ =
        some ⟨0,[false,true,false,true,true] ++ blocks n,
          true::([true,true,false,true] ++ R)⟩ := by
      exact leftOne (blocks n) R
    have h2 := ih ([true,true,false,true] ++ R)
    have H := join0 h1 h2
    have he : rep leftOut (n+1) ++
        true::([true,true,false,true] ++ R) =
        rep leftOut (n+2) ++ true::R := by
      rw [show n+2 = (n+1)+1 by omega,rep_add leftOut (n+1) 1]
      simp [rep,leftOut,List.append_assoc]
    rw [show 16*(n+1+1) = 16+16*(n+1) by omega]
    simpa only [he] using H

theorem turn (R : List Bool) :
    run0 table 11 ⟨0,[false,true],true::R⟩ =
      some ⟨0,[false],[true,true,false,true] ++ R⟩ := by rfl

def rightIn : List Bool := [false,true,true,true]

theorem turn_rotate (m : Nat) (R : List Bool) :
    false::(rep leftOut m ++ true::R) =
      rep rightIn m ++ false::true::R := by
  induction m with
  | zero => rfl
  | succ m ih =>
    exact congrArg (fun x => rightIn ++ x) ih

theorem turnAfter (n : Nat) (R : List Bool) :
    run0 table 11 ⟨0,[false,true],rep leftOut (n+1) ++ true::R⟩ =
      some ⟨0,[false],[true,true] ++ rep rightIn (n+1) ++ false::true::R⟩ := by
  have H : run0 table 11 ⟨0,[false,true],rep leftOut (n+1) ++ true::R⟩ =
      some ⟨0,[false],[true,true] ++
        (false::(rep leftOut (n+1) ++ true::R))⟩ := by
    exact turn ([true,true,false] ++ rep leftOut n ++ true::R)
  rw [turn_rotate] at H
  exact H

theorem rightFirst (R : List Bool) :
    run0 table 10 ⟨0,[false],[true,true] ++ rightIn ++ R⟩ =
      some ⟨0,[false,false] ++ block,[true,true] ++ R⟩ := by rfl

theorem rightOne (L R : List Bool) :
    run0 table 10 ⟨0,[false,false] ++ L,[true,true] ++ rightIn ++ R⟩ =
      some ⟨0,[false,false] ++ block ++ L,[true,true] ++ R⟩ := by rfl

/-- Exact unbounded right sweep. The first block starts at implicit blank;
    the generic framed transfer then uses the existing sweepR induction. -/
theorem rightSweep (n : Nat) (R : List Bool) :
    run0 table (10*(n+1))
      ⟨0,[false],[true,true] ++ rep rightIn (n+1) ++ R⟩ =
      some ⟨0,[false,false] ++ blocks (n+1),[true,true] ++ R⟩ := by
  have h1 := rightFirst (rep rightIn n ++ R)
  have h2 := sweepR table 0 [false,false] [true,true] rightIn block 10
    rightOne n block R
  have H := join0 h1 h2
  have he : [false,false] ++ rep block n ++ block =
      [false,false] ++ blocks (n+1) := by
    rw [List.append_assoc,rep_snoc]
    rfl
  rw [show 10*(n+1) = 10+10*n by omega]
  simpa only [he, rep, List.append_assoc] using H

theorem stepP (n k : Nat) :
    run0 table (8*(k+30)+26*(n+1)+378) (sectionP n k) =
      some (sectionQ (n+2) (k+4)) := by
  have h0 := prepP_run (blocks n) k
  have h1 := leftSweep n (tailP k)
  have h2 := turnAfter n (tailP k)
  have h3 := rightSweep n (false::true::tailP k)
  have h4 := finishP (blocks (n+1)) k
  have H := join0 (join0 (join0 (join0 h0 h1) h2) h3) h4
  rw [show 8*(k+30)+26*(n+1)+378 =
    (((8*(k+30)+321)+16*(n+1))+11)+10*(n+1)+46 by omega]
  exact H

theorem stepQ (n k : Nat) :
    run0 table (8*(k+30)+26*(n+1)+388) (sectionQ n k) =
      some (sectionP (n+2) (k+4)) := by
  have h0 := prepQ_run (blocks n) k
  have h1 := leftSweep n (tailQ k)
  have h2 := turnAfter n (tailQ k)
  have h3 := rightSweep n (false::true::tailQ k)
  have h4 := finishQ (blocks (n+1)) k
  have H := join0 (join0 (join0 (join0 h0 h1) h2) h3) h4
  rw [show 8*(k+30)+26*(n+1)+388 =
    (((8*(k+30)+331)+16*(n+1))+11)+10*(n+1)+46 by omega]
  exact H

theorem cycle (n k : Nat) :
    run0 table (16*(k+30)+52*(n+1)+850) (sectionP n k) =
      some (sectionP (n+4) (k+8)) := by
  have H := join0 (stepP n k) (stepQ (n+2) (k+4))
  rw [show 16*(k+30)+52*(n+1)+850 =
    (8*(k+30)+26*(n+1)+378)+(8*((k+4)+30)+26*((n+2)+1)+388) by omega]
  exact H

def family (t : Nat) : Z0 := sectionP (36+4*t) (74+8*t)
def cycleCost (t : Nat) : Nat :=
  16*((74+8*t)+30)+52*((36+4*t)+1)+850

theorem family_next (t : Nat) :
    run0 table (cycleCost t) (family t) = some (family (t+1)) := by
  unfold cycleCost family
  rw [show 36+4*(t+1) = (36+4*t)+4 by omega,
      show 74+8*(t+1) = (74+8*t)+8 by omega]
  exact cycle (36+4*t) (74+8*t)

/-- Exact blank entry, independently checked in bounded primitive chunks. -/
def cp0 : Z0 := ⟨0,[],[]⟩
def cp1 : Z0 := ⟨2,[true,false,false,false,true,true,false,false,true,true,false,true,true,false,false,true,true,false,false,false,true,true,false,false,false,false,true,true,false,false,true,true],[true,true,true]⟩
def cp2 : Z0 := ⟨5,[true,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true,false,false,true,true],[true,false,false,true,true,false,true,true,true,true,true,true,true,true,true,true,true]⟩
def cp3 : Z0 := ⟨2,[true,false,false,false,false,false,false,true,true,false,false,false,false,true,true,false,false,true,true,false,false,false,true,true,false,false,false,false,false,false,false,false,false,true,true,false,false,true,true,false,false,false,false,false,true,true,false,false,false,false,true,true,false,false,true,true],[true,true,true,true,true,true,true]⟩
def cp4 : Z0 := ⟨4,[false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,true,true,false,false,false,false,true,true,false,false,true,true],[false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩
def cp5 : Z0 := ⟨1,[true,true,false,false,false,true,true,false,false,true,true,false,false,false,false,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true],[true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩
def cp6 : Z0 := ⟨4,[false,false,true,true,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,false,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true],[false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩
def cp7 : Z0 := ⟨3,[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,true,true,false,true,true,false,false,true,true,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true],[true,true,true,true,true,true,true,true,true,true,true]⟩
def cp8 : Z0 := ⟨2,[false,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true,false,false,true,true],[true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩
def cp9 : Z0 := ⟨3,[true,false,true,true,false,false,false,false,false,false,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true,false,false,true,true],[true,true,true,false,false,true,true,true,true,false,false,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩
def cp10 : Z0 := ⟨3,[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true,false,false,true,true],[true,true,true,true,true,true,true]⟩
def cp11 : Z0 := ⟨3,[false,false,true,true,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true,false,false,true,true],[true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩
def cp12 : Z0 := ⟨3,[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true,false,false,true,true,false,false,false,true,true,false,false,false,false,false,false,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true,false,false,true,true],[true,true,true,true,true]⟩
def cp13 : Z0 := ⟨0,[false,false,false,false,false,true,true,false,false,false,false,true,true,false,false,true,true],[false,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩
def cp14 : Z0 := ⟨1,[true,true,true,false,false,false,false,true,true,false,false,true,true,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,false,true,true,false,false,false,false,true,true,false,false,true,true],[true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩
def cp15 : Z0 := ⟨1,[true,true,false,false,false,true,true,true,true,false,false,false,false,true,true,false,false,true,true],[true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩
def cp16 : Z0 := ⟨3,[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true,false,false,true,true,false,false,false,true,true,false,false,false,false,false,false,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,true,true,false,false,false,false,true,true,false,false,true,true],[true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩
def cp17 : Z0 := ⟨0,[false,true,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,true,true,false,false,false,false,true,true,false,false,true,true],[true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩
def cp18 : Z0 := ⟨2,[true,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,false,true,true,false,false,true,true,false,false,false,false,false,false,true,true,false,false,true,true],[false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩
def cp19 : Z0 := ⟨2,[false,false,false,false,false,false,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,false,true,true,false,false,true,true,false,false,false,false,false,false,true,true,false,false,true,true],[false,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩
def cp20 : Z0 := ⟨2,[true,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,true,true,false,false,true,true,false,false,false,false,false,false,true,true,false,false,true,true],[true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩
def cp21 : Z0 := ⟨2,[true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,true,true,false,true,true,false,false,true,true,false,false,false,true,true,false,false,false,false,false,false,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,true,true,false,false,true,true,false,false,false,false,false,false,true,true,false,false,true,true],[true,true,true]⟩
def cp22 : Z0 := ⟨3,[false,false,false,true,true,true,true,false,false,false,false,false,false,true,true,false,false,true,true],[true,false,false,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩
def cp23 : Z0 := ⟨2,[true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true,false,true,true,true,true],[true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩
def cp24 : Z0 := ⟨4,[true,false,false,false,false,true,true,false,false,true,true,false,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true,false,true,true,true,true],[true,true,true,true,true,true,true,false,false,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩
def cp25 : Z0 := ⟨2,[true,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,false,false,true,true,false,false,false,false,true,true,false,true,true,true,true],[true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩
def cp26 : Z0 := ⟨3,[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true,false,false,true,true,false,false,false,true,true,false,false,false,false,false,false,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,false,false,true,true,false,false,false,false,true,true,false,true,true,true,true],[true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩
def cp27 : Z0 := ⟨3,[true,true,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,false,false,true,true,false,false,false,false,true,true,false,true,true,true,true],[true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩
def cp28 : Z0 := ⟨3,[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,true,true,false,false,false,false,true,true,false,true,true,true,true],[true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩
def cp29 : Z0 := ⟨3,[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,true,true,false,true,true,false,false,true,true,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,true,true,false,false,false,false,true,true,false,true,true,true,true],[true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩
def cp30 : Z0 := ⟨5,[true,false,false,true,true,false,false,true,true,false,true,true,false,false,false,false,true,true,false,true,true,true,true],[true,false,false,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩
def cp31 : Z0 := ⟨3,[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,false,false,false,false,true,true,false,false,false,false,false,true,true,false,false,false,true,true],[true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩
def cp32 : Z0 := ⟨3,[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,true,true,false,true,true,false,false,true,true,false,false,false,true,true,false,false,false,false,false,false,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,false,false,false,false,true,true,false,false,false,false,false,true,true,false,false,false,true,true],[true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩
def cp33 : Z0 := ⟨5,[true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,false,false,false,false,true,true,false,false,false,false,false,true,true,false,false,false,true,true],[true,false,false,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩
def cp34 : Z0 := ⟨2,[true,false,false,false,false,false,false,false,true,true,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,true,true,false,false,false,false,false,true,true,false,false,false,true,true],[true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩
def cp35 : Z0 := ⟨3,[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,true,true,false,true,true,false,false,true,true,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,true,true,false,false,false,false,false,true,true,false,false,false,true,true],[true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩
def cp36 : Z0 := ⟨2,[false,false,true,true,false,true,true,false,false,true,true,false,false,true,true,false,false,false,true,true,false,false,false,false,false,true,true,false,false,false,true,true],[false,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩
def cp37 : Z0 := ⟨3,[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,false,true,true,false,false,true,true,true,true,false,false,false,true,true],[true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩
def cp38 : Z0 := ⟨2,[true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,true,true,false,true,true,false,false,true,true,false,false,false,true,true,false,false,false,false,false,false,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,false,true,true,false,false,true,true,true,true,false,false,false,true,true],[true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩
def cp39 : Z0 := ⟨1,[false,true,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,false,true,true,false,false,true,true,true,true,false,false,false,true,true],[true,false,false,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩
def cp40 : Z0 := ⟨2,[true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,true,true,false,false,true,true,true,true,false,false,false,true,true],[true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩
def cp41 : Z0 := ⟨3,[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true,false,false,true,true,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,true,true,false,false,true,true,true,true,false,false,false,true,true],[true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩
def cp42 : Z0 := ⟨3,[true,true,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,true,true,false,false,true,true,true,true,false,false,false,true,true],[true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩
def cp43 : Z0 := ⟨1,[true,true,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,false,false,false,false,true,true,false,false,true,true,true,true,true,true],[true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩
def cp44 : Z0 := ⟨3,[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,true,true,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,false,false,false,false,true,true,false,false,true,true,true,true,true,true],[true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩
def cp45 : Z0 := ⟨1,[true,true,false,true,true,false,false,false,true,true,false,false,false,false,false,false,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,false,false,false,false,true,true,false,false,true,true,true,true,true,true],[false,false,true,false,false,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩
def cp46 : Z0 := ⟨5,[true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,false,false,false,false,true,true,false,false,true,true,true,true,true,true],[true,false,false,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩
def cp47 : Z0 := ⟨3,[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,true,true,false,false,true,true,true,true,true,true],[true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩
def cp48 : Z0 := ⟨0,[true,false,false,false,false,true,true,false,false,true,true,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,true,true,false,false,true,true,true,true,true,true],[false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩
def cp49 : Z0 := ⟨1,[false,true,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,true,true,false,false,true,true,true,true,true,true],[true,false,false,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩
def cp50 : Z0 := ⟨4,[true,false,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,true],[true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩
def cp51 : Z0 := ⟨3,[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,true,true,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,true],[true]⟩
def cp52 : Z0 := ⟨3,[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,true,true,false,true,true,false,false,true,true,false,false,false,true,true,false,false,false,false,false,false,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,true],[true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩
def cp53 : Z0 := ⟨0,[false,true,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,true],[true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩
def cp54 : Z0 := ⟨2,[false,false,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,true,true,true,false,false,false,false,true,true],[true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩
def cp55 : Z0 := ⟨2,[false,false,false,false,false,true,true,false,false,true,true,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,true,true,true,false,false,false,false,true,true],[true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩
def cp56 : Z0 := ⟨1,[true,true,false,false,false,true,true,false,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,true,true,true,false,false,false,false,true,true],[true,false,true,true,true,true,true,true,true,true,true,false,false,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩
def cp57 : Z0 := ⟨4,[false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,true,true,true,false,false,false,false,true,true],[false,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩
def cp58 : Z0 := ⟨2,[true,false,false,false,true,true,false,false,false,false,false,false,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,false,false,false,true,true,false,false,true,true,false,false,true,true],[true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩
def cp59 : Z0 := ⟨2,[false,false,false,false,false,true,true,false,false,true,true,false,false,false,true,true,false,false,false,false,false,false,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,false,false,false,true,true,false,false,true,true,false,false,true,true],[true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩
def cp60 : Z0 := ⟨3,[false,false,true,true,true,true,false,false,false,false,false,false,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,false,false,false,true,true,false,false,true,true,false,false,true,true],[true,true,true,true,true,true,true,false,false,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩
def cp61 : Z0 := ⟨2,[false,false,true,true,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,false,false,false,true,true,false,false,true,true,false,false,true,true],[false,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩

theorem entryChunk0 : run0 table 512 cp0 = some (cp1) := by rfl
theorem entryChunk1 : run0 table 512 cp1 = some (cp2) := by rfl
theorem entryChunk2 : run0 table 512 cp2 = some (cp3) := by rfl
theorem entryChunk3 : run0 table 512 cp3 = some (cp4) := by rfl
theorem entryChunk4 : run0 table 512 cp4 = some (cp5) := by rfl
theorem entryChunk5 : run0 table 512 cp5 = some (cp6) := by rfl
theorem entryChunk6 : run0 table 512 cp6 = some (cp7) := by rfl
theorem entryChunk7 : run0 table 512 cp7 = some (cp8) := by rfl
theorem entryChunk8 : run0 table 512 cp8 = some (cp9) := by rfl
theorem entryChunk9 : run0 table 512 cp9 = some (cp10) := by rfl
theorem entryChunk10 : run0 table 512 cp10 = some (cp11) := by rfl
theorem entryChunk11 : run0 table 512 cp11 = some (cp12) := by rfl
theorem entryChunk12 : run0 table 512 cp12 = some (cp13) := by rfl
theorem entryChunk13 : run0 table 512 cp13 = some (cp14) := by rfl
theorem entryChunk14 : run0 table 512 cp14 = some (cp15) := by rfl
theorem entryChunk15 : run0 table 512 cp15 = some (cp16) := by rfl
theorem entryChunk16 : run0 table 512 cp16 = some (cp17) := by rfl
theorem entryChunk17 : run0 table 512 cp17 = some (cp18) := by rfl
theorem entryChunk18 : run0 table 512 cp18 = some (cp19) := by rfl
theorem entryChunk19 : run0 table 512 cp19 = some (cp20) := by rfl
theorem entryChunk20 : run0 table 512 cp20 = some (cp21) := by rfl
theorem entryChunk21 : run0 table 512 cp21 = some (cp22) := by rfl
theorem entryChunk22 : run0 table 512 cp22 = some (cp23) := by rfl
theorem entryChunk23 : run0 table 512 cp23 = some (cp24) := by rfl
theorem entryChunk24 : run0 table 512 cp24 = some (cp25) := by rfl
theorem entryChunk25 : run0 table 512 cp25 = some (cp26) := by rfl
theorem entryChunk26 : run0 table 512 cp26 = some (cp27) := by rfl
theorem entryChunk27 : run0 table 512 cp27 = some (cp28) := by rfl
theorem entryChunk28 : run0 table 512 cp28 = some (cp29) := by rfl
theorem entryChunk29 : run0 table 512 cp29 = some (cp30) := by rfl
theorem entryChunk30 : run0 table 512 cp30 = some (cp31) := by rfl
theorem entryChunk31 : run0 table 512 cp31 = some (cp32) := by rfl
theorem entryChunk32 : run0 table 512 cp32 = some (cp33) := by rfl
theorem entryChunk33 : run0 table 512 cp33 = some (cp34) := by rfl
theorem entryChunk34 : run0 table 512 cp34 = some (cp35) := by rfl
theorem entryChunk35 : run0 table 512 cp35 = some (cp36) := by rfl
theorem entryChunk36 : run0 table 512 cp36 = some (cp37) := by rfl
theorem entryChunk37 : run0 table 512 cp37 = some (cp38) := by rfl
theorem entryChunk38 : run0 table 512 cp38 = some (cp39) := by rfl
theorem entryChunk39 : run0 table 512 cp39 = some (cp40) := by rfl
theorem entryChunk40 : run0 table 512 cp40 = some (cp41) := by rfl
theorem entryChunk41 : run0 table 512 cp41 = some (cp42) := by rfl
theorem entryChunk42 : run0 table 512 cp42 = some (cp43) := by rfl
theorem entryChunk43 : run0 table 512 cp43 = some (cp44) := by rfl
theorem entryChunk44 : run0 table 512 cp44 = some (cp45) := by rfl
theorem entryChunk45 : run0 table 512 cp45 = some (cp46) := by rfl
theorem entryChunk46 : run0 table 512 cp46 = some (cp47) := by rfl
theorem entryChunk47 : run0 table 512 cp47 = some (cp48) := by rfl
theorem entryChunk48 : run0 table 512 cp48 = some (cp49) := by rfl
theorem entryChunk49 : run0 table 512 cp49 = some (cp50) := by rfl
theorem entryChunk50 : run0 table 512 cp50 = some (cp51) := by rfl
theorem entryChunk51 : run0 table 512 cp51 = some (cp52) := by rfl
theorem entryChunk52 : run0 table 512 cp52 = some (cp53) := by rfl
theorem entryChunk53 : run0 table 512 cp53 = some (cp54) := by rfl
theorem entryChunk54 : run0 table 512 cp54 = some (cp55) := by rfl
theorem entryChunk55 : run0 table 512 cp55 = some (cp56) := by rfl
theorem entryChunk56 : run0 table 512 cp56 = some (cp57) := by rfl
theorem entryChunk57 : run0 table 512 cp57 = some (cp58) := by rfl
theorem entryChunk58 : run0 table 512 cp58 = some (cp59) := by rfl
theorem entryChunk59 : run0 table 512 cp59 = some (cp60) := by rfl
theorem entryChunk60 : run0 table 512 cp60 = some (cp61) := by rfl
theorem entryChunk61 : run0 table 495 cp61 = some (family 0) := by rfl

theorem first : run0 table 31727 ⟨0,[],[]⟩ = some (family 0) := by
  exact join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (entryChunk0) entryChunk1) entryChunk2) entryChunk3) entryChunk4) entryChunk5) entryChunk6) entryChunk7) entryChunk8) entryChunk9) entryChunk10) entryChunk11) entryChunk12) entryChunk13) entryChunk14) entryChunk15) entryChunk16) entryChunk17) entryChunk18) entryChunk19) entryChunk20) entryChunk21) entryChunk22) entryChunk23) entryChunk24) entryChunk25) entryChunk26) entryChunk27) entryChunk28) entryChunk29) entryChunk30) entryChunk31) entryChunk32) entryChunk33) entryChunk34) entryChunk35) entryChunk36) entryChunk37) entryChunk38) entryChunk39) entryChunk40) entryChunk41) entryChunk42) entryChunk43) entryChunk44) entryChunk45) entryChunk46) entryChunk47) entryChunk48) entryChunk49) entryChunk50) entryChunk51) entryChunk52) entryChunk53) entryChunk54) entryChunk55) entryChunk56) entryChunk57) entryChunk58) entryChunk59) entryChunk60) entryChunk61

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  exact never_of_growth table family 31727 cycleCost first
    (by intro t; unfold cycleCost; omega) family_next m hm

#print axioms endSweep
#print axioms stepP
#print axioms stepQ
#print axioms cycle
#print axioms first
#print axioms never
end BB6.Agent9Raw55LA11LF
