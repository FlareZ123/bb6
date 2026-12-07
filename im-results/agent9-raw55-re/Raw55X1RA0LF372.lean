import SweepPumping
import OneHoleFirstQuery
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace BB6.Agent25Raw55X1RA372
open BB6Coverage BB6Coverage.Agent31Pump

/-- Literal frozen leaf X1RA_1_0LF/372, with C1 undefined. -/
def table : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => none
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨true,true,3⟩)
  | 4,true => some (some ⟨true,true,0⟩)
  | 5,false => some (some ⟨true,false,4⟩)
  | 5,true => some (some ⟨true,false,5⟩)
  | _,_ => none

def w (s : String) : List Bool := s.toList.map (· == '1')
def P := w "110"
def V := w "101"
def Q := w "10"
def E (R : List Bool) : Z0 := ⟨4,[],R⟩
def A (L R : List Bool) : Z0 := ⟨0,L,R⟩

theorem rep_append_one (I : List Bool) (n : Nat) (R : List Bool) :
    rep I n ++ (I ++ R) = rep I (n+1) ++ R := by
  rw [← List.append_assoc, rep_snoc]
  rfl

theorem rep_add' (I : List Bool) (n k : Nat) :
    rep I (n+k) = rep I n ++ rep I k := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    rw [show n+1+k=n+k+1 by omega]
    simp only [rep,ih,List.append_assoc]

theorem rightP (L R : List Bool) :
    run0 table 3 (A (w "0" ++ L) (P ++ R)) =
      some (A (w "0" ++ V ++ L) R) := by rfl

theorem rightQ (L R : List Bool) :
    run0 table 2 ⟨4,w "00" ++ L,Q ++ R⟩ =
      some ⟨4,w "00" ++ Q ++ L,R⟩ := by rfl

theorem leftP (L R : List Bool) :
    run0 table 5 (A (w "11" ++ V ++ L) R) =
      some (A (w "11" ++ L) (P ++ R)) := by rfl

theorem leftQ (L R : List Bool) :
    run0 table 4 (A (w "110" ++ Q ++ L) R) =
      some (A (w "110" ++ L) (Q ++ R)) := by rfl

theorem rightPrefix (n : Nat) (R : List Bool) :
    run0 table (3*(n+1)) (E (rep P (n+1) ++ R)) =
      some (A (w "0" ++ rep V (n+1)) R) := by
  have h0 : run0 table 3 (E (P ++ (rep P n ++ R))) =
      some (A (w "0" ++ V) (rep P n ++ R)) := by rfl
  have h1 := sweepR table 0 (w "0") [] P V 3
    (by intro L R; exact rightP L R) n V R
  have h1' : run0 table (3*n) (A (w "0" ++ V) (rep P n ++ R)) =
      some (A (w "0" ++ rep V n ++ V) R) := by
    simpa only [A,List.append_assoc,List.nil_append] using h1
  have h := join0 h0 h1'
  rw [show 3*(n+1)=3+3*n by omega]
  have hv : rep V n ++ V = rep V (n+1) := rep_snoc V n
  simpa only [rep,List.append_assoc,hv] using h

/-- Three independent unbounded block counts, two of them positive. -/
def cfg (n a b : Nat) (T : List Bool) : Z0 :=
  E (rep P (n+1) ++ (w "100110" ++ (rep Q a ++ (rep P (b+1) ++ T))))

def stack (n a b : Nat) : List Bool :=
  rep V (b+1) ++ (w "0" ++ (rep Q a ++ (w "11011" ++ rep V (n+1))))

/-- Traverse the three packet blocks to the finite right-end control. -/
theorem forward (n a b : Nat) (T : List Bool) :
    run0 table (3*n+2*a+3*b+20) (cfg n a b T) =
      some (A (w "0" ++ stack n a b) T) := by
  let L := w "11011" ++ rep V (n+1)
  let R := rep P (b+1) ++ T
  have h0 := rightPrefix n (w "100110" ++ (rep Q a ++ R))
  have h1 : run0 table 14
      (A (w "0" ++ rep V (n+1)) (w "100110" ++ (rep Q a ++ R))) =
      some ⟨4,w "00" ++ L,rep Q a ++ R⟩ := by rfl
  have h2 := sweepR table 4 (w "00") [] Q Q 2
    (by intro X Y; exact rightQ X Y) a L R
  have h2' : run0 table (2*a) ⟨4,w "00" ++ L,rep Q a ++ R⟩ =
      some ⟨4,w "00" ++ (rep Q a ++ L),R⟩ := by
    simpa only [List.append_assoc,List.nil_append] using h2
  have h3 : run0 table 3 ⟨4,w "00" ++ (rep Q a ++ L),R⟩ =
      some (A (w "0" ++ (V ++ (w "0" ++ (rep Q a ++ L)))) (rep P b ++ T)) := by rfl
  have h4 := sweepR table 0 (w "0") [] P V 3
    (by intro X Y; exact rightP X Y) b (V ++ (w "0" ++ (rep Q a ++ L))) T
  have h4' : run0 table (3*b)
      (A (w "0" ++ (V ++ (w "0" ++ (rep Q a ++ L)))) (rep P b ++ T)) =
      some (A (w "0" ++ stack n a b) T) := by
    simpa only [A,stack,L,List.nil_append,List.append_assoc,rep_append_one] using h4
  have h := join0 (join0 (join0 (join0 h0 h1) h2') h3) h4'
  rw [show 3*n+2*a+3*b+20=3*(n+1)+14+2*a+3+3*b by omega]
  exact h

/-- Reverse sweep. The finite bridges never inspect the untouched tails. -/
theorem backward (n a b : Nat) (U : List Bool) :
    run0 table (5*n+4*a+5*b+23)
      (A (w "11" ++ stack n a b) U) =
      some (E (rep P (n+1) ++ (w "111011010" ++
        (rep Q a ++ (rep P (b+1) ++ U))))) := by
  let L := w "11011" ++ rep V (n+1)
  let R := rep P (b+1) ++ U
  have h0 := sweepL table 0 (w "11") [] V P 5
    (by intro X Y; exact leftP X Y) (b+1) (w "0" ++ (rep Q a ++ L)) U
  have h0' : run0 table (5*(b+1)) (A (w "11" ++ stack n a b) U) =
      some (A (w "110" ++ (rep Q a ++ L)) R) := by
    have hh : w "110" = w "11" ++ w "0" := by rfl
    simpa only [A,stack,L,R,List.nil_append,hh,List.append_assoc] using h0
  have h1 := sweepL table 0 (w "110") [] Q Q 4
    (by intro X Y; exact leftQ X Y) a L R
  have h1' : run0 table (4*a) (A (w "110" ++ (rep Q a ++ L)) R) =
      some (A (w "11011011" ++ rep V (n+1)) (rep Q a ++ R)) := by
    have hh : w "11011011" = w "110" ++ w "11011" := by rfl
    simpa only [A,L,List.nil_append,hh,List.append_assoc] using h1
  have h2 : run0 table 9 (A (w "11011011" ++ rep V (n+1)) (rep Q a ++ R)) =
      some (A (w "111" ++ rep V (n+1)) (w "11010" ++ (rep Q a ++ R))) := by rfl
  have h3 : run0 table 6
      (A (w "111" ++ rep V (n+1)) (w "11010" ++ (rep Q a ++ R))) =
      some (A (w "11" ++ rep V n) (w "111011010" ++ (rep Q a ++ R))) := by rfl
  have h4 := sweepL table 0 (w "11") [] V P 5
    (by intro X Y; exact leftP X Y) n [] (w "111011010" ++ (rep Q a ++ R))
  have h4' : run0 table (5*n)
      (A (w "11" ++ rep V n) (w "111011010" ++ (rep Q a ++ R))) =
      some (A (w "11") (rep P n ++ (w "111011010" ++ (rep Q a ++ R)))) := by
    simpa only [A,List.nil_append,List.append_nil,List.append_assoc] using h4
  have h5 : run0 table 3
      (A (w "11") (rep P n ++ (w "111011010" ++ (rep Q a ++ R)))) =
      some (E (rep P (n+1) ++ (w "111011010" ++ (rep Q a ++ R)))) := by
    simp only [rep,List.append_assoc]
    rfl
  have h := join0 (join0 (join0 (join0 (join0 h0' h1') h2) h3) h4') h5
  rw [show 5*n+4*a+5*b+23=5*(b+1)+4*a+9+6+5*n+3 by omega]
  exact h

/-- The intervening shorter return adds a P block. -/
theorem shortReturn (n : Nat) (R : List Bool) :
    run0 table (8*(n+1)+10) (E (rep P (n+1) ++ (w "1110" ++ R))) =
      some (E (rep P (n+2) ++ (w "100" ++ R))) := by
  have h0 := rightPrefix n (w "1110" ++ R)
  have h1 : run0 table 7 (A (w "0" ++ rep V (n+1)) (w "1110" ++ R)) =
      some (A (w "11" ++ rep V (n+1)) (w "100" ++ R)) := by rfl
  have h2 := sweepL table 0 (w "11") [] V P 5
    (by intro X Y; exact leftP X Y) (n+1) [] (w "100" ++ R)
  have h2' : run0 table (5*(n+1))
      (A (w "11" ++ rep V (n+1)) (w "100" ++ R)) =
      some (A (w "11") (rep P (n+1) ++ (w "100" ++ R))) := by
    simpa only [A,List.append_nil,List.nil_append,List.append_assoc] using h2
  have h3 : run0 table 3
      (A (w "11") (rep P (n+1) ++ (w "100" ++ R))) =
      some (E (rep P (n+2) ++ (w "100" ++ R))) := by
    simp only [rep,List.append_assoc]
    rfl
  have h := join0 (join0 (join0 h0 h1) h2') h3
  rw [show 8*(n+1)+10=3*(n+1)+7+5*(n+1)+3 by omega]
  exact h

/-- Every phase is a common forward sweep, one finite tail rewrite,
a common reverse sweep, and the short return. -/
theorem phaseCore (n a b k : Nat) (T U : List Bool)
    (tail : ∀ L, run0 table k (A (w "0" ++ L) T) = some (A (w "11" ++ L) U)) :
    run0 table (16*n+6*a+8*b+61+k) (cfg n a b T) =
      some (cfg (n+1) (a+1) b U) := by
  have h0 := forward n a b T
  have h1 := tail (stack n a b)
  have h2 := backward n a b U
  have h3 := shortReturn n (w "11010" ++ (rep Q a ++ (rep P (b+1) ++ U)))
  have h3' : run0 table (8*(n+1)+10)
      (E (rep P (n+1) ++ (w "111011010" ++ (rep Q a ++ (rep P (b+1) ++ U))))) =
      some (cfg (n+1) (a+1) b U) := by
    have e1 : w "111011010" = w "1110" ++ w "11010" := by rfl
    have e2 : w "11010" = w "110" ++ Q := by rfl
    have e3 : w "100110" = w "100" ++ w "110" := by rfl
    simpa only [cfg,rep,e1,e2,e3,List.append_assoc] using h3
  have h := join0 (join0 (join0 h0 h1) h2) h3'
  rw [show 16*n+6*a+8*b+61+k =
    (3*n+2*a+3*b+20)+k+(5*n+4*a+5*b+23)+(8*(n+1)+10) by omega]
  exact h

def T0 := w "10110110111010010"
def T1 := w "1011011010010010"
def T2 := w "10110111011101010010"
def T3 := w "1011010011101010010"
def T4 := w "10111011011011011010"
def T5 := w "1010011011011011010"

theorem phase0 (n a b : Nat) :
    run0 table (16*n+6*a+8*b+90) (cfg n a b T0) =
      some (cfg (n+1) (a+1) b T1) := by
  have h := phaseCore n a b 29 T0 T1 (by intro L; rfl)
  exact h

theorem phase1 (n a b : Nat) :
    run0 table (16*n+6*a+8*b+136) (cfg n a b T1) =
      some (cfg (n+1) (a+1) b T2) := by
  have h := phaseCore n a b 75 T1 T2 (by intro L; rfl)
  exact h

theorem phase2 (n a b : Nat) :
    run0 table (16*n+6*a+8*b+82) (cfg n a b T2) =
      some (cfg (n+1) (a+1) b T3) := by
  have h := phaseCore n a b 21 T2 T3 (by intro L; rfl)
  exact h

theorem phase3 (n a b : Nat) :
    run0 table (16*n+6*a+8*b+136) (cfg n a b T3) =
      some (cfg (n+1) (a+1) b T4) := by
  have h := phaseCore n a b 75 T3 T4 (by intro L; rfl)
  exact h

theorem phase4 (n a b : Nat) :
    run0 table (16*n+6*a+8*b+74) (cfg n a b T4) =
      some (cfg (n+1) (a+1) b T5) := by
  have h := phaseCore n a b 13 T4 T5 (by intro L; rfl)
  exact h

theorem phase5 (n a b : Nat) :
    run0 table (16*n+6*a+8*b+144) (cfg n a b T5) =
      some (cfg (n+1) (a+1) (b+2) T0) := by
  have h := phaseCore n a b 83 T5 (rep P 2 ++ T0) (by intro L; rfl)
  have he : cfg (n+1) (a+1) (b+2) T0 =
      cfg (n+1) (a+1) b (rep P 2 ++ T0) := by
    unfold cfg
    rw [show b+2+1=(b+1)+2 by omega,rep_add' P (b+1) 2]
    simp only [List.append_assoc]
  rw [he]
  exact h

/-- One complete six-phase epoch grows 6 P packets, 6 Q packets and 2 P packets. -/
def family (k : Nat) : Z0 := cfg (6*k+10) (6*k+6) (2*k+1) T0
def cost (k : Nat) : Nat := 2216+888*k

theorem first : run0 table 1774 ⟨0,[],[]⟩ = some (family 0) := by rfl

theorem growth (k : Nat) : run0 table (cost k) (family k) = some (family (k+1)) := by
  let n := 6*k+10
  let a := 6*k+6
  let b := 2*k+1
  have h0 := phase0 n a b
  have h1 := phase1 (n+1) (a+1) b
  have h2 := phase2 (n+2) (a+2) b
  have h3 := phase3 (n+3) (a+3) b
  have h4 := phase4 (n+4) (a+4) b
  have h5 := phase5 (n+5) (a+5) b
  have h := join0 (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4) h5
  change run0 table (cost k) (cfg n a b T0) = some (cfg (6*(k+1)+10) (6*(k+1)+6) (2*(k+1)+1) T0)
  rw [show 6*(k+1)+10=n+6 by dsimp [n]; omega,
      show 6*(k+1)+6=a+6 by dsimp [a]; omega,
      show 2*(k+1)+1=b+2 by dsimp [b]; omega]
  rw [show cost k =
    (16*n+6*a+8*b+90)+(16*(n+1)+6*(a+1)+8*b+136)+
    (16*(n+2)+6*(a+2)+8*b+82)+(16*(n+3)+6*(a+3)+8*b+136)+
    (16*(n+4)+6*(a+4)+8*b+74)+(16*(n+5)+6*(a+5)+8*b+144) by
      dsimp [cost,n,a,b]; omega]
  exact h

open BB6Coverage.FAR BB6.Agent13BlankDelay

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 1774 cost first (by intro k; unfold cost; omega) growth m hm

#print axioms first
#print axioms forward
#print axioms backward
#print axioms shortReturn
#print axioms phaseCore
#print axioms growth
#print axioms never
end BB6.Agent25Raw55X1RA372
