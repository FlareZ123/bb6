import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent32Raw30ZeroRELF91
open BB6Coverage BB6Coverage.Agent31Pump

def w (s : String) : List Bool := s.toList.map (· == '1')

namespace OneLC
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,2⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨true,false,2⟩)
  | 4,false => some (some ⟨true,false,5⟩)
  | 4,true => some (some ⟨true,true,0⟩)
  | 5,false => some (some ⟨true,false,1⟩)
  | _,_ => none
theorem seed0 : run0 table 80 ⟨0,w "",w ""⟩ = some ⟨1,w "11",w "11000011011"⟩ := rfl
theorem seed1 : run0 table 80 ⟨1,w "11",w "11000011011"⟩ = some ⟨4,w "10111",w "00110000111"⟩ := rfl
theorem seed2 : run0 table 80 ⟨4,w "10111",w "00110000111"⟩ = some ⟨1,w "01",w "10001100110000011011"⟩ := rfl
theorem seed3 : run0 table 80 ⟨1,w "01",w "10001100110000011011"⟩ = some ⟨4,w "0011",w "00110011001101111011"⟩ := rfl
theorem seed4 : run0 table 80 ⟨4,w "0011",w "00110011001101111011"⟩ = some ⟨1,w "1",w "000011001100110011111011"⟩ := rfl
theorem seed5 : run0 table 80 ⟨1,w "1",w "000011001100110011111011"⟩ = some ⟨2,w "01111011101110111",w "0000000111"⟩ := rfl
theorem seed6 : run0 table 80 ⟨2,w "01111011101110111",w "0000000111"⟩ = some ⟨4,w "10111011101110111",w "001100000111"⟩ := rfl
theorem seed7 : run0 table 80 ⟨4,w "10111011101110111",w "001100000111"⟩ = some ⟨1,w "01",w "1000110011001100110011011111"⟩ := rfl
theorem seed8 : run0 table 80 ⟨1,w "01",w "1000110011001100110011011111"⟩ = some ⟨2,w "0111101110111",w "000011001100111111"⟩ := rfl
theorem seed9 : run0 table 80 ⟨2,w "0111101110111",w "000011001100111111"⟩ = some ⟨4,w "10111011101110111011101110111",w "1111"⟩ := rfl
theorem seed10 : run0 table 80 ⟨4,w "10111011101110111011101110111",w "1111"⟩ = some ⟨1,w "10111011101110111",w "000011001100000011011"⟩ := rfl
theorem seed11 : run0 table 80 ⟨1,w "10111011101110111",w "000011001100000011011"⟩ = some ⟨1,w "011011101110111",w "1100110011001100000011011"⟩ := rfl
theorem seed12 : run0 table 80 ⟨1,w "011011101110111",w "1100110011001100000011011"⟩ = some ⟨4,w "001111101110111",w "0011001100110011011011011"⟩ := rfl
theorem seed13 : run0 table 80 ⟨4,w "001111101110111",w "0011001100110011011011011"⟩ = some ⟨4,w "101110111011101110111011101110111",w "011011011"⟩ := rfl
theorem seed14 : run0 table 80 ⟨4,w "101110111011101110111011101110111",w "011011011"⟩ = some ⟨1,w "011110111",w "100011001100110011001100111011011"⟩ := rfl
theorem seed15 : run0 table 80 ⟨1,w "011110111",w "100011001100110011001100111011011"⟩ = some ⟨2,w "1111101110111011101110111011101110111",w "1011011"⟩ := rfl
theorem seed16 : run0 table 80 ⟨2,w "1111101110111011101110111011101110111",w "1011011"⟩ = some ⟨2,w "0111101110111",w "0000110011001100110011000111011"⟩ := rfl
theorem seed17 : run0 table 80 ⟨2,w "0111101110111",w "0000110011001100110011000111011"⟩ = some ⟨4,w "10111011101110111011101110111",w "00110011000111011"⟩ := rfl
theorem seed18 : run0 table 12 ⟨4,w "10111011101110111011101110111",w "00110011000111011"⟩ = some ⟨3,w "10111011101110111011101110111011101110111",w "11011"⟩ := rfl
theorem seed : run0 table 1452 ⟨0,[],[]⟩ = some ⟨3,w "10111011101110111011101110111011101110111",w "11011"⟩ := by
  exact (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 seed0 seed1) seed2) seed3) seed4) seed5) seed6) seed7) seed8) seed9) seed10) seed11) seed12) seed13) seed14) seed15) seed16) seed17) seed18)
def family (_ : Nat) : Z0 := ⟨3,w "10111011101110111011101110111011101110111",w "11011"⟩
theorem first : run0 table 1452 ⟨0,[],[]⟩ = some (family 0) := seed
theorem growth (n : Nat) : run0 table 2 (family n) = some (family (n+1)) := rfl
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 1452 (fun _ => 2) first (by intro; decide) growth m hm
#print axioms never
end OneLC

namespace ZeroRD
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,2⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨false,true,3⟩)
  | 4,false => some (some ⟨true,false,5⟩)
  | 4,true => some (some ⟨true,true,0⟩)
  | 5,false => some (some ⟨true,false,1⟩)
  | _,_ => none
theorem seed0 : run0 table 80 ⟨0,w "",w ""⟩ = some ⟨1,w "11",w "11000011011"⟩ := rfl
theorem seed1 : run0 table 80 ⟨1,w "11",w "11000011011"⟩ = some ⟨4,w "10111",w "00110000111"⟩ := rfl
theorem seed2 : run0 table 80 ⟨4,w "10111",w "00110000111"⟩ = some ⟨1,w "01",w "10001100110000011011"⟩ := rfl
theorem seed3 : run0 table 80 ⟨1,w "01",w "10001100110000011011"⟩ = some ⟨4,w "0011",w "00110011001101111011"⟩ := rfl
theorem seed4 : run0 table 80 ⟨4,w "0011",w "00110011001101111011"⟩ = some ⟨1,w "1",w "000011001100110011111011"⟩ := rfl
theorem seed5 : run0 table 80 ⟨1,w "1",w "000011001100110011111011"⟩ = some ⟨2,w "01111011101110111",w "0000000111"⟩ := rfl
theorem seed6 : run0 table 80 ⟨2,w "01111011101110111",w "0000000111"⟩ = some ⟨4,w "10111011101110111",w "001100000111"⟩ := rfl
theorem seed7 : run0 table 80 ⟨4,w "10111011101110111",w "001100000111"⟩ = some ⟨1,w "01",w "1000110011001100110011011111"⟩ := rfl
theorem seed8 : run0 table 80 ⟨1,w "01",w "1000110011001100110011011111"⟩ = some ⟨2,w "0111101110111",w "000011001100111111"⟩ := rfl
theorem seed9 : run0 table 80 ⟨2,w "0111101110111",w "000011001100111111"⟩ = some ⟨4,w "10111011101110111011101110111",w "1111"⟩ := rfl
theorem seed10 : run0 table 80 ⟨4,w "10111011101110111011101110111",w "1111"⟩ = some ⟨1,w "10111011101110111",w "000011001100000011011"⟩ := rfl
theorem seed11 : run0 table 80 ⟨1,w "10111011101110111",w "000011001100000011011"⟩ = some ⟨1,w "011011101110111",w "1100110011001100000011011"⟩ := rfl
theorem seed12 : run0 table 80 ⟨1,w "011011101110111",w "1100110011001100000011011"⟩ = some ⟨4,w "001111101110111",w "0011001100110011011011011"⟩ := rfl
theorem seed13 : run0 table 80 ⟨4,w "001111101110111",w "0011001100110011011011011"⟩ = some ⟨4,w "101110111011101110111011101110111",w "011011011"⟩ := rfl
theorem seed14 : run0 table 80 ⟨4,w "101110111011101110111011101110111",w "011011011"⟩ = some ⟨1,w "011110111",w "100011001100110011001100111011011"⟩ := rfl
theorem seed15 : run0 table 80 ⟨1,w "011110111",w "100011001100110011001100111011011"⟩ = some ⟨2,w "1111101110111011101110111011101110111",w "1011011"⟩ := rfl
theorem seed16 : run0 table 80 ⟨2,w "1111101110111011101110111011101110111",w "1011011"⟩ = some ⟨2,w "0111101110111",w "0000110011001100110011000111011"⟩ := rfl
theorem seed17 : run0 table 80 ⟨2,w "0111101110111",w "0000110011001100110011000111011"⟩ = some ⟨4,w "10111011101110111011101110111",w "00110011000111011"⟩ := rfl
theorem seed18 : run0 table 80 ⟨4,w "10111011101110111011101110111",w "00110011000111011"⟩ = some ⟨4,w "00111110111011101110111011101110111011101110111",w "1011"⟩ := rfl
theorem seed19 : run0 table 80 ⟨4,w "00111110111011101110111011101110111011101110111",w "1011"⟩ = some ⟨2,w "01111011101110111",w "0000110011001100110011001100111011"⟩ := rfl
theorem seed20 : run0 table 80 ⟨2,w "01111011101110111",w "0000110011001100110011001100111011"⟩ = some ⟨4,w "10111011101110111",w "001100110011001100110011001100111011"⟩ := rfl
theorem seed21 : run0 table 80 ⟨4,w "10111011101110111",w "001100110011001100110011001100111011"⟩ = some ⟨1,w "1011101110111011101110111011101110111",w "0000110011000111"⟩ := rfl
theorem seed22 : run0 table 80 ⟨1,w "1011101110111011101110111011101110111",w "0000110011000111"⟩ = some ⟨1,w "1111101110111",w "1100110011001100110011001100110011000111"⟩ := rfl
theorem seed23 : run0 table 80 ⟨1,w "1111101110111",w "1100110011001100110011001100110011000111"⟩ = some ⟨1,w "01101110111011101110111011101110111",w "11001100110011000111"⟩ := rfl
theorem seed24 : run0 table 20 ⟨1,w "01101110111011101110111011101110111",w "11001100110011000111"⟩ = some ⟨3,w "1000111011101110111011101110111011101110111011101110111",w ""⟩ := rfl
theorem seed : run0 table 1940 ⟨0,[],[]⟩ = some ⟨3,w "1000111011101110111011101110111011101110111011101110111",w ""⟩ := by
  exact (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 seed0 seed1) seed2) seed3) seed4) seed5) seed6) seed7) seed8) seed9) seed10) seed11) seed12) seed13) seed14) seed15) seed16) seed17) seed18) seed19) seed20) seed21) seed22) seed23) seed24)
def family (n : Nat) : Z0 := ⟨3,w "10" ++ (rep (w "01") n ++ w "00111011101110111011101110111011101110111011101110111"),[]⟩
theorem first : run0 table 1940 ⟨0,[],[]⟩ = some (family 0) := seed
theorem cycle (L : List Bool) : run0 table 10 ⟨3,w "10" ++ L,[]⟩ = some ⟨3,w "1001" ++ L,[]⟩ := rfl
theorem growth (n : Nat) : run0 table 10 (family n) = some (family (n+1)) := by
  have H := cycle (rep (w "01") n ++ w "00111011101110111011101110111011101110111011101110111")
  simpa only [family,rep,List.append_assoc,show w "1001" = w "10" ++ w "01" by rfl] using H
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 1940 (fun _ => 10) first (by intro; decide) growth m hm
#print axioms never
end ZeroRD

namespace ZeroLDLF
-- false: D1=0LD; true: D1=0LF; F0 and D0 agree.
def table (v : Bool) : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,2⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨false,false,if v then 5 else 3⟩)
  | 4,false => some (some ⟨true,false,5⟩)
  | 4,true => some (some ⟨true,true,0⟩)
  | 5,false => some (some ⟨true,false,1⟩)
  | _,_ => none

theorem seed0 (v : Bool) : run0 (table v) 80 ⟨0,w "",w ""⟩ = some ⟨1,w "11",w "11000011011"⟩ := by cases v <;> rfl
theorem seed1 (v : Bool) : run0 (table v) 80 ⟨1,w "11",w "11000011011"⟩ = some ⟨4,w "10111",w "00110000111"⟩ := by cases v <;> rfl
theorem seed2 (v : Bool) : run0 (table v) 80 ⟨4,w "10111",w "00110000111"⟩ = some ⟨1,w "01",w "10001100110000011011"⟩ := by cases v <;> rfl
theorem seed3 (v : Bool) : run0 (table v) 80 ⟨1,w "01",w "10001100110000011011"⟩ = some ⟨4,w "0011",w "00110011001101111011"⟩ := by cases v <;> rfl
theorem seed4 (v : Bool) : run0 (table v) 80 ⟨4,w "0011",w "00110011001101111011"⟩ = some ⟨1,w "1",w "000011001100110011111011"⟩ := by cases v <;> rfl
theorem seed5 (v : Bool) : run0 (table v) 80 ⟨1,w "1",w "000011001100110011111011"⟩ = some ⟨2,w "01111011101110111",w "0000000111"⟩ := by cases v <;> rfl
theorem seed6 (v : Bool) : run0 (table v) 80 ⟨2,w "01111011101110111",w "0000000111"⟩ = some ⟨4,w "10111011101110111",w "001100000111"⟩ := by cases v <;> rfl
theorem seed7 (v : Bool) : run0 (table v) 80 ⟨4,w "10111011101110111",w "001100000111"⟩ = some ⟨1,w "01",w "1000110011001100110011011111"⟩ := by cases v <;> rfl
theorem seed8 (v : Bool) : run0 (table v) 80 ⟨1,w "01",w "1000110011001100110011011111"⟩ = some ⟨2,w "0111101110111",w "000011001100111111"⟩ := by cases v <;> rfl
theorem seed9 (v : Bool) : run0 (table v) 80 ⟨2,w "0111101110111",w "000011001100111111"⟩ = some ⟨4,w "10111011101110111011101110111",w "1111"⟩ := by cases v <;> rfl
theorem seed10 (v : Bool) : run0 (table v) 80 ⟨4,w "10111011101110111011101110111",w "1111"⟩ = some ⟨1,w "10111011101110111",w "000011001100000011011"⟩ := by cases v <;> rfl
theorem seed11 (v : Bool) : run0 (table v) 80 ⟨1,w "10111011101110111",w "000011001100000011011"⟩ = some ⟨1,w "011011101110111",w "1100110011001100000011011"⟩ := by cases v <;> rfl
theorem seed12 (v : Bool) : run0 (table v) 80 ⟨1,w "011011101110111",w "1100110011001100000011011"⟩ = some ⟨4,w "001111101110111",w "0011001100110011011011011"⟩ := by cases v <;> rfl
theorem seed13 (v : Bool) : run0 (table v) 80 ⟨4,w "001111101110111",w "0011001100110011011011011"⟩ = some ⟨4,w "101110111011101110111011101110111",w "011011011"⟩ := by cases v <;> rfl
theorem seed14 (v : Bool) : run0 (table v) 80 ⟨4,w "101110111011101110111011101110111",w "011011011"⟩ = some ⟨1,w "011110111",w "100011001100110011001100111011011"⟩ := by cases v <;> rfl
theorem seed15 (v : Bool) : run0 (table v) 80 ⟨1,w "011110111",w "100011001100110011001100111011011"⟩ = some ⟨2,w "1111101110111011101110111011101110111",w "1011011"⟩ := by cases v <;> rfl
theorem seed16 (v : Bool) : run0 (table v) 80 ⟨2,w "1111101110111011101110111011101110111",w "1011011"⟩ = some ⟨2,w "0111101110111",w "0000110011001100110011000111011"⟩ := by cases v <;> rfl
theorem seed17 (v : Bool) : run0 (table v) 80 ⟨2,w "0111101110111",w "0000110011001100110011000111011"⟩ = some ⟨4,w "10111011101110111011101110111",w "00110011000111011"⟩ := by cases v <;> rfl
theorem seed18 (v : Bool) : run0 (table v) 12 ⟨4,w "10111011101110111011101110111",w "00110011000111011"⟩ = some ⟨3,w "10111011101110111011101110111011101110111",w "11011"⟩ := by cases v <;> rfl
theorem seed (v : Bool) : run0 (table v) 1452 ⟨0,[],[]⟩ = some ⟨3,w "10111011101110111011101110111011101110111",w "11011"⟩ := by
  exact (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (seed0 v) (seed1 v)) (seed2 v)) (seed3 v)) (seed4 v)) (seed5 v)) (seed6 v)) (seed7 v)) (seed8 v)) (seed9 v)) (seed10 v)) (seed11 v)) (seed12 v)) (seed13 v)) (seed14 v)) (seed15 v)) (seed16 v)) (seed17 v)) (seed18 v))

def P := w "0111"
def Q := w "0011"
def start (n : Nat) : Z0 := ⟨3,true :: rep P (n+1),w "11011"⟩
def middle (n : Nat) : Z0 := ⟨0,w "0101111" ++ rep P n,w "11011"⟩

theorem bSweep (v : Bool) (n : Nat) (R : List Bool) :
    run0 (table v) (12*n+15) ⟨1,rep P n,w "000" ++ R⟩ =
      some ⟨0,w "11011",rep Q n ++ R⟩ := by
  have H := sweepL (table v) 1 [] (w "000") P Q 12
    (by intro L R; cases v <;> rfl) n [] R
  have h1 : run0 (table v) (12*n) ⟨1,rep P n,w "000" ++ R⟩ =
      some ⟨1,[],w "000" ++ (rep Q n ++ R)⟩ := by
    simpa only [List.nil_append,List.append_nil,List.append_assoc] using H
  have h2 : run0 (table v) 15 ⟨1,[],w "000" ++ (rep Q n ++ R)⟩ =
      some ⟨0,w "11011",rep Q n ++ R⟩ := by cases v <;> rfl
  exact join0 h1 h2

theorem aSweep (v : Bool) (n : Nat) (R : List Bool) :
    run0 (table v) (4*n) ⟨0,w "010111",w "011" ++ (rep Q n ++ R)⟩ =
      some ⟨0,w "010111" ++ rep P n,w "011" ++ R⟩ := by
  have H := sweepR (table v) 0 (w "010111") (w "011") Q P 4
    (by intro L R; cases v <;> rfl) n [] R
  simpa only [List.append_nil,List.append_assoc] using H

theorem phase1 (v : Bool) (n : Nat) :
    run0 (table v) (34+16*n) (start n) = some (middle n) := by
  cases n with
  | zero => cases v <;> rfl
  | succ n =>
    have h0 : run0 (table v) 5 (start (n+1)) =
        some ⟨1,rep P (n+1),w "000" ++ w "1011011"⟩ := by cases v <;> rfl
    have h1 := bSweep v (n+1) (w "1011011")
    have h2 : run0 (table v) 7 ⟨0,w "11011",rep Q (n+1) ++ w "1011011"⟩ =
        some ⟨0,w "010111",w "011" ++ (rep Q n ++ w "1011011")⟩ := by cases v <;> rfl
    have h3 := aSweep v n (w "1011011")
    have h4 : run0 (table v) 4 ⟨0,w "010111" ++ rep P n,w "011" ++ w "1011011"⟩ =
        some ⟨0,w "110111" ++ rep P (n+1),w "011011"⟩ := by cases v <;> rfl
    have h5 : run0 (table v) 7 ⟨0,w "110111" ++ rep P (n+1),w "011011"⟩ =
        some (middle (n+1)) := by cases v <;> rfl
    have H := join0 (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4) h5
    rw [show 34+16*(n+1)=5+(12*(n+1)+15)+7+4*n+4+7 by omega]
    exact H

theorem phase2 (v : Bool) (n : Nat) :
    run0 (table v) (42+16*n) (middle n) = some (start (n+1)) := by
  cases n with
  | zero => cases v <;> rfl
  | succ n =>
    have h0 : run0 (table v) 17 (middle (n+1)) =
        some ⟨1,rep P (n+1),w "000" ++ w "000111011"⟩ := by cases v <;> rfl
    have h1 := bSweep v (n+1) (w "000111011")
    have h2 : run0 (table v) 7 ⟨0,w "11011",rep Q (n+1) ++ w "000111011"⟩ =
        some ⟨0,w "010111",w "011" ++ (rep Q n ++ w "000111011")⟩ := by cases v <;> rfl
    have h3 := aSweep v n (w "000111011")
    have h4 : run0 (table v) 4 ⟨0,w "010111" ++ rep P n,w "011" ++ w "000111011"⟩ =
        some ⟨0,w "010111" ++ rep P (n+1),w "00111011"⟩ := by cases v <;> rfl
    have h5 : run0 (table v) 3 ⟨0,w "010111" ++ rep P (n+1),w "00111011"⟩ =
        some (start (n+1+1)) := by cases v <;> rfl
    have H := join0 (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4) h5
    rw [show 42+16*(n+1)=17+(12*(n+1)+15)+7+4*n+4+3 by omega]
    exact H

def family (n : Nat) : Z0 := start (n+9)
theorem first (v : Bool) : run0 (table v) 1452 ⟨0,[],[]⟩ = some (family 0) := seed v
theorem growth (v : Bool) (n : Nat) :
    run0 (table v) (76+32*(n+9)) (family n) = some (family (n+1)) := by
  have H := join0 (phase1 v (n+9)) (phase2 v (n+9))
  rw [show 76+32*(n+9)=(34+16*(n+9))+(42+16*(n+9)) by omega]
  simpa only [family,show n+9+1=n+1+9 by omega] using H

theorem never (v : Bool) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) family 1452 (fun n => 76+32*(n+9)) (first v) (by intro; omega) (growth v) m hm
theorem zeroLD (m : Machine) (hm : compatible (table false) m) : NeverHalts m := never false m hm
theorem zeroLF (m : Machine) (hm : compatible (table true) m) : NeverHalts m := never true m hm
#print axioms zeroLD
#print axioms zeroLF
end ZeroLDLF

end BB6.Agent32Raw30ZeroRELF91
