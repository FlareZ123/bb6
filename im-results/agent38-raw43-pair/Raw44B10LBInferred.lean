import SweepPumping
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
namespace BB6.Agent38Raw44B10LBInferred
open BB6Coverage BB6Coverage.Agent31Pump

open Lean in
local macro "bits" s:str : term => do
  let xs ← s.getString.toList.toArray.mapM fun c => if c == '1' then `(true) else `(false)
  `([$xs,*])

theorem conjRep (M P Q : List Bool) (h : M ++ P = Q ++ M) (n : Nat) :
    M ++ rep P n = rep Q n ++ M := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    calc
      _ = (M++P)++rep P n := by simp only [rep,List.append_assoc]
      _ = (Q++M)++rep P n := by rw [h]
      _ = Q++(M++rep P n) := by simp only [List.append_assoc]
      _ = _ := by rw [ih]; simp only [rep,List.append_assoc]

theorem rep_nil (n : Nat) : rep [] n = [] := by induction n with | zero => rfl | succ n ih => simp [rep,ih]
namespace M21
inductive Kind where
  | m21
  | m83
  | m160
  | m167
  deriving DecidableEq

def table (v : Kind) : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,3⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => match v with
    | .m21 => some (some ⟨false,false,4⟩)
    | .m83 => some (some ⟨false,true,4⟩)
    | .m160 => some (some ⟨false,true,4⟩)
    | .m167 => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,false => match v with
    | .m21 => some (some ⟨false,true,5⟩)
    | .m83 => some (some ⟨false,true,5⟩)
    | .m160 => some (some ⟨false,true,5⟩)
    | .m167 => none
  | 4,true => match v with
    | .m21 => some (some ⟨true,true,4⟩)
    | .m83 => some (some ⟨false,false,4⟩)
    | .m160 => some (some ⟨true,false,4⟩)
    | .m167 => some (some ⟨true,false,5⟩)
  | 5,false => match v with
    | .m21 => none
    | .m83 => some (some ⟨true,true,0⟩)
    | .m160 => none
    | .m167 => some (some ⟨false,true,5⟩)
  | 5,true => match v with
    | .m21 => some (some ⟨true,true,0⟩)
    | .m83 => none
    | .m160 => some (some ⟨true,true,0⟩)
    | .m167 => some (some ⟨true,true,0⟩)
  | _,_ => none

def family (n : Nat) : Z0 := ⟨1, bits "11", bits "00011100011100011100000011100" ++ rep (bits "11100") n ++ bits "000111" ++ rep (bits "011") n ++ bits "111"⟩
theorem entry (v : Kind) : run0 (table v) 1014 ⟨0,[],[]⟩ = some (family 0) := by cases v <;> decide

theorem growth (v : Kind) (n : Nat) : run0 (table v) (44*n+622) (family n) = some (family (n+1)) := by
  have h0 : run0 (table v) 207 ⟨1, bits "11", bits "00011100011100011100000011100" ++ rep (bits "11100") n ++ bits "000111" ++ rep (bits "011") n ++ bits "111"⟩ = some ⟨1, bits "0111111011111011111011111", bits "1110011100" ++ rep (bits "11100") n ++ bits "000111" ++ rep (bits "011") n ++ bits "111"⟩ := by cases v <;> rfl
  have h1 : run0 (table v) (13*n) ⟨1, bits "0111111011111011111011111", bits "1110011100" ++ rep (bits "11100") n ++ bits "000111" ++ rep (bits "011") n ++ bits "111"⟩ = some ⟨1, bits "011" ++ rep (bits "01111") n ++ bits "1111011111011111011111", bits "1110011100000111" ++ rep (bits "011") n ++ bits "111"⟩ := by
    have hp := sweepR (table v) 1 (bits "011") (bits "1110011100") (bits "11100") (bits "01111") 13 (by intro L R; cases v <;> rfl) n (bits "1111011111011111011111") (bits "000111" ++ rep (bits "011") n ++ bits "111")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h2 : run0 (table v) 31 ⟨1, bits "011" ++ rep (bits "01111") n ++ bits "1111011111011111011111", bits "1110011100000111" ++ rep (bits "011") n ++ bits "111"⟩ = some ⟨1, bits "110111101111" ++ rep (bits "01111") n ++ bits "1111011111011111011111", bits "1110111" ++ rep (bits "011") n ++ bits "111"⟩ := by cases v <;> rfl
  have h3 : run0 (table v) (9*n) ⟨1, bits "110111101111" ++ rep (bits "01111") n ++ bits "1111011111011111011111", bits "1110111" ++ rep (bits "011") n ++ bits "111"⟩ = some ⟨1, bits "1101111011111111011111011111011111", rep (bits "00111") n ++ bits "1110111" ++ rep (bits "011") n ++ bits "111"⟩ := by
    have hp := sweepL (table v) 1 (bits "110111101111") (bits "") (bits "01111") (bits "00111") 9 (by intro L R; cases v <;> rfl) n (bits "1111011111011111011111") (bits "1110111" ++ rep (bits "011") n ++ bits "111")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h4 : run0 (table v) 259 ⟨1, bits "1101111011111111011111011111011111", rep (bits "00111") n ++ bits "1110111" ++ rep (bits "011") n ++ bits "111"⟩ = some ⟨1, bits "0111111011111011111011111", bits "1110011100111" ++ rep (bits "00111") n ++ bits "1110111" ++ rep (bits "011") n ++ bits "111"⟩ := by cases v <;> rfl
  have h5 : run0 (table v) (13*n) ⟨1, bits "0111111011111011111011111", bits "1110011100111" ++ rep (bits "00111") n ++ bits "1110111" ++ rep (bits "011") n ++ bits "111"⟩ = some ⟨1, bits "011" ++ rep (bits "01111") n ++ bits "1111011111011111011111", bits "11100111001111110111" ++ rep (bits "011") n ++ bits "111"⟩ := by
    have hp := sweepR (table v) 1 (bits "011") (bits "1110011100111") (bits "00111") (bits "01111") 13 (by intro L R; cases v <;> rfl) n (bits "1111011111011111011111") (bits "1110111" ++ rep (bits "011") n ++ bits "111")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h6 : run0 (table v) 71 ⟨1, bits "011" ++ rep (bits "01111") n ++ bits "1111011111011111011111", bits "11100111001111110111" ++ rep (bits "011") n ++ bits "111"⟩ = some ⟨1, bits "11110111101111" ++ rep (bits "01111") n ++ bits "1111011111011111011111", bits "000111011" ++ rep (bits "011") n ++ bits "111"⟩ := by cases v <;> rfl
  have h7 : run0 (table v) (9*n) ⟨1, bits "11110111101111" ++ rep (bits "01111") n ++ bits "1111011111011111011111", bits "000111011" ++ rep (bits "011") n ++ bits "111"⟩ = some ⟨1, bits "111101111011111111011111011111011111", rep (bits "11100") n ++ bits "000111011" ++ rep (bits "011") n ++ bits "111"⟩ := by
    have hp := sweepL (table v) 1 (bits "11110111101111") (bits "") (bits "01111") (bits "11100") 9 (by intro L R; cases v <;> rfl) n (bits "1111011111011111011111") (bits "000111011" ++ rep (bits "011") n ++ bits "111")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h8 : run0 (table v) 54 ⟨1, bits "111101111011111111011111011111011111", rep (bits "11100") n ++ bits "000111011" ++ rep (bits "011") n ++ bits "111"⟩ = some ⟨1, bits "11", bits "0001110001110001110000001110011100" ++ rep (bits "11100") n ++ bits "000111011" ++ rep (bits "011") n ++ bits "111"⟩ := by cases v <;> rfl
  have H := h0
  have H := join0 H h1
  have H := join0 H h2
  have H := join0 H h3
  have H := join0 H h4
  have H := join0 H h5
  have H := join0 H h6
  have H := join0 H h7
  have H := join0 H h8
  rw [show 207+13*n+31+9*n+259+13*n+71+9*n+54 = 44*n+622 by omega] at H
  have hlast : (⟨1, bits "11", bits "0001110001110001110000001110011100" ++ rep (bits "11100") n ++ bits "000111011" ++ rep (bits "011") n ++ bits "111"⟩ : Z0) = ⟨1, bits "11", bits "0001110001110001110000001110011100" ++ rep (bits "11100") n ++ bits "000111011" ++ rep (bits "011") n ++ bits "111"⟩ := by
    congr 1
  rw [hlast] at H
  simp only [family,rep,List.append_assoc,List.nil_append,List.append_nil] at H ⊢
  exact H

theorem never (v : Kind) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) family 1014 (fun n => 44*n+622) (entry v) (by intro; omega) (growth v) m hm
#print axioms entry
#print axioms growth
#print axioms never
end M21

namespace M142
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,3⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨false,true,5⟩)
  | 5,true => some (some ⟨true,false,4⟩)
  | _,_ => none

def family (n : Nat) : Z0 := ⟨1, bits "11", bits "00011100011100011100000011100" ++ rep (bits "11100") n ++ bits "000111" ++ rep (bits "011") n ++ bits "111"⟩
theorem entry : run0 table 906 ⟨0,[],[]⟩ = some (family 0) := by decide

theorem growth (n : Nat) : run0 table (40*n+554) (family n) = some (family (n+1)) := by
  have h0 : run0 table 185 ⟨1, bits "11", bits "00011100011100011100000011100" ++ rep (bits "11100") n ++ bits "000111" ++ rep (bits "011") n ++ bits "111"⟩ = some ⟨4, bits "001111111011111011111011111", bits "10011100" ++ rep (bits "11100") n ++ bits "000111" ++ rep (bits "011") n ++ bits "111"⟩ := rfl
  have h1 : run0 table (11*n) ⟨4, bits "001111111011111011111011111", bits "10011100" ++ rep (bits "11100") n ++ bits "000111" ++ rep (bits "011") n ++ bits "111"⟩ = some ⟨4, bits "00111" ++ rep (bits "01111") n ++ bits "1111011111011111011111", bits "10011100000111" ++ rep (bits "011") n ++ bits "111"⟩ := by
    have hp := sweepR table 4 (bits "00111") (bits "10011100") (bits "11100") (bits "01111") 11 (by intro L R; rfl) n (bits "1111011111011111011111") (bits "000111" ++ rep (bits "011") n ++ bits "111")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h2 : run0 table 23 ⟨4, bits "00111" ++ rep (bits "01111") n ++ bits "1111011111011111011111", bits "10011100000111" ++ rep (bits "011") n ++ bits "111"⟩ = some ⟨1, bits "110111101111" ++ rep (bits "01111") n ++ bits "1111011111011111011111", bits "1110111" ++ rep (bits "011") n ++ bits "111"⟩ := rfl
  have h3 : run0 table (9*n) ⟨1, bits "110111101111" ++ rep (bits "01111") n ++ bits "1111011111011111011111", bits "1110111" ++ rep (bits "011") n ++ bits "111"⟩ = some ⟨1, bits "1101111011111111011111011111011111", rep (bits "00111") n ++ bits "1110111" ++ rep (bits "011") n ++ bits "111"⟩ := by
    have hp := sweepL table 1 (bits "110111101111") (bits "") (bits "01111") (bits "00111") 9 (by intro L R; rfl) n (bits "1111011111011111011111") (bits "1110111" ++ rep (bits "011") n ++ bits "111")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h4 : run0 table 237 ⟨1, bits "1101111011111111011111011111011111", rep (bits "00111") n ++ bits "1110111" ++ rep (bits "011") n ++ bits "111"⟩ = some ⟨4, bits "001111111011111011111011111", bits "10011100111" ++ rep (bits "00111") n ++ bits "1110111" ++ rep (bits "011") n ++ bits "111"⟩ := rfl
  have h5 : run0 table (11*n) ⟨4, bits "001111111011111011111011111", bits "10011100111" ++ rep (bits "00111") n ++ bits "1110111" ++ rep (bits "011") n ++ bits "111"⟩ = some ⟨4, bits "00111" ++ rep (bits "01111") n ++ bits "1111011111011111011111", bits "100111001111110111" ++ rep (bits "011") n ++ bits "111"⟩ := by
    have hp := sweepR table 4 (bits "00111") (bits "10011100111") (bits "00111") (bits "01111") 11 (by intro L R; rfl) n (bits "1111011111011111011111") (bits "1110111" ++ rep (bits "011") n ++ bits "111")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h6 : run0 table 55 ⟨4, bits "00111" ++ rep (bits "01111") n ++ bits "1111011111011111011111", bits "100111001111110111" ++ rep (bits "011") n ++ bits "111"⟩ = some ⟨1, bits "11110111101111" ++ rep (bits "01111") n ++ bits "1111011111011111011111", bits "000111011" ++ rep (bits "011") n ++ bits "111"⟩ := rfl
  have h7 : run0 table (9*n) ⟨1, bits "11110111101111" ++ rep (bits "01111") n ++ bits "1111011111011111011111", bits "000111011" ++ rep (bits "011") n ++ bits "111"⟩ = some ⟨1, bits "111101111011111111011111011111011111", rep (bits "11100") n ++ bits "000111011" ++ rep (bits "011") n ++ bits "111"⟩ := by
    have hp := sweepL table 1 (bits "11110111101111") (bits "") (bits "01111") (bits "11100") 9 (by intro L R; rfl) n (bits "1111011111011111011111") (bits "000111011" ++ rep (bits "011") n ++ bits "111")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h8 : run0 table 54 ⟨1, bits "111101111011111111011111011111011111", rep (bits "11100") n ++ bits "000111011" ++ rep (bits "011") n ++ bits "111"⟩ = some ⟨1, bits "11", bits "0001110001110001110000001110011100" ++ rep (bits "11100") n ++ bits "000111011" ++ rep (bits "011") n ++ bits "111"⟩ := rfl
  have H := h0
  have H := join0 H h1
  have H := join0 H h2
  have H := join0 H h3
  have H := join0 H h4
  have H := join0 H h5
  have H := join0 H h6
  have H := join0 H h7
  have H := join0 H h8
  rw [show 185+11*n+23+9*n+237+11*n+55+9*n+54 = 40*n+554 by omega] at H
  have hlast : (⟨1, bits "11", bits "0001110001110001110000001110011100" ++ rep (bits "11100") n ++ bits "000111011" ++ rep (bits "011") n ++ bits "111"⟩ : Z0) = ⟨1, bits "11", bits "0001110001110001110000001110011100" ++ rep (bits "11100") n ++ bits "000111011" ++ rep (bits "011") n ++ bits "111"⟩ := by
    congr 1
  rw [hlast] at H
  simp only [family,rep,List.append_assoc,List.nil_append,List.append_nil] at H ⊢
  exact H

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 906 (fun n => 40*n+554) (entry) (by intro; omega) (growth) m hm
#print axioms entry
#print axioms growth
#print axioms never
end M142

namespace M65
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,0⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,true => some (some ⟨false,true,5⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | 5,true => some (some ⟨false,false,5⟩)
  | _,_ => none

def family (n : Nat) : Z0 := ⟨5, bits "001011" ++ rep (bits "111101011111010111110101") n, []⟩
theorem entry : run0 table 14 ⟨0,[],[]⟩ = some (family 0) := by decide

theorem growth (n : Nat) : run0 table (960*n+530) (family n) = some (family (n+1)) := by
  have h0 : run0 table 34 ⟨5, bits "001011" ++ rep (bits "111101011111010111110101") n, []⟩ = some ⟨1, bits "1111" ++ rep (bits "111101011111010111110101") n, bits "111001"⟩ := rfl
  have h1 : run0 table (168*n) ⟨1, bits "1111" ++ rep (bits "111101011111010111110101") n, bits "111001"⟩ = some ⟨1, bits "1111", rep (bits "011100100111001001110010") n ++ bits "111001"⟩ := by
    have hp := sweepL table 1 (bits "1111") (bits "") (bits "111101011111010111110101") (bits "011100100111001001110010") 168 (by intro L R; rfl) n ([]) (bits "111001")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h2 : run0 table 10 ⟨1, bits "1111", rep (bits "011100100111001001110010") n ++ bits "111001"⟩ = some ⟨2, bits "11", bits "1100" ++ rep (bits "011100100111001001110010") n ++ bits "111001"⟩ := rfl
  have h3 : run0 table (72*n) ⟨2, bits "11", bits "1100" ++ rep (bits "011100100111001001110010") n ++ bits "111001"⟩ = some ⟨2, bits "11" ++ rep (bits "111101011111010111110101") n, bits "1100111001"⟩ := by
    have hp := sweepR table 2 (bits "11") (bits "1100") (bits "011100100111001001110010") (bits "111101011111010111110101") 72 (by intro L R; rfl) n ([]) (bits "111001")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h4 : run0 table 29 ⟨2, bits "11" ++ rep (bits "111101011111010111110101") n, bits "1100111001"⟩ = some ⟨1, bits "011010111" ++ rep (bits "111101011111010111110101") n, bits "000"⟩ := rfl
  have h5 : run0 table (168*n) ⟨1, bits "011010111" ++ rep (bits "111101011111010111110101") n, bits "000"⟩ = some ⟨1, bits "011010111", bits "000" ++ rep (bits "011100100111001001110010") n⟩ := by
    have hp := sweepL table 1 (bits "011010111") (bits "000") (bits "111101011111010111110101") (bits "011100100111001001110010") 168 (by intro L R; rfl) n ([]) ([])
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h6 : run0 table 43 ⟨1, bits "011010111", bits "000" ++ rep (bits "011100100111001001110010") n⟩ = some ⟨2, bits "11", bits "110001110010" ++ rep (bits "011100100111001001110010") n⟩ := rfl
  have h7 : run0 table (72*n) ⟨2, bits "11", bits "110001110010" ++ rep (bits "011100100111001001110010") n⟩ = some ⟨2, bits "11" ++ rep (bits "111101011111010111110101") n, bits "110001110010"⟩ := by
    have hp := sweepR table 2 (bits "11") (bits "110001110010") (bits "011100100111001001110010") (bits "111101011111010111110101") 72 (by intro L R; rfl) n ([]) ([])
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h8 : run0 table 61 ⟨2, bits "11" ++ rep (bits "111101011111010111110101") n, bits "110001110010"⟩ = some ⟨1, bits "11111110101" ++ rep (bits "111101011111010111110101") n, bits "111001"⟩ := rfl
  have h9 : run0 table (168*n) ⟨1, bits "11111110101" ++ rep (bits "111101011111010111110101") n, bits "111001"⟩ = some ⟨1, bits "11111110101", rep (bits "001110010011100100111001") n ++ bits "111001"⟩ := by
    have hp := sweepL table 1 (bits "11111110101") (bits "") (bits "111101011111010111110101") (bits "001110010011100100111001") 168 (by intro L R; rfl) n ([]) (bits "111001")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h10 : run0 table 65 ⟨1, bits "11111110101", rep (bits "001110010011100100111001") n ++ bits "111001"⟩ = some ⟨2, bits "11", bits "11000111001" ++ rep (bits "001110010011100100111001") n ++ bits "111001"⟩ := rfl
  have h11 : run0 table (72*n) ⟨2, bits "11", bits "11000111001" ++ rep (bits "001110010011100100111001") n ++ bits "111001"⟩ = some ⟨2, bits "11" ++ rep (bits "111101011111010111110101") n, bits "11000111001111001"⟩ := by
    have hp := sweepR table 2 (bits "11") (bits "11000111001") (bits "001110010011100100111001") (bits "111101011111010111110101") 72 (by intro L R; rfl) n ([]) (bits "111001")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h12 : run0 table 87 ⟨2, bits "11" ++ rep (bits "111101011111010111110101") n, bits "11000111001111001"⟩ = some ⟨1, bits "111111111010111110101" ++ rep (bits "111101011111010111110101") n, bits "0111001"⟩ := rfl
  have h13 : run0 table (168*n) ⟨1, bits "111111111010111110101" ++ rep (bits "111101011111010111110101") n, bits "0111001"⟩ = some ⟨1, bits "111111111010111110101", rep (bits "111001001110010011100100") n ++ bits "0111001"⟩ := by
    have hp := sweepL table 1 (bits "111111111010111110101") (bits "") (bits "111101011111010111110101") (bits "111001001110010011100100") 168 (by intro L R; rfl) n ([]) (bits "0111001")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h14 : run0 table 123 ⟨1, bits "111111111010111110101", rep (bits "111001001110010011100100") n ++ bits "0111001"⟩ = some ⟨2, bits "11", bits "110001110010011100100" ++ rep (bits "111001001110010011100100") n ++ bits "0111001"⟩ := rfl
  have h15 : run0 table (72*n) ⟨2, bits "11", bits "110001110010011100100" ++ rep (bits "111001001110010011100100") n ++ bits "0111001"⟩ = some ⟨2, bits "11" ++ rep (bits "111101011111010111110101") n, bits "1100011100100111001000111001"⟩ := by
    have hp := sweepR table 2 (bits "11") (bits "110001110010011100100") (bits "111001001110010011100100") (bits "111101011111010111110101") 72 (by intro L R; rfl) n ([]) (bits "0111001")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h16 : run0 table 78 ⟨2, bits "11" ++ rep (bits "111101011111010111110101") n, bits "1100011100100111001000111001"⟩ = some ⟨5, bits "001011111101011111010111110101" ++ rep (bits "111101011111010111110101") n, []⟩ := rfl
  have H := h0
  have H := join0 H h1
  have H := join0 H h2
  have H := join0 H h3
  have H := join0 H h4
  have H := join0 H h5
  have H := join0 H h6
  have H := join0 H h7
  have H := join0 H h8
  have H := join0 H h9
  have H := join0 H h10
  have H := join0 H h11
  have H := join0 H h12
  have H := join0 H h13
  have H := join0 H h14
  have H := join0 H h15
  have H := join0 H h16
  rw [show 34+168*n+10+72*n+29+168*n+43+72*n+61+168*n+65+72*n+87+168*n+123+72*n+78 = 960*n+530 by omega] at H
  have hlast : (⟨5, bits "001011111101011111010111110101" ++ rep (bits "111101011111010111110101") n, []⟩ : Z0) = ⟨5, bits "001011111101011111010111110101" ++ rep (bits "111101011111010111110101") n, []⟩ := by
    congr 1
  rw [hlast] at H
  simp only [family,rep,List.append_assoc,List.nil_append,List.append_nil] at H ⊢
  exact H

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 14 (fun n => 960*n+530) (entry) (by intro; omega) (growth) m hm
#print axioms entry
#print axioms growth
#print axioms never
end M65

namespace M182
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,true => some (some ⟨true,true,0⟩)
  | 5,false => some (some ⟨false,false,3⟩)
  | 5,true => some (some ⟨true,true,1⟩)
  | _,_ => none

def family (n : Nat) : Z0 := ⟨5, bits "101011101111101111" ++ rep (bits "101111") n ++ bits "0111101111101111101111011110111101111011110111101111011110111101111011110111101111011110111101111" ++ rep (bits "01111") n ++ bits "1111", bits "11"⟩
theorem entry : run0 table 6123 ⟨0,[],[]⟩ = some (family 0) := by decide

theorem growth (n : Nat) : run0 table (44*n+611) (family n) = some (family (n+1)) := by
  have h0 : run0 table 49 ⟨5, bits "101011101111101111" ++ rep (bits "101111") n ++ bits "0111101111101111101111011110111101111011110111101111011110111101111011110111101111011110111101111" ++ rep (bits "01111") n ++ bits "1111", bits "11"⟩ = some ⟨1, bits "111101111101111101111" ++ rep (bits "101111") n ++ bits "0111101111101111101111011110111101111011110111101111011110111101111011110111101111011110111101111" ++ rep (bits "01111") n ++ bits "1111", bits "111111"⟩ := rfl
  have h1 : run0 table (10*n) ⟨1, bits "111101111101111101111" ++ rep (bits "101111") n ++ bits "0111101111101111101111011110111101111011110111101111011110111101111011110111101111011110111101111" ++ rep (bits "01111") n ++ bits "1111", bits "111111"⟩ = some ⟨1, bits "1111011111011111011110111101111101111101111011110111101111011110111101111011110111101111011110111101111011110111101111" ++ rep (bits "01111") n ++ bits "1111", rep (bits "011100") n ++ bits "111111"⟩ := by
    have hp := sweepL table 1 (bits "111101111101111101111") (bits "") (bits "101111") (bits "011100") 10 (by intro L R; rfl) n (bits "0111101111101111101111011110111101111011110111101111011110111101111011110111101111011110111101111" ++ rep (bits "01111") n ++ bits "1111") (bits "111111")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h2 : run0 table 58 ⟨1, bits "1111011111011111011110111101111101111101111011110111101111011110111101111011110111101111011110111101111011110111101111" ++ rep (bits "01111") n ++ bits "1111", rep (bits "011100") n ++ bits "111111"⟩ = some ⟨1, bits "111101111011110111101111011110111101111011110111101111011110111101111011110111101111" ++ rep (bits "01111") n ++ bits "1111", bits "0111000111001110011100011100011100" ++ rep (bits "011100") n ++ bits "111111"⟩ := rfl
  have h3 : run0 table (9*n) ⟨1, bits "111101111011110111101111011110111101111011110111101111011110111101111011110111101111" ++ rep (bits "01111") n ++ bits "1111", bits "0111000111001110011100011100011100" ++ rep (bits "011100") n ++ bits "111111"⟩ = some ⟨1, bits "1111011110111101111011110111101111011110111101111011110111101111011110111101111011111111", rep (bits "11100") n ++ bits "0111000111001110011100011100011100" ++ rep (bits "011100") n ++ bits "111111"⟩ := by
    have hp := sweepL table 1 (bits "111101111011110111101111011110111101111011110111101111011110111101111011110111101111") (bits "") (bits "01111") (bits "11100") 9 (by intro L R; rfl) n (bits "1111") (bits "0111000111001110011100011100011100" ++ rep (bits "011100") n ++ bits "111111")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h4 : run0 table 235 ⟨1, bits "1111011110111101111011110111101111011110111101111011110111101111011110111101111011111111", rep (bits "11100") n ++ bits "0111000111001110011100011100011100" ++ rep (bits "011100") n ++ bits "111111"⟩ = some ⟨1, bits "0111111", bits "1110011100111001110011100111001110011100111001110011100111001110011100111001110011100" ++ rep (bits "11100") n ++ bits "0111000111001110011100011100011100" ++ rep (bits "011100") n ++ bits "111111"⟩ := rfl
  have h5 : run0 table (11*n) ⟨1, bits "0111111", bits "1110011100111001110011100111001110011100111001110011100111001110011100111001110011100" ++ rep (bits "11100") n ++ bits "0111000111001110011100011100011100" ++ rep (bits "011100") n ++ bits "111111"⟩ = some ⟨1, bits "011" ++ rep (bits "01111") n ++ bits "1111", bits "11100111001110011100111001110011100111001110011100111001110011100111001110011100111000111000111001110011100011100011100" ++ rep (bits "011100") n ++ bits "111111"⟩ := by
    have hp := sweepR table 1 (bits "011") (bits "1110011100111001110011100111001110011100111001110011100111001110011100111001110011100") (bits "11100") (bits "01111") 11 (by intro L R; rfl) n (bits "1111") (bits "0111000111001110011100011100011100" ++ rep (bits "011100") n ++ bits "111111")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h6 : run0 table 226 ⟨1, bits "011" ++ rep (bits "01111") n ++ bits "1111", bits "11100111001110011100111001110011100111001110011100111001110011100111001110011100111000111000111001110011100011100011100" ++ rep (bits "011100") n ++ bits "111111"⟩ = some ⟨1, bits "011011110111110111110111101111011110111101111011110111101111011110111101111011110111101111011110111101111" ++ rep (bits "01111") n ++ bits "1111", bits "11100011100011100" ++ rep (bits "011100") n ++ bits "111111"⟩ := rfl
  have h7 : run0 table (14*n) ⟨1, bits "011011110111110111110111101111011110111101111011110111101111011110111101111011110111101111011110111101111" ++ rep (bits "01111") n ++ bits "1111", bits "11100011100011100" ++ rep (bits "011100") n ++ bits "111111"⟩ = some ⟨1, bits "011" ++ rep (bits "101111") n ++ bits "011110111110111110111101111011110111101111011110111101111011110111101111011110111101111011110111101111" ++ rep (bits "01111") n ++ bits "1111", bits "11100011100011100111111"⟩ := by
    have hp := sweepR table 1 (bits "011") (bits "11100011100011100") (bits "011100") (bits "101111") 14 (by intro L R; rfl) n (bits "011110111110111110111101111011110111101111011110111101111011110111101111011110111101111011110111101111" ++ rep (bits "01111") n ++ bits "1111") (bits "111111")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h8 : run0 table 43 ⟨1, bits "011" ++ rep (bits "101111") n ++ bits "011110111110111110111101111011110111101111011110111101111011110111101111011110111101111011110111101111" ++ rep (bits "01111") n ++ bits "1111", bits "11100011100011100111111"⟩ = some ⟨5, bits "101011101111101111101111" ++ rep (bits "101111") n ++ bits "011110111110111110111101111011110111101111011110111101111011110111101111011110111101111011110111101111" ++ rep (bits "01111") n ++ bits "1111", bits "11"⟩ := rfl
  have H := h0
  have H := join0 H h1
  have H := join0 H h2
  have H := join0 H h3
  have H := join0 H h4
  have H := join0 H h5
  have H := join0 H h6
  have H := join0 H h7
  have H := join0 H h8
  rw [show 49+10*n+58+9*n+235+11*n+226+14*n+43 = 44*n+611 by omega] at H
  have hlast : (⟨5, bits "101011101111101111101111" ++ rep (bits "101111") n ++ bits "011110111110111110111101111011110111101111011110111101111011110111101111011110111101111011110111101111" ++ rep (bits "01111") n ++ bits "1111", bits "11"⟩ : Z0) = ⟨5, bits "101011101111101111101111" ++ rep (bits "101111") n ++ bits "011110111110111110111101111011110111101111011110111101111011110111101111011110111101111011110111101111" ++ rep (bits "01111") n ++ bits "1111", bits "11"⟩ := by
    congr 1
  rw [hlast] at H
  simp only [family,rep,List.append_assoc,List.nil_append,List.append_nil] at H ⊢
  exact H

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 6123 (fun n => 44*n+611) (entry) (by intro; omega) (growth) m hm
#print axioms entry
#print axioms growth
#print axioms never
end M182

namespace M187
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,true => some (some ⟨true,true,0⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | 5,true => some (some ⟨true,false,0⟩)
  | _,_ => none

def family (n : Nat) : Z0 := ⟨1, bits "11", bits "011101110" ++ rep (bits "001110111110") n ++ bits "11111011111011111000111011"⟩
theorem entry : run0 table 890 ⟨0,[],[]⟩ = some (family 0) := by decide

theorem growth (n : Nat) : run0 table (220*n+750) (family n) = some (family (n+1)) := by
  have h0 : run0 table 32 ⟨1, bits "11", bits "011101110" ++ rep (bits "001110111110") n ++ bits "11111011111011111000111011"⟩ = some ⟨0, bits "11010111", bits "01110" ++ rep (bits "001110111110") n ++ bits "11111011111011111000111011"⟩ := rfl
  have h1 : run0 table (48*n) ⟨0, bits "11010111", bits "01110" ++ rep (bits "001110111110") n ++ bits "11111011111011111000111011"⟩ = some ⟨0, bits "1101" ++ rep (bits "111101010111") n ++ bits "0111", bits "0111011111011111011111000111011"⟩ := by
    have hp := sweepR table 0 (bits "1101") (bits "01110") (bits "001110111110") (bits "111101010111") 48 (by intro L R; rfl) n (bits "0111") (bits "11111011111011111000111011")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h2 : run0 table 281 ⟨0, bits "1101" ++ rep (bits "111101010111") n ++ bits "0111", bits "0111011111011111011111000111011"⟩ = some ⟨1, bits "1110111110111" ++ rep (bits "111101010111") n ++ bits "0111", bits "00111000111000111011111011"⟩ := rfl
  have h3 : run0 table (62*n) ⟨1, bits "1110111110111" ++ rep (bits "111101010111") n ++ bits "0111", bits "00111000111000111011111011"⟩ = some ⟨1, bits "11101111101110111", rep (bits "111110001110") n ++ bits "00111000111000111011111011"⟩ := by
    have hp := sweepL table 1 (bits "1110111110111") (bits "") (bits "111101010111") (bits "111110001110") 62 (by intro L R; rfl) n (bits "0111") (bits "00111000111000111011111011")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h4 : run0 table 59 ⟨1, bits "11101111101110111", rep (bits "111110001110") n ++ bits "00111000111000111011111011"⟩ = some ⟨0, bits "11010111", bits "01110001110" ++ rep (bits "111110001110") n ++ bits "00111000111000111011111011"⟩ := rfl
  have h5 : run0 table (48*n) ⟨0, bits "11010111", bits "01110001110" ++ rep (bits "111110001110") n ++ bits "00111000111000111011111011"⟩ = some ⟨0, bits "1101" ++ rep (bits "111101010111") n ++ bits "0111", bits "0111000111000111000111000111011111011"⟩ := by
    have hp := sweepR table 0 (bits "1101") (bits "01110001110") (bits "111110001110") (bits "111101010111") 48 (by intro L R; rfl) n (bits "0111") (bits "00111000111000111011111011")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h6 : run0 table 299 ⟨0, bits "1101" ++ rep (bits "111101010111") n ++ bits "0111", bits "0111000111000111000111000111011111011"⟩ = some ⟨1, bits "1110111111101010111" ++ rep (bits "111101010111") n ++ bits "0111", bits "11111011111011111000111011"⟩ := rfl
  have h7 : run0 table (62*n) ⟨1, bits "1110111111101010111" ++ rep (bits "111101010111") n ++ bits "0111", bits "11111011111011111000111011"⟩ = some ⟨1, bits "11101111111010101110111", rep (bits "001110111110") n ++ bits "11111011111011111000111011"⟩ := by
    have hp := sweepL table 1 (bits "1110111111101010111") (bits "") (bits "111101010111") (bits "001110111110") 62 (by intro L R; rfl) n (bits "0111") (bits "11111011111011111000111011")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h8 : run0 table 79 ⟨1, bits "11101111111010101110111", rep (bits "001110111110") n ++ bits "11111011111011111000111011"⟩ = some ⟨1, bits "11", bits "011101110001110111110" ++ rep (bits "001110111110") n ++ bits "11111011111011111000111011"⟩ := rfl
  have H := h0
  have H := join0 H h1
  have H := join0 H h2
  have H := join0 H h3
  have H := join0 H h4
  have H := join0 H h5
  have H := join0 H h6
  have H := join0 H h7
  have H := join0 H h8
  rw [show 32+48*n+281+62*n+59+48*n+299+62*n+79 = 220*n+750 by omega] at H
  have hlast : (⟨1, bits "11", bits "011101110001110111110" ++ rep (bits "001110111110") n ++ bits "11111011111011111000111011"⟩ : Z0) = ⟨1, bits "11", bits "011101110001110111110" ++ rep (bits "001110111110") n ++ bits "11111011111011111000111011"⟩ := by
    congr 1
  rw [hlast] at H
  simp only [family,rep,List.append_assoc,List.nil_append,List.append_nil] at H ⊢
  exact H

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 890 (fun n => 220*n+750) (entry) (by intro; omega) (growth) m hm
#print axioms entry
#print axioms growth
#print axioms never
end M187

namespace M203
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,false => some (some ⟨false,false,5⟩)
  | 4,true => some (some ⟨true,true,0⟩)
  | 5,true => some (some ⟨false,true,2⟩)
  | _,_ => none

def family (n : Nat) : Z0 := ⟨1, bits "01", bits "0111111000001110000" ++ rep (bits "00011100001110111000011101110000") n ++ bits "11100111"⟩
theorem entry : run0 table 396 ⟨0,[],[]⟩ = some (family 0) := by decide

theorem growth (n : Nat) : run0 table (1080*n+1386) (family n) = some (family (n+1)) := by
  have h0 : run0 table 36 ⟨1, bits "01", bits "0111111000001110000" ++ rep (bits "00011100001110111000011101110000") n ++ bits "11100111"⟩ = some ⟨2, bits "11", bits "110111000011101110000" ++ rep (bits "00011100001110111000011101110000") n ++ bits "11100111"⟩ := rfl
  have h1 : run0 table (108*n) ⟨2, bits "11", bits "110111000011101110000" ++ rep (bits "00011100001110111000011101110000") n ++ bits "11100111"⟩ = some ⟨2, bits "11" ++ rep (bits "11110110101111111011111110110101") n, bits "11011100001110111000011100111"⟩ := by
    have hp := sweepR table 2 (bits "11") (bits "110111000011101110000") (bits "00011100001110111000011101110000") (bits "11110110101111111011111110110101") 108 (by intro L R; rfl) n ([]) (bits "11100111")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h2 : run0 table 119 ⟨2, bits "11" ++ rep (bits "11110110101111111011111110110101") n, bits "11011100001110111000011100111"⟩ = some ⟨1, bits "111111011111110110101" ++ rep (bits "11110110101111111011111110110101") n, bits "111111001111"⟩ := rfl
  have h3 : run0 table (108*n) ⟨1, bits "111111011111110110101" ++ rep (bits "11110110101111111011111110110101") n, bits "111111001111"⟩ = some ⟨1, bits "111111011111110110101", rep (bits "00011100001110111000011101110000") n ++ bits "111111001111"⟩ := by
    have hp := sweepL table 1 (bits "111111011111110110101") (bits "") (bits "11110110101111111011111110110101") (bits "00011100001110111000011101110000") 108 (by intro L R; rfl) n ([]) (bits "111111001111")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h4 : run0 table 67 ⟨1, bits "111111011111110110101", rep (bits "00011100001110111000011101110000") n ++ bits "111111001111"⟩ = some ⟨2, bits "11", bits "110111000011101110000" ++ rep (bits "00011100001110111000011101110000") n ++ bits "111111001111"⟩ := rfl
  have h5 : run0 table (108*n) ⟨2, bits "11", bits "110111000011101110000" ++ rep (bits "00011100001110111000011101110000") n ++ bits "111111001111"⟩ = some ⟨2, bits "11" ++ rep (bits "11110110101111111011111110110101") n, bits "110111000011101110000111111001111"⟩ := by
    have hp := sweepR table 2 (bits "11") (bits "110111000011101110000") (bits "00011100001110111000011101110000") (bits "11110110101111111011111110110101") 108 (by intro L R; rfl) n ([]) (bits "111111001111")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h6 : run0 table 177 ⟨2, bits "11" ++ rep (bits "11110110101111111011111110110101") n, bits "110111000011101110000111111001111"⟩ = some ⟨1, bits "1111110111111111011111110110101" ++ rep (bits "11110110101111111011111110110101") n, bits "0111001111"⟩ := rfl
  have h7 : run0 table (108*n) ⟨1, bits "1111110111111111011111110110101" ++ rep (bits "11110110101111111011111110110101") n, bits "0111001111"⟩ = some ⟨1, bits "1111110111111111011111110110101", rep (bits "11101110000111011100000001110000") n ++ bits "0111001111"⟩ := by
    have hp := sweepL table 1 (bits "1111110111111111011111110110101") (bits "") (bits "11110110101111111011111110110101") (bits "11101110000111011100000001110000") 108 (by intro L R; rfl) n ([]) (bits "0111001111")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h8 : run0 table 81 ⟨1, bits "1111110111111111011111110110101", rep (bits "11101110000111011100000001110000") n ++ bits "0111001111"⟩ = some ⟨2, bits "11", bits "1101110000111011100000001110000" ++ rep (bits "11101110000111011100000001110000") n ++ bits "0111001111"⟩ := rfl
  have h9 : run0 table (108*n) ⟨2, bits "11", bits "1101110000111011100000001110000" ++ rep (bits "11101110000111011100000001110000") n ++ bits "0111001111"⟩ = some ⟨2, bits "11" ++ rep (bits "11110110101111111011111110110101") n, bits "11011100001110111000000011100000111001111"⟩ := by
    have hp := sweepR table 2 (bits "11") (bits "1101110000111011100000001110000") (bits "11101110000111011100000001110000") (bits "11110110101111111011111110110101") 108 (by intro L R; rfl) n ([]) (bits "0111001111")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h10 : run0 table 138 ⟨2, bits "11" ++ rep (bits "11110110101111111011111110110101") n, bits "11011100001110111000000011100000111001111"⟩ = some ⟨1, bits "111111011111110110101111111011111110110101" ++ rep (bits "11110110101111111011111110110101") n, bits "00111"⟩ := rfl
  have h11 : run0 table (108*n) ⟨1, bits "111111011111110110101111111011111110110101" ++ rep (bits "11110110101111111011111110110101") n, bits "00111"⟩ = some ⟨1, bits "111111011111110110101111111011111110110101", rep (bits "11101110000000111000011101110000") n ++ bits "00111"⟩ := by
    have hp := sweepL table 1 (bits "111111011111110110101111111011111110110101") (bits "") (bits "11110110101111111011111110110101") (bits "11101110000000111000011101110000") 108 (by intro L R; rfl) n ([]) (bits "00111")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h12 : run0 table 128 ⟨1, bits "111111011111110110101111111011111110110101", rep (bits "11101110000000111000011101110000") n ++ bits "00111"⟩ = some ⟨2, bits "11", bits "110111000011101110000000111000011101110000" ++ rep (bits "11101110000000111000011101110000") n ++ bits "00111"⟩ := rfl
  have h13 : run0 table (108*n) ⟨2, bits "11", bits "110111000011101110000000111000011101110000" ++ rep (bits "11101110000000111000011101110000") n ++ bits "00111"⟩ = some ⟨2, bits "11" ++ rep (bits "11110110101111111011111110110101") n, bits "11011100001110111000000011100001110111000000111"⟩ := by
    have hp := sweepR table 2 (bits "11") (bits "110111000011101110000000111000011101110000") (bits "11101110000000111000011101110000") (bits "11110110101111111011111110110101") 108 (by intro L R; rfl) n ([]) (bits "00111")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h14 : run0 table 190 ⟨2, bits "11" ++ rep (bits "11110110101111111011111110110101") n, bits "11011100001110111000000011100001110111000000111"⟩ = some ⟨1, bits "111111011111110110101111111011111110110101" ++ rep (bits "11110110101111111011111110110101") n, bits "01110000111"⟩ := rfl
  have h15 : run0 table (108*n) ⟨1, bits "111111011111110110101111111011111110110101" ++ rep (bits "11110110101111111011111110110101") n, bits "01110000111"⟩ = some ⟨1, bits "111111011111110110101111111011111110110101", rep (bits "11101110000000111000011101110000") n ++ bits "01110000111"⟩ := by
    have hp := sweepL table 1 (bits "111111011111110110101111111011111110110101") (bits "") (bits "11110110101111111011111110110101") (bits "11101110000000111000011101110000") 108 (by intro L R; rfl) n ([]) (bits "01110000111")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h16 : run0 table 128 ⟨1, bits "111111011111110110101111111011111110110101", rep (bits "11101110000000111000011101110000") n ++ bits "01110000111"⟩ = some ⟨2, bits "11", bits "110111000011101110000000111000011101110000" ++ rep (bits "11101110000000111000011101110000") n ++ bits "01110000111"⟩ := rfl
  have h17 : run0 table (108*n) ⟨2, bits "11", bits "110111000011101110000000111000011101110000" ++ rep (bits "11101110000000111000011101110000") n ++ bits "01110000111"⟩ = some ⟨2, bits "11" ++ rep (bits "11110110101111111011111110110101") n, bits "11011100001110111000000011100001110111000001110000111"⟩ := by
    have hp := sweepR table 2 (bits "11") (bits "110111000011101110000000111000011101110000") (bits "11101110000000111000011101110000") (bits "11110110101111111011111110110101") 108 (by intro L R; rfl) n ([]) (bits "01110000111")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h18 : run0 table 183 ⟨2, bits "11" ++ rep (bits "11110110101111111011111110110101") n, bits "11011100001110111000000011100001110111000001110000111"⟩ = some ⟨1, bits "11111101111111011010111110110101111111011111110110101" ++ rep (bits "11110110101111111011111110110101") n, bits "11100111"⟩ := rfl
  have h19 : run0 table (108*n) ⟨1, bits "11111101111111011010111110110101111111011111110110101" ++ rep (bits "11110110101111111011111110110101") n, bits "11100111"⟩ = some ⟨1, bits "11111101111111011010111110110101111111011111110110101", rep (bits "00011100001110111000011101110000") n ++ bits "11100111"⟩ := by
    have hp := sweepL table 1 (bits "11111101111111011010111110110101111111011111110110101") (bits "") (bits "11110110101111111011111110110101") (bits "00011100001110111000011101110000") 108 (by intro L R; rfl) n ([]) (bits "11100111")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h20 : run0 table 139 ⟨1, bits "11111101111111011010111110110101111111011111110110101", rep (bits "00011100001110111000011101110000") n ++ bits "11100111"⟩ = some ⟨1, bits "01", bits "011111100000111000000011100001110111000011101110000" ++ rep (bits "00011100001110111000011101110000") n ++ bits "11100111"⟩ := rfl
  have H := h0
  have H := join0 H h1
  have H := join0 H h2
  have H := join0 H h3
  have H := join0 H h4
  have H := join0 H h5
  have H := join0 H h6
  have H := join0 H h7
  have H := join0 H h8
  have H := join0 H h9
  have H := join0 H h10
  have H := join0 H h11
  have H := join0 H h12
  have H := join0 H h13
  have H := join0 H h14
  have H := join0 H h15
  have H := join0 H h16
  have H := join0 H h17
  have H := join0 H h18
  have H := join0 H h19
  have H := join0 H h20
  rw [show 36+108*n+119+108*n+67+108*n+177+108*n+81+108*n+138+108*n+128+108*n+190+108*n+128+108*n+183+108*n+139 = 1080*n+1386 by omega] at H
  have hlast : (⟨1, bits "01", bits "011111100000111000000011100001110111000011101110000" ++ rep (bits "00011100001110111000011101110000") n ++ bits "11100111"⟩ : Z0) = ⟨1, bits "01", bits "011111100000111000000011100001110111000011101110000" ++ rep (bits "00011100001110111000011101110000") n ++ bits "11100111"⟩ := by
    congr 1
  rw [hlast] at H
  simp only [family,rep,List.append_assoc,List.nil_append,List.append_nil] at H ⊢
  exact H

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 396 (fun n => 1080*n+1386) (entry) (by intro; omega) (growth) m hm
#print axioms entry
#print axioms growth
#print axioms never
end M203

namespace M204
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,false => some (some ⟨false,false,5⟩)
  | 4,true => some (some ⟨true,true,0⟩)
  | 5,true => some (some ⟨true,false,2⟩)
  | _,_ => none

def family (n : Nat) : Z0 := ⟨0, bits "01111101111" ++ rep (bits "011111101111") n ++ bits "100111" ++ rep (bits "1111") n, []⟩
theorem entry : run0 table 331 ⟨0,[],[]⟩ = some (family 0) := by decide

theorem growth (n : Nat) : run0 table (224*n+330) (family n) = some (family (n+1)) := by
  have h0 : run0 table 3 ⟨0, bits "01111101111" ++ rep (bits "011111101111") n ++ bits "100111" ++ rep (bits "1111") n, []⟩ = some ⟨3, bits "00111111101111" ++ rep (bits "011111101111") n ++ bits "100111" ++ rep (bits "1111") n, []⟩ := rfl
  have h1 : run0 table (20*n) ⟨3, bits "00111111101111" ++ rep (bits "011111101111") n ++ bits "100111" ++ rep (bits "1111") n, []⟩ = some ⟨3, bits "00111111101111100111" ++ rep (bits "1111") n, rep (bits "001110000111") n⟩ := by
    have hp := sweepL table 3 (bits "00111111101111") (bits "") (bits "011111101111") (bits "001110000111") 20 (by intro L R; rfl) n (bits "100111" ++ rep (bits "1111") n) ([])
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h2 : run0 table 36 ⟨3, bits "00111111101111100111" ++ rep (bits "1111") n, rep (bits "001110000111") n⟩ = some ⟨1, bits "0111001111" ++ rep (bits "1111") n, bits "1110000111" ++ rep (bits "001110000111") n⟩ := rfl
  have h3 : run0 table (36*n) ⟨1, bits "0111001111" ++ rep (bits "1111") n, bits "1110000111" ++ rep (bits "001110000111") n⟩ = some ⟨1, bits "011" ++ rep (bits "011111101111") n ++ bits "1001111" ++ rep (bits "1111") n, bits "1110000111"⟩ := by
    have hp := sweepR table 1 (bits "011") (bits "1110000111") (bits "001110000111") (bits "011111101111") 36 (by intro L R; rfl) n (bits "1001111" ++ rep (bits "1111") n) ([])
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h4 : run0 table 41 ⟨1, bits "011" ++ rep (bits "011111101111") n ++ bits "1001111" ++ rep (bits "1111") n, bits "1110000111"⟩ = some ⟨1, bits "11011111101111" ++ rep (bits "011111101111") n ++ bits "1001111" ++ rep (bits "1111") n, bits "111"⟩ := rfl
  have h5 : run0 table (20*n) ⟨1, bits "11011111101111" ++ rep (bits "011111101111") n ++ bits "1001111" ++ rep (bits "1111") n, bits "111"⟩ = some ⟨1, bits "110111111011111001111" ++ rep (bits "1111") n, rep (bits "001110000111") n ++ bits "111"⟩ := by
    have hp := sweepL table 1 (bits "11011111101111") (bits "") (bits "011111101111") (bits "001110000111") 20 (by intro L R; rfl) n (bits "1001111" ++ rep (bits "1111") n) (bits "111")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h6 : run0 table 40 ⟨1, bits "110111111011111001111" ++ rep (bits "1111") n, rep (bits "001110000111") n ++ bits "111"⟩ = some ⟨1, bits "01110011111" ++ rep (bits "1111") n, bits "1110000111" ++ rep (bits "001110000111") n ++ bits "111"⟩ := rfl
  have h7 : run0 table (36*n) ⟨1, bits "01110011111" ++ rep (bits "1111") n, bits "1110000111" ++ rep (bits "001110000111") n ++ bits "111"⟩ = some ⟨1, bits "011" ++ rep (bits "011111101111") n ++ bits "10011111" ++ rep (bits "1111") n, bits "1110000111111"⟩ := by
    have hp := sweepR table 1 (bits "011") (bits "1110000111") (bits "001110000111") (bits "011111101111") 36 (by intro L R; rfl) n (bits "10011111" ++ rep (bits "1111") n) (bits "111")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h8 : run0 table 46 ⟨1, bits "011" ++ rep (bits "011111101111") n ++ bits "10011111" ++ rep (bits "1111") n, bits "1110000111111"⟩ = some ⟨1, bits "11111101111" ++ rep (bits "011111101111") n ++ bits "10011111" ++ rep (bits "1111") n, bits "000000111"⟩ := rfl
  have h9 : run0 table (20*n) ⟨1, bits "11111101111" ++ rep (bits "011111101111") n ++ bits "10011111" ++ rep (bits "1111") n, bits "000000111"⟩ = some ⟨1, bits "1111110111110011111" ++ rep (bits "1111") n, rep (bits "111001110000") n ++ bits "000000111"⟩ := by
    have hp := sweepL table 1 (bits "11111101111") (bits "") (bits "011111101111") (bits "111001110000") 20 (by intro L R; rfl) n (bits "10011111" ++ rep (bits "1111") n) (bits "000000111")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h10 : run0 table 33 ⟨1, bits "1111110111110011111" ++ rep (bits "1111") n, rep (bits "111001110000") n ++ bits "000000111"⟩ = some ⟨1, bits "011100111111" ++ rep (bits "1111") n, bits "1110000" ++ rep (bits "111001110000") n ++ bits "000000111"⟩ := rfl
  have h11 : run0 table (36*n) ⟨1, bits "011100111111" ++ rep (bits "1111") n, bits "1110000" ++ rep (bits "111001110000") n ++ bits "000000111"⟩ = some ⟨1, bits "011" ++ rep (bits "011111101111") n ++ bits "100111111" ++ rep (bits "1111") n, bits "1110000000000111"⟩ := by
    have hp := sweepR table 1 (bits "011") (bits "1110000") (bits "111001110000") (bits "011111101111") 36 (by intro L R; rfl) n (bits "100111111" ++ rep (bits "1111") n) (bits "000000111")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h12 : run0 table 29 ⟨1, bits "011" ++ rep (bits "011111101111") n ++ bits "100111111" ++ rep (bits "1111") n, bits "1110000000000111"⟩ = some ⟨1, bits "011111101111" ++ rep (bits "011111101111") n ++ bits "100111111" ++ rep (bits "1111") n, bits "0000111"⟩ := rfl
  have h13 : run0 table (20*n) ⟨1, bits "011111101111" ++ rep (bits "011111101111") n ++ bits "100111111" ++ rep (bits "1111") n, bits "0000111"⟩ = some ⟨1, bits "011111101111100111111" ++ rep (bits "1111") n, bits "0000111" ++ rep (bits "000011100111") n⟩ := by
    have hp := sweepL table 1 (bits "011111101111") (bits "0000111") (bits "011111101111") (bits "000011100111") 20 (by intro L R; rfl) n (bits "100111111" ++ rep (bits "1111") n) ([])
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h14 : run0 table 38 ⟨1, bits "011111101111100111111" ++ rep (bits "1111") n, bits "0000111" ++ rep (bits "000011100111") n⟩ = some ⟨1, bits "0111001111111" ++ rep (bits "1111") n, bits "111000011100111" ++ rep (bits "000011100111") n⟩ := rfl
  have h15 : run0 table (36*n) ⟨1, bits "0111001111111" ++ rep (bits "1111") n, bits "111000011100111" ++ rep (bits "000011100111") n⟩ = some ⟨1, bits "011" ++ rep (bits "011111101111") n ++ bits "1001111111" ++ rep (bits "1111") n, bits "111000011100111"⟩ := by
    have hp := sweepR table 1 (bits "011") (bits "111000011100111") (bits "000011100111") (bits "011111101111") 36 (by intro L R; rfl) n (bits "1001111111" ++ rep (bits "1111") n) ([])
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h16 : run0 table 64 ⟨1, bits "011" ++ rep (bits "011111101111") n ++ bits "1001111111" ++ rep (bits "1111") n, bits "111000011100111"⟩ = some ⟨0, bits "01111101111011111101111" ++ rep (bits "011111101111") n ++ bits "1001111111" ++ rep (bits "1111") n, []⟩ := rfl
  have H := h0
  have H := join0 H h1
  have H := join0 H h2
  have H := join0 H h3
  have H := join0 H h4
  have H := join0 H h5
  have H := join0 H h6
  have H := join0 H h7
  have H := join0 H h8
  have H := join0 H h9
  have H := join0 H h10
  have H := join0 H h11
  have H := join0 H h12
  have H := join0 H h13
  have H := join0 H h14
  have H := join0 H h15
  have H := join0 H h16
  rw [show 3+20*n+36+36*n+41+20*n+40+36*n+46+20*n+33+36*n+29+20*n+38+36*n+64 = 224*n+330 by omega] at H
  have hlast : (⟨0, bits "01111101111011111101111" ++ rep (bits "011111101111") n ++ bits "1001111111" ++ rep (bits "1111") n, []⟩ : Z0) = ⟨0, bits "01111101111011111101111" ++ rep (bits "011111101111") n ++ bits "1001111111" ++ rep (bits "1111") n, []⟩ := by
    congr 1
  rw [hlast] at H
  simp only [family,rep,List.append_assoc,List.nil_append,List.append_nil] at H ⊢
  exact H

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 331 (fun n => 224*n+330) (entry) (by intro; omega) (growth) m hm
#print axioms entry
#print axioms growth
#print axioms never
end M204

namespace M208
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,true => some (some ⟨true,true,0⟩)
  | 5,false => some (some ⟨false,false,4⟩)
  | 5,true => some (some ⟨true,false,5⟩)
  | _,_ => none

def family (n : Nat) : Z0 := ⟨1, bits "11", bits "111001110011100111" ++ rep (bits "001110011100111") n ++ bits "111"⟩
theorem entry : run0 table 216 ⟨0,[],[]⟩ = some (family 0) := by decide

theorem growth (n : Nat) : run0 table (144*n+391) (family n) = some (family (n+1)) := by
  have h0 : run0 table 45 ⟨1, bits "11", bits "111001110011100111" ++ rep (bits "001110011100111") n ++ bits "111"⟩ = some ⟨1, bits "01", bits "11100111001110011100111" ++ rep (bits "001110011100111") n ++ bits "111"⟩ := rfl
  have h1 : run0 table (21*n) ⟨1, bits "01", bits "11100111001110011100111" ++ rep (bits "001110011100111") n ++ bits "111"⟩ = some ⟨1, bits "01" ++ rep (bits "110111101111011") n, bits "11100111001110011100111111"⟩ := by
    have hp := sweepR table 1 (bits "01") (bits "11100111001110011100111") (bits "001110011100111") (bits "110111101111011") 21 (by intro L R; rfl) n ([]) (bits "111")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h2 : run0 table 40 ⟨1, bits "01" ++ rep (bits "110111101111011") n, bits "11100111001110011100111111"⟩ = some ⟨1, bits "1111011110111101111011" ++ rep (bits "110111101111011") n, bits "001111"⟩ := rfl
  have h3 : run0 table (27*n) ⟨1, bits "1111011110111101111011" ++ rep (bits "110111101111011") n, bits "001111"⟩ = some ⟨1, bits "1111011110111101111011", rep (bits "111001110011100") n ++ bits "001111"⟩ := by
    have hp := sweepL table 1 (bits "1111011110111101111011") (bits "") (bits "110111101111011") (bits "111001110011100") 27 (by intro L R; rfl) n ([]) (bits "001111")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h4 : run0 table 81 ⟨1, bits "1111011110111101111011", rep (bits "111001110011100") n ++ bits "001111"⟩ = some ⟨1, bits "01", bits "1110011100111001110011100" ++ rep (bits "111001110011100") n ++ bits "001111"⟩ := rfl
  have h5 : run0 table (21*n) ⟨1, bits "01", bits "1110011100111001110011100" ++ rep (bits "111001110011100") n ++ bits "001111"⟩ = some ⟨1, bits "01" ++ rep (bits "110111101111011") n, bits "1110011100111001110011100001111"⟩ := by
    have hp := sweepR table 1 (bits "01") (bits "1110011100111001110011100") (bits "111001110011100") (bits "110111101111011") 21 (by intro L R; rfl) n ([]) (bits "001111")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h6 : run0 table 40 ⟨1, bits "01" ++ rep (bits "110111101111011") n, bits "1110011100111001110011100001111"⟩ = some ⟨1, bits "11101111011110111101111011" ++ rep (bits "110111101111011") n, bits "1111111"⟩ := rfl
  have h7 : run0 table (27*n) ⟨1, bits "11101111011110111101111011" ++ rep (bits "110111101111011") n, bits "1111111"⟩ = some ⟨1, bits "11101111011110111101111011", rep (bits "011100111001110") n ++ bits "1111111"⟩ := by
    have hp := sweepL table 1 (bits "11101111011110111101111011") (bits "") (bits "110111101111011") (bits "011100111001110") 27 (by intro L R; rfl) n ([]) (bits "1111111")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h8 : run0 table 89 ⟨1, bits "11101111011110111101111011", rep (bits "011100111001110") n ++ bits "1111111"⟩ = some ⟨1, bits "01", bits "11100111001110011100111001110" ++ rep (bits "011100111001110") n ++ bits "1111111"⟩ := rfl
  have h9 : run0 table (21*n) ⟨1, bits "01", bits "11100111001110011100111001110" ++ rep (bits "011100111001110") n ++ bits "1111111"⟩ = some ⟨1, bits "01" ++ rep (bits "110111101111011") n, bits "111001110011100111001110011101111111"⟩ := by
    have hp := sweepR table 1 (bits "01") (bits "11100111001110011100111001110") (bits "011100111001110") (bits "110111101111011") 21 (by intro L R; rfl) n ([]) (bits "1111111")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h10 : run0 table 42 ⟨1, bits "01" ++ rep (bits "110111101111011") n, bits "111001110011100111001110011101111111"⟩ = some ⟨1, bits "11110111101111011110111101111011" ++ rep (bits "110111101111011") n, bits "111111"⟩ := rfl
  have h11 : run0 table (27*n) ⟨1, bits "11110111101111011110111101111011" ++ rep (bits "110111101111011") n, bits "111111"⟩ = some ⟨1, bits "11110111101111011110111101111011", bits "111" ++ rep (bits "001110011100111") n ++ bits "111"⟩ := by
    have hp := sweepL table 1 (bits "11110111101111011110111101111011") (bits "111") (bits "110111101111011") (bits "001110011100111") 27 (by intro L R; rfl) n ([]) (bits "111")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h12 : run0 table 54 ⟨1, bits "11110111101111011110111101111011", bits "111" ++ rep (bits "001110011100111") n ++ bits "111"⟩ = some ⟨1, bits "11", bits "111001110011100111001110011100111" ++ rep (bits "001110011100111") n ++ bits "111"⟩ := rfl
  have H := h0
  have H := join0 H h1
  have H := join0 H h2
  have H := join0 H h3
  have H := join0 H h4
  have H := join0 H h5
  have H := join0 H h6
  have H := join0 H h7
  have H := join0 H h8
  have H := join0 H h9
  have H := join0 H h10
  have H := join0 H h11
  have H := join0 H h12
  rw [show 45+21*n+40+27*n+81+21*n+40+27*n+89+21*n+42+27*n+54 = 144*n+391 by omega] at H
  have hlast : (⟨1, bits "11", bits "111001110011100111001110011100111" ++ rep (bits "001110011100111") n ++ bits "111"⟩ : Z0) = ⟨1, bits "11", bits "111001110011100111001110011100111" ++ rep (bits "001110011100111") n ++ bits "111"⟩ := by
    congr 1
  rw [hlast] at H
  simp only [family,rep,List.append_assoc,List.nil_append,List.append_nil] at H ⊢
  exact H

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 216 (fun n => 144*n+391) (entry) (by intro; omega) (growth) m hm
#print axioms entry
#print axioms growth
#print axioms never
end M208

namespace M210
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,true => some (some ⟨true,true,0⟩)
  | 5,false => some (some ⟨false,true,2⟩)
  | 5,true => some (some ⟨true,false,3⟩)
  | _,_ => none

def family (n : Nat) : Z0 := ⟨5, bits "111011111111101111111" ++ rep (bits "0111111101111111") n ++ bits "1111", bits "11"⟩
theorem entry : run0 table 407 ⟨0,[],[]⟩ = some (family 0) := by decide

theorem growth (n : Nat) : run0 table (240*n+652) (family n) = some (family (n+1)) := by
  have h0 : run0 table 38 ⟨5, bits "111011111111101111111" ++ rep (bits "0111111101111111") n ++ bits "1111", bits "11"⟩ = some ⟨1, bits "111111101111111" ++ rep (bits "0111111101111111") n ++ bits "1111", bits "000000111111"⟩ := rfl
  have h1 : run0 table (24*n) ⟨1, bits "111111101111111" ++ rep (bits "0111111101111111") n ++ bits "1111", bits "000000111111"⟩ = some ⟨1, bits "1111111011111111111", rep (bits "1110000011100000") n ++ bits "000000111111"⟩ := by
    have hp := sweepL table 1 (bits "111111101111111") (bits "") (bits "0111111101111111") (bits "1110000011100000") 24 (by intro L R; rfl) n (bits "1111") (bits "000000111111")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h2 : run0 table 117 ⟨1, bits "1111111011111111111", rep (bits "1110000011100000") n ++ bits "000000111111"⟩ = some ⟨3, bits "1101111111", bits "1110011100000" ++ rep (bits "1110000011100000") n ++ bits "000000111111"⟩ := rfl
  have h3 : run0 table (56*n) ⟨3, bits "1101111111", bits "1110011100000" ++ rep (bits "1110000011100000") n ++ bits "000000111111"⟩ = some ⟨3, bits "110111" ++ rep (bits "0111111101111111") n ++ bits "1111", bits "1110011100000000000111111"⟩ := by
    have hp := sweepR table 3 (bits "110111") (bits "1110011100000") (bits "1110000011100000") (bits "0111111101111111") 56 (by intro L R; rfl) n (bits "1111") (bits "000000111111")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h4 : run0 table 52 ⟨3, bits "110111" ++ rep (bits "0111111101111111") n ++ bits "1111", bits "1110011100000000000111111"⟩ = some ⟨1, bits "110111111101111111" ++ rep (bits "0111111101111111") n ++ bits "1111", bits "1110000111111"⟩ := rfl
  have h5 : run0 table (24*n) ⟨1, bits "110111111101111111" ++ rep (bits "0111111101111111") n ++ bits "1111", bits "1110000111111"⟩ = some ⟨1, bits "1101111111011111111111", rep (bits "0000011100000111") n ++ bits "1110000111111"⟩ := by
    have hp := sweepL table 1 (bits "110111111101111111") (bits "") (bits "0111111101111111") (bits "0000011100000111") 24 (by intro L R; rfl) n (bits "1111") (bits "1110000111111")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h6 : run0 table 124 ⟨1, bits "1101111111011111111111", rep (bits "0000011100000111") n ++ bits "1110000111111"⟩ = some ⟨3, bits "1101111111", bits "1110011100000111" ++ rep (bits "0000011100000111") n ++ bits "1110000111111"⟩ := rfl
  have h7 : run0 table (56*n) ⟨3, bits "1101111111", bits "1110011100000111" ++ rep (bits "0000011100000111") n ++ bits "1110000111111"⟩ = some ⟨3, bits "110111" ++ rep (bits "0111111101111111") n ++ bits "1111", bits "11100111000001111110000111111"⟩ := by
    have hp := sweepR table 3 (bits "110111") (bits "1110011100000111") (bits "0000011100000111") (bits "0111111101111111") 56 (by intro L R; rfl) n (bits "1111") (bits "1110000111111")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h8 : run0 table 76 ⟨3, bits "110111" ++ rep (bits "0111111101111111") n ++ bits "1111", bits "11100111000001111110000111111"⟩ = some ⟨1, bits "11011111110111111101111111" ++ rep (bits "0111111101111111") n ++ bits "1111", bits "111111111"⟩ := rfl
  have h9 : run0 table (24*n) ⟨1, bits "11011111110111111101111111" ++ rep (bits "0111111101111111") n ++ bits "1111", bits "111111111"⟩ = some ⟨1, bits "110111111101111111011111111111", rep (bits "0000011100000111") n ++ bits "111111111"⟩ := by
    have hp := sweepL table 1 (bits "11011111110111111101111111") (bits "") (bits "0111111101111111") (bits "0000011100000111") 24 (by intro L R; rfl) n (bits "1111") (bits "111111111")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h10 : run0 table 136 ⟨1, bits "110111111101111111011111111111", rep (bits "0000011100000111") n ++ bits "111111111"⟩ = some ⟨3, bits "1101111111", bits "111001110000011100000111" ++ rep (bits "0000011100000111") n ++ bits "111111111"⟩ := rfl
  have h11 : run0 table (56*n) ⟨3, bits "1101111111", bits "111001110000011100000111" ++ rep (bits "0000011100000111") n ++ bits "111111111"⟩ = some ⟨3, bits "110111" ++ rep (bits "0111111101111111") n ++ bits "1111", bits "111001110000011100000111111111111"⟩ := by
    have hp := sweepR table 3 (bits "110111") (bits "111001110000011100000111") (bits "0000011100000111") (bits "0111111101111111") 56 (by intro L R; rfl) n (bits "1111") (bits "111111111")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h12 : run0 table 109 ⟨3, bits "110111" ++ rep (bits "0111111101111111") n ++ bits "1111", bits "111001110000011100000111111111111"⟩ = some ⟨5, bits "1110111111111011111110111111101111111" ++ rep (bits "0111111101111111") n ++ bits "1111", bits "11"⟩ := rfl
  have H := h0
  have H := join0 H h1
  have H := join0 H h2
  have H := join0 H h3
  have H := join0 H h4
  have H := join0 H h5
  have H := join0 H h6
  have H := join0 H h7
  have H := join0 H h8
  have H := join0 H h9
  have H := join0 H h10
  have H := join0 H h11
  have H := join0 H h12
  rw [show 38+24*n+117+56*n+52+24*n+124+56*n+76+24*n+136+56*n+109 = 240*n+652 by omega] at H
  have hlast : (⟨5, bits "1110111111111011111110111111101111111" ++ rep (bits "0111111101111111") n ++ bits "1111", bits "11"⟩ : Z0) = ⟨5, bits "1110111111111011111110111111101111111" ++ rep (bits "0111111101111111") n ++ bits "1111", bits "11"⟩ := by
    congr 1
  rw [hlast] at H
  simp only [family,rep,List.append_assoc,List.nil_append,List.append_nil] at H ⊢
  exact H

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 407 (fun n => 240*n+652) (entry) (by intro; omega) (growth) m hm
#print axioms entry
#print axioms growth
#print axioms never
end M210

namespace M213
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,true => some (some ⟨true,true,0⟩)
  | 5,false => some (some ⟨true,false,2⟩)
  | 5,true => some (some ⟨false,false,1⟩)
  | _,_ => none

def family (n : Nat) : Z0 := ⟨1, bits "11", bits "011101110" ++ rep (bits "001110111110") n ++ bits "11111011111011111000111011"⟩
theorem entry : run0 table 918 ⟨0,[],[]⟩ = some (family 0) := by decide

theorem growth (n : Nat) : run0 table (228*n+776) (family n) = some (family (n+1)) := by
  have h0 : run0 table 32 ⟨1, bits "11", bits "011101110" ++ rep (bits "001110111110") n ++ bits "11111011111011111000111011"⟩ = some ⟨2, bits "110111", bits "1101110" ++ rep (bits "001110111110") n ++ bits "11111011111011111000111011"⟩ := rfl
  have h1 : run0 table (52*n) ⟨2, bits "110111", bits "1101110" ++ rep (bits "001110111110") n ++ bits "11111011111011111000111011"⟩ = some ⟨2, bits "11" ++ rep (bits "111101010111") n ++ bits "0111", bits "110111011111011111011111000111011"⟩ := by
    have hp := sweepR table 2 (bits "11") (bits "1101110") (bits "001110111110") (bits "111101010111") 52 (by intro L R; rfl) n (bits "0111") (bits "11111011111011111000111011")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h2 : run0 table 294 ⟨2, bits "11" ++ rep (bits "111101010111") n ++ bits "0111", bits "110111011111011111011111000111011"⟩ = some ⟨1, bits "110111110111" ++ rep (bits "111101010111") n ++ bits "0111", bits "000111000111000111011111011"⟩ := rfl
  have h3 : run0 table (62*n) ⟨1, bits "110111110111" ++ rep (bits "111101010111") n ++ bits "0111", bits "000111000111000111011111011"⟩ = some ⟨1, bits "1101111101110111", bits "0" ++ rep (bits "111110001110") n ++ bits "00111000111000111011111011"⟩ := by
    have hp := sweepL table 1 (bits "110111110111") (bits "0") (bits "111101010111") (bits "111110001110") 62 (by intro L R; rfl) n (bits "0111") (bits "00111000111000111011111011")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h4 : run0 table 58 ⟨1, bits "1101111101110111", bits "0" ++ rep (bits "111110001110") n ++ bits "00111000111000111011111011"⟩ = some ⟨2, bits "110111", bits "1101110001110" ++ rep (bits "111110001110") n ++ bits "00111000111000111011111011"⟩ := rfl
  have h5 : run0 table (52*n) ⟨2, bits "110111", bits "1101110001110" ++ rep (bits "111110001110") n ++ bits "00111000111000111011111011"⟩ = some ⟨2, bits "11" ++ rep (bits "111101010111") n ++ bits "0111", bits "110111000111000111000111000111011111011"⟩ := by
    have hp := sweepR table 2 (bits "11") (bits "1101110001110") (bits "111110001110") (bits "111101010111") 52 (by intro L R; rfl) n (bits "0111") (bits "00111000111000111011111011")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h6 : run0 table 314 ⟨2, bits "11" ++ rep (bits "111101010111") n ++ bits "0111", bits "110111000111000111000111000111011111011"⟩ = some ⟨1, bits "110111111101010111" ++ rep (bits "111101010111") n ++ bits "0111", bits "011111011111011111000111011"⟩ := rfl
  have h7 : run0 table (62*n) ⟨1, bits "110111111101010111" ++ rep (bits "111101010111") n ++ bits "0111", bits "011111011111011111000111011"⟩ = some ⟨1, bits "1101111111010101110111", bits "0" ++ rep (bits "001110111110") n ++ bits "11111011111011111000111011"⟩ := by
    have hp := sweepL table 1 (bits "110111111101010111") (bits "0") (bits "111101010111") (bits "001110111110") 62 (by intro L R; rfl) n (bits "0111") (bits "11111011111011111000111011")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h8 : run0 table 78 ⟨1, bits "1101111111010101110111", bits "0" ++ rep (bits "001110111110") n ++ bits "11111011111011111000111011"⟩ = some ⟨1, bits "11", bits "011101110001110111110" ++ rep (bits "001110111110") n ++ bits "11111011111011111000111011"⟩ := rfl
  have H := h0
  have H := join0 H h1
  have H := join0 H h2
  have H := join0 H h3
  have H := join0 H h4
  have H := join0 H h5
  have H := join0 H h6
  have H := join0 H h7
  have H := join0 H h8
  rw [show 32+52*n+294+62*n+58+52*n+314+62*n+78 = 228*n+776 by omega] at H
  have hlast : (⟨1, bits "11", bits "011101110001110111110" ++ rep (bits "001110111110") n ++ bits "11111011111011111000111011"⟩ : Z0) = ⟨1, bits "11", bits "011101110001110111110" ++ rep (bits "001110111110") n ++ bits "11111011111011111000111011"⟩ := by
    congr 1
  rw [hlast] at H
  simp only [family,rep,List.append_assoc,List.nil_append,List.append_nil] at H ⊢
  exact H

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 918 (fun n => 228*n+776) (entry) (by intro; omega) (growth) m hm
#print axioms entry
#print axioms growth
#print axioms never
end M213

end BB6.Agent38Raw44B10LBInferred
