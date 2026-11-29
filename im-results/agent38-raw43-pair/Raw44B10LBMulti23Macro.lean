import SweepPumping
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
namespace BB6.Agent38Raw44B10LBMulti23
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
namespace M23
inductive Kind where
  | m23
  | m84
  | m161
  | m170
  deriving DecidableEq

def table (v : Kind) : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => match v with
    | .m23 => some (some ⟨false,false,4⟩)
    | .m84 => some (some ⟨false,true,4⟩)
    | .m161 => some (some ⟨false,true,4⟩)
    | .m170 => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,false => match v with
    | .m23 => some (some ⟨true,true,5⟩)
    | .m84 => some (some ⟨true,true,5⟩)
    | .m161 => some (some ⟨true,true,5⟩)
    | .m170 => none
  | 4,true => match v with
    | .m23 => some (some ⟨true,true,4⟩)
    | .m84 => some (some ⟨false,false,4⟩)
    | .m161 => some (some ⟨true,false,4⟩)
    | .m170 => some (some ⟨true,false,5⟩)
  | 5,false => match v with
    | .m23 => none
    | .m84 => some (some ⟨false,true,0⟩)
    | .m161 => none
    | .m170 => some (some ⟨true,true,5⟩)
  | 5,true => match v with
    | .m23 => some (some ⟨false,true,0⟩)
    | .m84 => none
    | .m161 => some (some ⟨false,true,0⟩)
    | .m170 => some (some ⟨false,true,0⟩)
  | _,_ => none

def family (n : Nat) : Z0 := ⟨0, bits "010111110111110" ++ rep (bits "111110") n ++ bits "111101111011110111101111011110111101111011110111101111011110" ++ rep (bits "1111011110") n ++ bits "11111111011", []⟩
theorem entry (v : Kind) : run0 (table v) 2398 ⟨0,[],[]⟩ = some (family 0) := by cases v <;> decide

theorem growth (v : Kind) (n : Nat) : run0 (table v) (104*n+678) (family n) = some (family (n+1)) := by
  have h0 : run0 (table v) 6 ⟨0, bits "010111110111110" ++ rep (bits "111110") n ++ bits "111101111011110111101111011110111101111011110111101111011110" ++ rep (bits "1111011110") n ++ bits "11111111011", []⟩ = some ⟨1, bits "110111110111110" ++ rep (bits "111110") n ++ bits "111101111011110111101111011110111101111011110111101111011110" ++ rep (bits "1111011110") n ++ bits "11111111011", bits "111"⟩ := by cases v <;> rfl
  have h1 : run0 (table v) (10*n) ⟨1, bits "110111110111110" ++ rep (bits "111110") n ++ bits "111101111011110111101111011110111101111011110111101111011110" ++ rep (bits "1111011110") n ++ bits "11111111011", bits "111"⟩ = some ⟨1, bits "110111110111110111101111011110111101111011110111101111011110111101111011110" ++ rep (bits "1111011110") n ++ bits "11111111011", rep (bits "000111") n ++ bits "111"⟩ := by
    have hp := sweepL (table v) 1 (bits "110111110111110") (bits "") (bits "111110") (bits "000111") 10 (by intro L R; cases v <;> rfl) n (bits "111101111011110111101111011110111101111011110111101111011110" ++ rep (bits "1111011110") n ++ bits "11111111011") (bits "111")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h2 : run0 (table v) 18 ⟨1, bits "110111110111110111101111011110111101111011110111101111011110111101111011110" ++ rep (bits "1111011110") n ++ bits "11111111011", rep (bits "000111") n ++ bits "111"⟩ = some ⟨1, bits "11110111101111011110111101111011110111101111011110111101111011110" ++ rep (bits "1111011110") n ++ bits "11111111011", bits "0111000111" ++ rep (bits "000111") n ++ bits "111"⟩ := by cases v <;> rfl
  have h3 : run0 (table v) (18*n) ⟨1, bits "11110111101111011110111101111011110111101111011110111101111011110" ++ rep (bits "1111011110") n ++ bits "11111111011", bits "0111000111" ++ rep (bits "000111") n ++ bits "111"⟩ = some ⟨1, bits "1111011110111101111011110111101111011110111101111011110111101111011111111011", rep (bits "1110011100") n ++ bits "0111000111" ++ rep (bits "000111") n ++ bits "111"⟩ := by
    have hp := sweepL (table v) 1 (bits "11110111101111011110111101111011110111101111011110111101111011110") (bits "") (bits "1111011110") (bits "1110011100") 18 (by intro L R; cases v <;> rfl) n (bits "11111111011") (bits "0111000111" ++ rep (bits "000111") n ++ bits "111")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h4 : run0 (table v) 182 ⟨1, bits "1111011110111101111011110111101111011110111101111011110111101111011111111011", rep (bits "1110011100") n ++ bits "0111000111" ++ rep (bits "000111") n ++ bits "111"⟩ = some ⟨1, bits "0111111011", bits "1110011100111001110011100111001110011100111001110011100111001110011100" ++ rep (bits "1110011100") n ++ bits "0111000111" ++ rep (bits "000111") n ++ bits "111"⟩ := by cases v <;> rfl
  have h5 : run0 (table v) (14*n) ⟨1, bits "0111111011", bits "1110011100111001110011100111001110011100111001110011100111001110011100" ++ rep (bits "1110011100") n ++ bits "0111000111" ++ rep (bits "000111") n ++ bits "111"⟩ = some ⟨1, bits "011" ++ rep (bits "0111101111") n ++ bits "1111011", bits "11100111001110011100111001110011100111001110011100111001110011100111000111000111" ++ rep (bits "000111") n ++ bits "111"⟩ := by
    have hp := sweepR (table v) 1 (bits "011") (bits "1110011100111001110011100111001110011100111001110011100111001110011100") (bits "1110011100") (bits "0111101111") 14 (by intro L R; cases v <;> rfl) n (bits "1111011") (bits "0111000111" ++ rep (bits "000111") n ++ bits "111")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h6 : run0 (table v) 91 ⟨1, bits "011" ++ rep (bits "0111101111") n ++ bits "1111011", bits "11100111001110011100111001110011100111001110011100111001110011100111000111000111" ++ rep (bits "000111") n ++ bits "111"⟩ = some ⟨1, bits "01101111011110111101111011110111101111011110111101111011110111101111" ++ rep (bits "0111101111") n ++ bits "1111011", bits "111000111000111" ++ rep (bits "000111") n ++ bits "111"⟩ := by cases v <;> rfl
  have h7 : run0 (table v) (10*n) ⟨1, bits "01101111011110111101111011110111101111011110111101111011110111101111" ++ rep (bits "0111101111") n ++ bits "1111011", bits "111000111000111" ++ rep (bits "000111") n ++ bits "111"⟩ = some ⟨1, bits "011" ++ rep (bits "101111") n ++ bits "01111011110111101111011110111101111011110111101111011110111101111" ++ rep (bits "0111101111") n ++ bits "1111011", bits "111000111000111111"⟩ := by
    have hp := sweepR (table v) 1 (bits "011") (bits "111000111000111") (bits "000111") (bits "101111") 10 (by intro L R; cases v <;> rfl) n (bits "01111011110111101111011110111101111011110111101111011110111101111" ++ rep (bits "0111101111") n ++ bits "1111011") (bits "111")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h8 : run0 (table v) 32 ⟨1, bits "011" ++ rep (bits "101111") n ++ bits "01111011110111101111011110111101111011110111101111011110111101111" ++ rep (bits "0111101111") n ++ bits "1111011", bits "111000111000111111"⟩ = some ⟨3, bits "0011111101111101111101111" ++ rep (bits "101111") n ++ bits "01111011110111101111011110111101111011110111101111011110111101111" ++ rep (bits "0111101111") n ++ bits "1111011", []⟩ := by cases v <;> rfl
  have h9 : run0 (table v) (10*n) ⟨3, bits "0011111101111101111101111" ++ rep (bits "101111") n ++ bits "01111011110111101111011110111101111011110111101111011110111101111" ++ rep (bits "0111101111") n ++ bits "1111011", []⟩ = some ⟨3, bits "001111110111110111110111101111011110111101111011110111101111011110111101111011110111101111" ++ rep (bits "0111101111") n ++ bits "1111011", rep (bits "000111") n⟩ := by
    have hp := sweepL (table v) 3 (bits "0011111101111101111101111") (bits "") (bits "101111") (bits "000111") 10 (by intro L R; cases v <;> rfl) n (bits "01111011110111101111011110111101111011110111101111011110111101111" ++ rep (bits "0111101111") n ++ bits "1111011") ([])
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h10 : run0 (table v) 24 ⟨3, bits "001111110111110111110111101111011110111101111011110111101111011110111101111011110111101111" ++ rep (bits "0111101111") n ++ bits "1111011", rep (bits "000111") n⟩ = some ⟨1, bits "11110111101111011110111101111011110111101111011110111101111011110111101111" ++ rep (bits "0111101111") n ++ bits "1111011", bits "0111000111000111" ++ rep (bits "000111") n⟩ := by cases v <;> rfl
  have h11 : run0 (table v) (18*n) ⟨1, bits "11110111101111011110111101111011110111101111011110111101111011110111101111" ++ rep (bits "0111101111") n ++ bits "1111011", bits "0111000111000111" ++ rep (bits "000111") n⟩ = some ⟨1, bits "111101111011110111101111011110111101111011110111101111011110111101111011111111011", rep (bits "1110011100") n ++ bits "0111000111000111" ++ rep (bits "000111") n⟩ := by
    have hp := sweepL (table v) 1 (bits "11110111101111011110111101111011110111101111011110111101111011110111101111") (bits "") (bits "0111101111") (bits "1110011100") 18 (by intro L R; cases v <;> rfl) n (bits "1111011") (bits "0111000111000111" ++ rep (bits "000111") n)
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h12 : run0 (table v) 191 ⟨1, bits "111101111011110111101111011110111101111011110111101111011110111101111011111111011", rep (bits "1110011100") n ++ bits "0111000111000111" ++ rep (bits "000111") n⟩ = some ⟨1, bits "0111111011", bits "111001110011100111001110011100111001110011100111001110011100111001110011100" ++ rep (bits "1110011100") n ++ bits "0111000111000111" ++ rep (bits "000111") n⟩ := by cases v <;> rfl
  have h13 : run0 (table v) (14*n) ⟨1, bits "0111111011", bits "111001110011100111001110011100111001110011100111001110011100111001110011100" ++ rep (bits "1110011100") n ++ bits "0111000111000111" ++ rep (bits "000111") n⟩ = some ⟨1, bits "011" ++ rep (bits "0111101111") n ++ bits "1111011", bits "1110011100111001110011100111001110011100111001110011100111001110011100111000111000111000111" ++ rep (bits "000111") n⟩ := by
    have hp := sweepR (table v) 1 (bits "011") (bits "111001110011100111001110011100111001110011100111001110011100111001110011100") (bits "1110011100") (bits "0111101111") 14 (by intro L R; cases v <;> rfl) n (bits "1111011") (bits "0111000111000111" ++ rep (bits "000111") n)
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h14 : run0 (table v) 98 ⟨1, bits "011" ++ rep (bits "0111101111") n ++ bits "1111011", bits "1110011100111001110011100111001110011100111001110011100111001110011100111000111000111000111" ++ rep (bits "000111") n⟩ = some ⟨1, bits "0110111101111011110111101111011110111101111011110111101111011110111101111" ++ rep (bits "0111101111") n ++ bits "1111011", bits "111000111000111000111" ++ rep (bits "000111") n⟩ := by cases v <;> rfl
  have h15 : run0 (table v) (10*n) ⟨1, bits "0110111101111011110111101111011110111101111011110111101111011110111101111" ++ rep (bits "0111101111") n ++ bits "1111011", bits "111000111000111000111" ++ rep (bits "000111") n⟩ = some ⟨1, bits "011" ++ rep (bits "101111") n ++ bits "0111101111011110111101111011110111101111011110111101111011110111101111" ++ rep (bits "0111101111") n ++ bits "1111011", bits "111000111000111000111"⟩ := by
    have hp := sweepR (table v) 1 (bits "011") (bits "111000111000111000111") (bits "000111") (bits "101111") 10 (by intro L R; cases v <;> rfl) n (bits "0111101111011110111101111011110111101111011110111101111011110111101111" ++ rep (bits "0111101111") n ++ bits "1111011") ([])
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h16 : run0 (table v) 36 ⟨1, bits "011" ++ rep (bits "101111") n ++ bits "0111101111011110111101111011110111101111011110111101111011110111101111" ++ rep (bits "0111101111") n ++ bits "1111011", bits "111000111000111000111"⟩ = some ⟨0, bits "0101111101111101111101111" ++ rep (bits "101111") n ++ bits "0111101111011110111101111011110111101111011110111101111011110111101111" ++ rep (bits "0111101111") n ++ bits "1111011", []⟩ := by cases v <;> rfl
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
  rw [show 6+10*n+18+18*n+182+14*n+91+10*n+32+10*n+24+18*n+191+14*n+98+10*n+36 = 104*n+678 by omega] at H
  have hlast : (⟨0, bits "0101111101111101111101111" ++ rep (bits "101111") n ++ bits "0111101111011110111101111011110111101111011110111101111011110111101111" ++ rep (bits "0111101111") n ++ bits "1111011", []⟩ : Z0) = ⟨0, bits "010111110111110111110" ++ rep (bits "111110") n ++ bits "1111011110111101111011110111101111011110111101111011110111101111011110" ++ rep (bits "1111011110") n ++ bits "11111111011", []⟩ := by
    congr 1
    ·
      calc
        bits "0101111101111101111101111" ++ rep (bits "101111") n ++ bits "0111101111011110111101111011110111101111011110111101111011110111101111" ++ rep (bits "0111101111") n ++ bits "1111011" = bits "0" ++ rep (bits "101111") n ++ bits "1011111011111011111011110111101111011110111101111011110111101111011110111101111011110111101111" ++ rep (bits "0111101111") n ++ bits "1111011" := by
          skip
          have he := congrArg (fun w : List Bool => (bits "0") ++ w ++ (bits "0111101111011110111101111011110111101111011110111101111011110111101111" ++ rep (bits "0111101111") n ++ bits "1111011")) (conjRep (bits "101111101111101111101111") (bits "101111") (bits "101111") (by rfl) n)
          simp only [List.append_assoc, List.nil_append, List.append_nil] at he ⊢
          exact he
        bits "0" ++ rep (bits "101111") n ++ bits "1011111011111011111011110111101111011110111101111011110111101111011110111101111011110111101111" ++ rep (bits "0111101111") n ++ bits "1111011" = bits "0" ++ rep (bits "101111") n ++ bits "101111101111101" ++ rep (bits "1111011110") n ++ bits "11110111101111011110111101111011110111101111011110111101111011110111101111011111111011" := by
          skip
          have he := congrArg (fun w : List Bool => (bits "0" ++ rep (bits "101111") n ++ bits "101111101111101") ++ w ++ (bits "1111011")) (conjRep (bits "1111011110111101111011110111101111011110111101111011110111101111011110111101111") (bits "0111101111") (bits "1111011110") (by rfl) n)
          simp only [List.append_assoc, List.nil_append, List.append_nil] at he ⊢
          exact he
        bits "0" ++ rep (bits "101111") n ++ bits "101111101111101" ++ rep (bits "1111011110") n ++ bits "11110111101111011110111101111011110111101111011110111101111011110111101111011111111011" = bits "0" ++ rep (bits "101111") n ++ bits "101111101111101111101111011110111101111011110111101111011110111101111011110111101111011110" ++ rep (bits "1111011110") n ++ bits "11111111011" := by
          symm
          have he := congrArg (fun w : List Bool => (bits "0" ++ rep (bits "101111") n ++ bits "101111101111101") ++ w ++ (bits "11111111011")) (conjRep (bits "111101111011110111101111011110111101111011110111101111011110111101111011110") (bits "1111011110") (bits "1111011110") (by rfl) n)
          simp only [List.append_assoc, List.nil_append, List.append_nil] at he ⊢
          exact he
        bits "0" ++ rep (bits "101111") n ++ bits "101111101111101111101111011110111101111011110111101111011110111101111011110111101111011110" ++ rep (bits "1111011110") n ++ bits "11111111011" = bits "010111110111110111110" ++ rep (bits "111110") n ++ bits "1111011110111101111011110111101111011110111101111011110111101111011110" ++ rep (bits "1111011110") n ++ bits "11111111011" := by
          symm
          have he := congrArg (fun w : List Bool => (bits "0") ++ w ++ (bits "1111011110111101111011110111101111011110111101111011110111101111011110" ++ rep (bits "1111011110") n ++ bits "11111111011")) (conjRep (bits "10111110111110111110") (bits "111110") (bits "101111") (by rfl) n)
          simp only [List.append_assoc, List.nil_append, List.append_nil] at he ⊢
          exact he
  rw [hlast] at H
  simp only [family,rep,List.append_assoc,List.nil_append,List.append_nil] at H ⊢
  exact H

theorem never (v : Kind) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) family 2398 (fun n => 104*n+678) (entry v) (by intro; omega) (growth v) m hm
#print axioms entry
#print axioms growth
#print axioms never
end M23

end BB6.Agent38Raw44B10LBMulti23
