import SweepPumping
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
namespace BB6.Agent38Raw44B10LBMulti22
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
namespace M22
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,false,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨true,true,4⟩)
  | 5,true => some (some ⟨false,true,4⟩)
  | _,_ => none

def family (n : Nat) : Z0 := ⟨0, bits "010111110" ++ rep (bits "111110") n ++ bits "1111110111110" ++ rep (bits "111110111110") n ++ bits "11111111110110111", []⟩
theorem entry : run0 table 389 ⟨0,[],[]⟩ = some (family 0) := by decide

theorem growth (n : Nat) : run0 table (108*n+392) (family n) = some (family (n+1)) := by
  have h0 : run0 table 6 ⟨0, bits "010111110" ++ rep (bits "111110") n ++ bits "1111110111110" ++ rep (bits "111110111110") n ++ bits "11111111110110111", []⟩ = some ⟨1, bits "110111110" ++ rep (bits "111110") n ++ bits "1111110111110" ++ rep (bits "111110111110") n ++ bits "11111111110110111", bits "111"⟩ := rfl
  have h1 : run0 table (10*n) ⟨1, bits "110111110" ++ rep (bits "111110") n ++ bits "1111110111110" ++ rep (bits "111110111110") n ++ bits "11111111110110111", bits "111"⟩ = some ⟨1, bits "1101111101111110111110" ++ rep (bits "111110111110") n ++ bits "11111111110110111", rep (bits "000111") n ++ bits "111"⟩ := by
    have hp := sweepL table 1 (bits "110111110") (bits "") (bits "111110") (bits "000111") 10 (by intro L R; rfl) n (bits "1111110111110" ++ rep (bits "111110111110") n ++ bits "11111111110110111") (bits "111")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h2 : run0 table 18 ⟨1, bits "1101111101111110111110" ++ rep (bits "111110111110") n ++ bits "11111111110110111", rep (bits "000111") n ++ bits "111"⟩ = some ⟨1, bits "111110111110" ++ rep (bits "111110111110") n ++ bits "11111111110110111", bits "0111000111" ++ rep (bits "000111") n ++ bits "111"⟩ := rfl
  have h3 : run0 table (20*n) ⟨1, bits "111110111110" ++ rep (bits "111110111110") n ++ bits "11111111110110111", bits "0111000111" ++ rep (bits "000111") n ++ bits "111"⟩ = some ⟨1, bits "11111011111011111111110110111", rep (bits "111000111000") n ++ bits "0111000111" ++ rep (bits "000111") n ++ bits "111"⟩ := by
    have hp := sweepL table 1 (bits "111110111110") (bits "") (bits "111110111110") (bits "111000111000") 20 (by intro L R; rfl) n (bits "11111111110110111") (bits "0111000111" ++ rep (bits "000111") n ++ bits "111")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h4 : run0 table 114 ⟨1, bits "11111011111011111111110110111", rep (bits "111000111000") n ++ bits "0111000111" ++ rep (bits "000111") n ++ bits "111"⟩ = some ⟨1, bits "011111110110111", bits "111000111000111000" ++ rep (bits "111000111000") n ++ bits "0111000111" ++ rep (bits "000111") n ++ bits "111"⟩ := rfl
  have h5 : run0 table (16*n) ⟨1, bits "011111110110111", bits "111000111000111000" ++ rep (bits "111000111000") n ++ bits "0111000111" ++ rep (bits "000111") n ++ bits "111"⟩ = some ⟨1, bits "011" ++ rep (bits "011111011111") n ++ bits "111110110111", bits "1110001110001110000111000111" ++ rep (bits "000111") n ++ bits "111"⟩ := by
    have hp := sweepR table 1 (bits "011") (bits "111000111000111000") (bits "111000111000") (bits "011111011111") 16 (by intro L R; rfl) n (bits "111110110111") (bits "0111000111" ++ rep (bits "000111") n ++ bits "111")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h6 : run0 table 27 ⟨1, bits "011" ++ rep (bits "011111011111") n ++ bits "111110110111", bits "1110001110001110000111000111" ++ rep (bits "000111") n ++ bits "111"⟩ = some ⟨1, bits "0111011111011111011111" ++ rep (bits "011111011111") n ++ bits "111110110111", bits "111000111" ++ rep (bits "000111") n ++ bits "111"⟩ := rfl
  have h7 : run0 table (8*n) ⟨1, bits "0111011111011111011111" ++ rep (bits "011111011111") n ++ bits "111110110111", bits "111000111" ++ rep (bits "000111") n ++ bits "111"⟩ = some ⟨1, bits "011" ++ rep (bits "011111") n ++ bits "1011111011111011111" ++ rep (bits "011111011111") n ++ bits "111110110111", bits "111000111111"⟩ := by
    have hp := sweepR table 1 (bits "011") (bits "111000111") (bits "000111") (bits "011111") 8 (by intro L R; rfl) n (bits "1011111011111011111" ++ rep (bits "011111011111") n ++ bits "111110110111") (bits "111")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h8 : run0 table 21 ⟨1, bits "011" ++ rep (bits "011111") n ++ bits "1011111011111011111" ++ rep (bits "011111011111") n ++ bits "111110110111", bits "111000111111"⟩ = some ⟨3, bits "00111111011111011111" ++ rep (bits "011111") n ++ bits "1011111011111011111" ++ rep (bits "011111011111") n ++ bits "111110110111", []⟩ := rfl
  have h9 : run0 table (10*n) ⟨3, bits "00111111011111011111" ++ rep (bits "011111") n ++ bits "1011111011111011111" ++ rep (bits "011111011111") n ++ bits "111110110111", []⟩ = some ⟨3, bits "001111110111110111111011111011111011111" ++ rep (bits "011111011111") n ++ bits "111110110111", rep (bits "000111") n⟩ := by
    have hp := sweepL table 3 (bits "00111111011111011111") (bits "") (bits "011111") (bits "000111") 10 (by intro L R; rfl) n (bits "1011111011111011111" ++ rep (bits "011111011111") n ++ bits "111110110111") ([])
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h10 : run0 table 24 ⟨3, bits "001111110111110111111011111011111011111" ++ rep (bits "011111011111") n ++ bits "111110110111", rep (bits "000111") n⟩ = some ⟨1, bits "11111011111011111011111" ++ rep (bits "011111011111") n ++ bits "111110110111", bits "0111000111000111" ++ rep (bits "000111") n⟩ := rfl
  have h11 : run0 table (20*n) ⟨1, bits "11111011111011111011111" ++ rep (bits "011111011111") n ++ bits "111110110111", bits "0111000111000111" ++ rep (bits "000111") n⟩ = some ⟨1, bits "11111011111011111011111111110110111", rep (bits "111000111000") n ++ bits "0111000111000111" ++ rep (bits "000111") n⟩ := by
    have hp := sweepL table 1 (bits "11111011111011111011111") (bits "") (bits "011111011111") (bits "111000111000") 20 (by intro L R; rfl) n (bits "111110110111") (bits "0111000111000111" ++ rep (bits "000111") n)
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h12 : run0 table 124 ⟨1, bits "11111011111011111011111111110110111", rep (bits "111000111000") n ++ bits "0111000111000111" ++ rep (bits "000111") n⟩ = some ⟨1, bits "011111110110111", bits "111000111000111000111000" ++ rep (bits "111000111000") n ++ bits "0111000111000111" ++ rep (bits "000111") n⟩ := rfl
  have h13 : run0 table (16*n) ⟨1, bits "011111110110111", bits "111000111000111000111000" ++ rep (bits "111000111000") n ++ bits "0111000111000111" ++ rep (bits "000111") n⟩ = some ⟨1, bits "011" ++ rep (bits "011111011111") n ++ bits "111110110111", bits "1110001110001110001110000111000111000111" ++ rep (bits "000111") n⟩ := by
    have hp := sweepR table 1 (bits "011") (bits "111000111000111000111000") (bits "111000111000") (bits "011111011111") 16 (by intro L R; rfl) n (bits "111110110111") (bits "0111000111000111" ++ rep (bits "000111") n)
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h14 : run0 table 35 ⟨1, bits "011" ++ rep (bits "011111011111") n ++ bits "111110110111", bits "1110001110001110001110000111000111000111" ++ rep (bits "000111") n⟩ = some ⟨1, bits "0111011111011111011111011111" ++ rep (bits "011111011111") n ++ bits "111110110111", bits "111000111000111" ++ rep (bits "000111") n⟩ := rfl
  have h15 : run0 table (8*n) ⟨1, bits "0111011111011111011111011111" ++ rep (bits "011111011111") n ++ bits "111110110111", bits "111000111000111" ++ rep (bits "000111") n⟩ = some ⟨1, bits "011" ++ rep (bits "011111") n ++ bits "1011111011111011111011111" ++ rep (bits "011111011111") n ++ bits "111110110111", bits "111000111000111"⟩ := by
    have hp := sweepR table 1 (bits "011") (bits "111000111000111") (bits "000111") (bits "011111") 8 (by intro L R; rfl) n (bits "1011111011111011111011111" ++ rep (bits "011111011111") n ++ bits "111110110111") ([])
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h16 : run0 table 23 ⟨1, bits "011" ++ rep (bits "011111") n ++ bits "1011111011111011111011111" ++ rep (bits "011111011111") n ++ bits "111110110111", bits "111000111000111"⟩ = some ⟨0, bits "01011111011111011111" ++ rep (bits "011111") n ++ bits "1011111011111011111011111" ++ rep (bits "011111011111") n ++ bits "111110110111", []⟩ := rfl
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
  rw [show 6+10*n+18+20*n+114+16*n+27+8*n+21+10*n+24+20*n+124+16*n+35+8*n+23 = 108*n+392 by omega] at H
  have hlast : (⟨0, bits "01011111011111011111" ++ rep (bits "011111") n ++ bits "1011111011111011111011111" ++ rep (bits "011111011111") n ++ bits "111110110111", []⟩ : Z0) = ⟨0, bits "010111110111110" ++ rep (bits "111110") n ++ bits "1111110111110111110111110" ++ rep (bits "111110111110") n ++ bits "11111111110110111", []⟩ := by
    congr 1
    ·
      calc
        bits "01011111011111011111" ++ rep (bits "011111") n ++ bits "1011111011111011111011111" ++ rep (bits "011111011111") n ++ bits "111110110111" = bits "0" ++ rep (bits "101111") n ++ bits "10111110111110111111011111011111011111011111" ++ rep (bits "011111011111") n ++ bits "111110110111" := by
          skip
          have he := congrArg (fun w : List Bool => (bits "0") ++ w ++ (bits "1011111011111011111011111" ++ rep (bits "011111011111") n ++ bits "111110110111")) (conjRep (bits "1011111011111011111") (bits "011111") (bits "101111") (by rfl) n)
          simp only [List.append_assoc, List.nil_append, List.append_nil] at he ⊢
          exact he
        bits "0" ++ rep (bits "101111") n ++ bits "10111110111110111111011111011111011111011111" ++ rep (bits "011111011111") n ++ bits "111110110111" = bits "0" ++ rep (bits "101111") n ++ bits "101111101111101" ++ rep (bits "111110111110") n ++ bits "11111011111011111011111011111111110110111" := by
          skip
          have he := congrArg (fun w : List Bool => (bits "0" ++ rep (bits "101111") n ++ bits "101111101111101") ++ w ++ (bits "111110110111")) (conjRep (bits "11111011111011111011111011111") (bits "011111011111") (bits "111110111110") (by rfl) n)
          simp only [List.append_assoc, List.nil_append, List.append_nil] at he ⊢
          exact he
        bits "0" ++ rep (bits "101111") n ++ bits "101111101111101" ++ rep (bits "111110111110") n ++ bits "11111011111011111011111011111111110110111" = bits "0" ++ rep (bits "101111") n ++ bits "101111101111101111110111110111110111110" ++ rep (bits "111110111110") n ++ bits "11111111110110111" := by
          symm
          have he := congrArg (fun w : List Bool => (bits "0" ++ rep (bits "101111") n ++ bits "101111101111101") ++ w ++ (bits "11111111110110111")) (conjRep (bits "111110111110111110111110") (bits "111110111110") (bits "111110111110") (by rfl) n)
          simp only [List.append_assoc, List.nil_append, List.append_nil] at he ⊢
          exact he
        bits "0" ++ rep (bits "101111") n ++ bits "101111101111101111110111110111110111110" ++ rep (bits "111110111110") n ++ bits "11111111110110111" = bits "010111110111110" ++ rep (bits "111110") n ++ bits "1111110111110111110111110" ++ rep (bits "111110111110") n ++ bits "11111111110110111" := by
          symm
          have he := congrArg (fun w : List Bool => (bits "0") ++ w ++ (bits "1111110111110111110111110" ++ rep (bits "111110111110") n ++ bits "11111111110110111")) (conjRep (bits "10111110111110") (bits "111110") (bits "101111") (by rfl) n)
          simp only [List.append_assoc, List.nil_append, List.append_nil] at he ⊢
          exact he
  rw [hlast] at H
  simp only [family,rep,List.append_assoc,List.nil_append,List.append_nil] at H ⊢
  exact H

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 389 (fun n => 108*n+392) (entry) (by intro; omega) (growth) m hm
#print axioms entry
#print axioms growth
#print axioms never
end M22

end BB6.Agent38Raw44B10LBMulti22
