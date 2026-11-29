import SweepPumping
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
namespace BB6.Agent38Raw44B10LBMulti219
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
namespace M219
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
  | 5,false => some (some ⟨true,true,0⟩)
  | 5,true => some (some ⟨false,true,4⟩)
  | _,_ => none

def family (n : Nat) : Z0 := ⟨5, bits "011011011111011" ++ rep (bits "011111011011111011") n ++ bits "011" ++ rep (bits "011011011") n ++ bits "01", []⟩
theorem entry : run0 table 135 ⟨0,[],[]⟩ = some (family 0) := by decide

theorem growth (n : Nat) : run0 table (492*n+610) (family n) = some (family (n+1)) := by
  have h0 : run0 table 7 ⟨5, bits "011011011111011" ++ rep (bits "011111011011111011") n ++ bits "011" ++ rep (bits "011011011") n ++ bits "01", []⟩ = some ⟨1, bits "1111011011111011" ++ rep (bits "011111011011111011") n ++ bits "011" ++ rep (bits "011011011") n ++ bits "01", bits "111"⟩ := rfl
  have h1 : run0 table (34*n) ⟨1, bits "1111011011111011" ++ rep (bits "011111011011111011") n ++ bits "011" ++ rep (bits "011011011") n ++ bits "01", bits "111"⟩ = some ⟨1, bits "1111011011111011011" ++ rep (bits "011011011") n ++ bits "01", rep (bits "011111100011111100") n ++ bits "111"⟩ := by
    have hp := sweepL table 1 (bits "1111011011111011") (bits "") (bits "011111011011111011") (bits "011111100011111100") 34 (by intro L R; rfl) n (bits "011" ++ rep (bits "011011011") n ++ bits "01") (bits "111")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h2 : run0 table 19 ⟨1, bits "1111011011111011011" ++ rep (bits "011011011") n ++ bits "01", rep (bits "011111100011111100") n ++ bits "111"⟩ = some ⟨1, bits "11011011" ++ rep (bits "011011011") n ++ bits "01", bits "00011111100" ++ rep (bits "011111100011111100") n ++ bits "111"⟩ := rfl
  have h3 : run0 table (21*n) ⟨1, bits "11011011" ++ rep (bits "011011011") n ++ bits "01", bits "00011111100" ++ rep (bits "011111100011111100") n ++ bits "111"⟩ = some ⟨1, bits "1101101101", rep (bits "111111111") n ++ bits "00011111100" ++ rep (bits "011111100011111100") n ++ bits "111"⟩ := by
    have hp := sweepL table 1 (bits "11011011") (bits "") (bits "011011011") (bits "111111111") 21 (by intro L R; rfl) n (bits "01") (bits "00011111100" ++ rep (bits "011111100011111100") n ++ bits "111")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h4 : run0 table 27 ⟨1, bits "1101101101", rep (bits "111111111") n ++ bits "00011111100" ++ rep (bits "011111100011111100") n ++ bits "111"⟩ = some ⟨4, bits "1011", bits "1111111" ++ rep (bits "111111111") n ++ bits "00011111100" ++ rep (bits "011111100011111100") n ++ bits "111"⟩ := rfl
  have h5 : run0 table (9*n) ⟨4, bits "1011", bits "1111111" ++ rep (bits "111111111") n ++ bits "00011111100" ++ rep (bits "011111100011111100") n ++ bits "111"⟩ = some ⟨4, bits "1011" ++ rep (bits "011011011") n, bits "111111100011111100" ++ rep (bits "011111100011111100") n ++ bits "111"⟩ := by
    have hp := sweepR table 4 (bits "1011") (bits "1111111") (bits "111111111") (bits "011011011") 9 (by intro L R; rfl) n ([]) (bits "00011111100" ++ rep (bits "011111100011111100") n ++ bits "111")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h6 : run0 table 3 ⟨4, bits "1011" ++ rep (bits "011011011") n, bits "111111100011111100" ++ rep (bits "011111100011111100") n ++ bits "111"⟩ = some ⟨4, bits "1011011" ++ rep (bits "011011011") n, bits "111100011111100" ++ rep (bits "011111100011111100") n ++ bits "111"⟩ := rfl
  have h7 : run0 table (18*n) ⟨4, bits "1011011" ++ rep (bits "011011011") n, bits "111100011111100" ++ rep (bits "011111100011111100") n ++ bits "111"⟩ = some ⟨4, bits "1011" ++ rep (bits "111011011111011011") n ++ bits "011" ++ rep (bits "011011011") n, bits "111100011111100111"⟩ := by
    have hp := sweepR table 4 (bits "1011") (bits "111100011111100") (bits "011111100011111100") (bits "111011011111011011") 18 (by intro L R; rfl) n (bits "011" ++ rep (bits "011011011") n) (bits "111")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h8 : run0 table 16 ⟨4, bits "1011" ++ rep (bits "111011011111011011") n ++ bits "011" ++ rep (bits "011011011") n, bits "111100011111100111"⟩ = some ⟨1, bits "11111011011111011011" ++ rep (bits "111011011111011011") n ++ bits "011" ++ rep (bits "011011011") n, bits "11"⟩ := rfl
  have h9 : run0 table (34*n) ⟨1, bits "11111011011111011011" ++ rep (bits "111011011111011011") n ++ bits "011" ++ rep (bits "011011011") n, bits "11"⟩ = some ⟨1, bits "11111011011111011011011" ++ rep (bits "011011011") n, bits "11" ++ rep (bits "111100011111100011") n⟩ := by
    have hp := sweepL table 1 (bits "11111011011111011011") (bits "11") (bits "111011011111011011") (bits "111100011111100011") 34 (by intro L R; rfl) n (bits "011" ++ rep (bits "011011011") n) ([])
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h10 : run0 table 20 ⟨1, bits "11111011011111011011011" ++ rep (bits "011011011") n, bits "11" ++ rep (bits "111100011111100011") n⟩ = some ⟨1, bits "11011011011" ++ rep (bits "011011011") n, bits "00011111100011" ++ rep (bits "111100011111100011") n⟩ := rfl
  have h11 : run0 table (21*n) ⟨1, bits "11011011011" ++ rep (bits "011011011") n, bits "00011111100011" ++ rep (bits "111100011111100011") n⟩ = some ⟨1, bits "11011011011", rep (bits "111111111") n ++ bits "00011111100011" ++ rep (bits "111100011111100011") n⟩ := by
    have hp := sweepL table 1 (bits "11011011011") (bits "") (bits "011011011") (bits "111111111") 21 (by intro L R; rfl) n ([]) (bits "00011111100011" ++ rep (bits "111100011111100011") n)
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h12 : run0 table 30 ⟨1, bits "11011011011", rep (bits "111111111") n ++ bits "00011111100011" ++ rep (bits "111100011111100011") n⟩ = some ⟨4, bits "101", bits "1111111111" ++ rep (bits "111111111") n ++ bits "00011111100011" ++ rep (bits "111100011111100011") n⟩ := rfl
  have h13 : run0 table (9*n) ⟨4, bits "101", bits "1111111111" ++ rep (bits "111111111") n ++ bits "00011111100011" ++ rep (bits "111100011111100011") n⟩ = some ⟨4, bits "101" ++ rep (bits "101101101") n, bits "111111111100011111100011" ++ rep (bits "111100011111100011") n⟩ := by
    have hp := sweepR table 4 (bits "101") (bits "1111111111") (bits "111111111") (bits "101101101") 9 (by intro L R; rfl) n ([]) (bits "00011111100011" ++ rep (bits "111100011111100011") n)
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h14 : run0 table 6 ⟨4, bits "101" ++ rep (bits "101101101") n, bits "111111111100011111100011" ++ rep (bits "111100011111100011") n⟩ = some ⟨4, bits "101101101" ++ rep (bits "101101101") n, bits "111100011111100011" ++ rep (bits "111100011111100011") n⟩ := rfl
  have h15 : run0 table (18*n) ⟨4, bits "101101101" ++ rep (bits "101101101") n, bits "111100011111100011" ++ rep (bits "111100011111100011") n⟩ = some ⟨4, bits "1011" ++ rep (bits "111011011111011011") n ++ bits "01101" ++ rep (bits "101101101") n, bits "111100011111100011"⟩ := by
    have hp := sweepR table 4 (bits "1011") (bits "111100011111100011") (bits "111100011111100011") (bits "111011011111011011") 18 (by intro L R; rfl) n (bits "01101" ++ rep (bits "101101101") n) ([])
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h16 : run0 table 22 ⟨4, bits "1011" ++ rep (bits "111011011111011011") n ++ bits "01101" ++ rep (bits "101101101") n, bits "111100011111100011"⟩ = some ⟨3, bits "00111011111011011111011011" ++ rep (bits "111011011111011011") n ++ bits "01101" ++ rep (bits "101101101") n, []⟩ := rfl
  have h17 : run0 table (34*n) ⟨3, bits "00111011111011011111011011" ++ rep (bits "111011011111011011") n ++ bits "01101" ++ rep (bits "101101101") n, []⟩ = some ⟨3, bits "0011101111101101111101101101101" ++ rep (bits "101101101") n, rep (bits "000111111000111111") n⟩ := by
    have hp := sweepL table 3 (bits "00111011111011011111011011") (bits "") (bits "111011011111011011") (bits "000111111000111111") 34 (by intro L R; rfl) n (bits "01101" ++ rep (bits "101101101") n) ([])
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h18 : run0 table 30 ⟨3, bits "0011101111101101111101101101101" ++ rep (bits "101101101") n, rep (bits "000111111000111111") n⟩ = some ⟨1, bits "1101101101101" ++ rep (bits "101101101") n, bits "000111111000111111" ++ rep (bits "000111111000111111") n⟩ := rfl
  have h19 : run0 table (21*n) ⟨1, bits "1101101101101" ++ rep (bits "101101101") n, bits "000111111000111111" ++ rep (bits "000111111000111111") n⟩ = some ⟨1, bits "1101101101101", rep (bits "111111111") n ++ bits "000111111000111111" ++ rep (bits "000111111000111111") n⟩ := by
    have hp := sweepL table 1 (bits "1101101101101") (bits "") (bits "101101101") (bits "111111111") 21 (by intro L R; rfl) n ([]) (bits "000111111000111111" ++ rep (bits "000111111000111111") n)
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h20 : run0 table 34 ⟨1, bits "1101101101101", rep (bits "111111111") n ++ bits "000111111000111111" ++ rep (bits "000111111000111111") n⟩ = some ⟨4, bits "1011", bits "1111111111" ++ rep (bits "111111111") n ++ bits "000111111000111111" ++ rep (bits "000111111000111111") n⟩ := rfl
  have h21 : run0 table (9*n) ⟨4, bits "1011", bits "1111111111" ++ rep (bits "111111111") n ++ bits "000111111000111111" ++ rep (bits "000111111000111111") n⟩ = some ⟨4, bits "1011" ++ rep (bits "011011011") n, bits "1111111111000111111000111111" ++ rep (bits "000111111000111111") n⟩ := by
    have hp := sweepR table 4 (bits "1011") (bits "1111111111") (bits "111111111") (bits "011011011") 9 (by intro L R; rfl) n ([]) (bits "000111111000111111" ++ rep (bits "000111111000111111") n)
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h22 : run0 table 6 ⟨4, bits "1011" ++ rep (bits "011011011") n, bits "1111111111000111111000111111" ++ rep (bits "000111111000111111") n⟩ = some ⟨4, bits "1011011011" ++ rep (bits "011011011") n, bits "1111000111111000111111" ++ rep (bits "000111111000111111") n⟩ := rfl
  have h23 : run0 table (18*n) ⟨4, bits "1011011011" ++ rep (bits "011011011") n, bits "1111000111111000111111" ++ rep (bits "000111111000111111") n⟩ = some ⟨4, bits "1011" ++ rep (bits "111011011111011011") n ++ bits "011011" ++ rep (bits "011011011") n, bits "1111000111111000111111"⟩ := by
    have hp := sweepR table 4 (bits "1011") (bits "1111000111111000111111") (bits "000111111000111111") (bits "111011011111011011") 18 (by intro L R; rfl) n (bits "011011" ++ rep (bits "011011011") n) ([])
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h24 : run0 table 30 ⟨4, bits "1011" ++ rep (bits "111011011111011011") n ++ bits "011011" ++ rep (bits "011011011") n, bits "1111000111111000111111"⟩ = some ⟨1, bits "1111011011111011011111011011" ++ rep (bits "111011011111011011") n ++ bits "011011" ++ rep (bits "011011011") n, bits "111"⟩ := rfl
  have h25 : run0 table (34*n) ⟨1, bits "1111011011111011011111011011" ++ rep (bits "111011011111011011") n ++ bits "011011" ++ rep (bits "011011011") n, bits "111"⟩ = some ⟨1, bits "1111011011111011011111011011011011" ++ rep (bits "011011011") n, rep (bits "011111100011111100") n ++ bits "111"⟩ := by
    have hp := sweepL table 1 (bits "1111011011111011011111011011") (bits "") (bits "111011011111011011") (bits "011111100011111100") 34 (by intro L R; rfl) n (bits "011011" ++ rep (bits "011011011") n) (bits "111")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h26 : run0 table 36 ⟨1, bits "1111011011111011011111011011011011" ++ rep (bits "011011011") n, rep (bits "011111100011111100") n ++ bits "111"⟩ = some ⟨1, bits "11011011011011" ++ rep (bits "011011011") n, bits "00011111100011111100" ++ rep (bits "011111100011111100") n ++ bits "111"⟩ := rfl
  have h27 : run0 table (21*n) ⟨1, bits "11011011011011" ++ rep (bits "011011011") n, bits "00011111100011111100" ++ rep (bits "011111100011111100") n ++ bits "111"⟩ = some ⟨1, bits "11011011011011", rep (bits "111111111") n ++ bits "00011111100011111100" ++ rep (bits "011111100011111100") n ++ bits "111"⟩ := by
    have hp := sweepL table 1 (bits "11011011011011") (bits "") (bits "011011011") (bits "111111111") 21 (by intro L R; rfl) n ([]) (bits "00011111100011111100" ++ rep (bits "011111100011111100") n ++ bits "111")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h28 : run0 table 37 ⟨1, bits "11011011011011", rep (bits "111111111") n ++ bits "00011111100011111100" ++ rep (bits "011111100011111100") n ++ bits "111"⟩ = some ⟨4, bits "101", bits "1111111111111" ++ rep (bits "111111111") n ++ bits "00011111100011111100" ++ rep (bits "011111100011111100") n ++ bits "111"⟩ := rfl
  have h29 : run0 table (9*n) ⟨4, bits "101", bits "1111111111111" ++ rep (bits "111111111") n ++ bits "00011111100011111100" ++ rep (bits "011111100011111100") n ++ bits "111"⟩ = some ⟨4, bits "101" ++ rep (bits "101101101") n, bits "111111111111100011111100011111100" ++ rep (bits "011111100011111100") n ++ bits "111"⟩ := by
    have hp := sweepR table 4 (bits "101") (bits "1111111111111") (bits "111111111") (bits "101101101") 9 (by intro L R; rfl) n ([]) (bits "00011111100011111100" ++ rep (bits "011111100011111100") n ++ bits "111")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h30 : run0 table 9 ⟨4, bits "101" ++ rep (bits "101101101") n, bits "111111111111100011111100011111100" ++ rep (bits "011111100011111100") n ++ bits "111"⟩ = some ⟨4, bits "101101101101" ++ rep (bits "101101101") n, bits "111100011111100011111100" ++ rep (bits "011111100011111100") n ++ bits "111"⟩ := rfl
  have h31 : run0 table (18*n) ⟨4, bits "101101101101" ++ rep (bits "101101101") n, bits "111100011111100011111100" ++ rep (bits "011111100011111100") n ++ bits "111"⟩ = some ⟨4, bits "1011" ++ rep (bits "111011011111011011") n ++ bits "01101101" ++ rep (bits "101101101") n, bits "111100011111100011111100111"⟩ := by
    have hp := sweepR table 4 (bits "1011") (bits "111100011111100011111100") (bits "011111100011111100") (bits "111011011111011011") 18 (by intro L R; rfl) n (bits "01101101" ++ rep (bits "101101101") n) (bits "111")
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h32 : run0 table 25 ⟨4, bits "1011" ++ rep (bits "111011011111011011") n ++ bits "01101101" ++ rep (bits "101101101") n, bits "111100011111100011111100111"⟩ = some ⟨1, bits "11111011011111011011111011011" ++ rep (bits "111011011111011011") n ++ bits "01101101" ++ rep (bits "101101101") n, bits "11"⟩ := rfl
  have h33 : run0 table (34*n) ⟨1, bits "11111011011111011011111011011" ++ rep (bits "111011011111011011") n ++ bits "01101101" ++ rep (bits "101101101") n, bits "11"⟩ = some ⟨1, bits "1111101101111101101111101101101101101" ++ rep (bits "101101101") n, bits "11" ++ rep (bits "111100011111100011") n⟩ := by
    have hp := sweepL table 1 (bits "11111011011111011011111011011") (bits "11") (bits "111011011111011011") (bits "111100011111100011") 34 (by intro L R; rfl) n (bits "01101101" ++ rep (bits "101101101") n) ([])
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h34 : run0 table 37 ⟨1, bits "1111101101111101101111101101101101101" ++ rep (bits "101101101") n, bits "11" ++ rep (bits "111100011111100011") n⟩ = some ⟨1, bits "1101101101101101" ++ rep (bits "101101101") n, bits "00011111100011111100011" ++ rep (bits "111100011111100011") n⟩ := rfl
  have h35 : run0 table (21*n) ⟨1, bits "1101101101101101" ++ rep (bits "101101101") n, bits "00011111100011111100011" ++ rep (bits "111100011111100011") n⟩ = some ⟨1, bits "1101101101101101", rep (bits "111111111") n ++ bits "00011111100011111100011" ++ rep (bits "111100011111100011") n⟩ := by
    have hp := sweepL table 1 (bits "1101101101101101") (bits "") (bits "101101101") (bits "111111111") 21 (by intro L R; rfl) n ([]) (bits "00011111100011111100011" ++ rep (bits "111100011111100011") n)
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h36 : run0 table 41 ⟨1, bits "1101101101101101", rep (bits "111111111") n ++ bits "00011111100011111100011" ++ rep (bits "111100011111100011") n⟩ = some ⟨4, bits "1011", bits "1111111111111" ++ rep (bits "111111111") n ++ bits "00011111100011111100011" ++ rep (bits "111100011111100011") n⟩ := rfl
  have h37 : run0 table (9*n) ⟨4, bits "1011", bits "1111111111111" ++ rep (bits "111111111") n ++ bits "00011111100011111100011" ++ rep (bits "111100011111100011") n⟩ = some ⟨4, bits "1011" ++ rep (bits "011011011") n, bits "111111111111100011111100011111100011" ++ rep (bits "111100011111100011") n⟩ := by
    have hp := sweepR table 4 (bits "1011") (bits "1111111111111") (bits "111111111") (bits "011011011") 9 (by intro L R; rfl) n ([]) (bits "00011111100011111100011" ++ rep (bits "111100011111100011") n)
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h38 : run0 table 9 ⟨4, bits "1011" ++ rep (bits "011011011") n, bits "111111111111100011111100011111100011" ++ rep (bits "111100011111100011") n⟩ = some ⟨4, bits "1011011011011" ++ rep (bits "011011011") n, bits "111100011111100011111100011" ++ rep (bits "111100011111100011") n⟩ := rfl
  have h39 : run0 table (18*n) ⟨4, bits "1011011011011" ++ rep (bits "011011011") n, bits "111100011111100011111100011" ++ rep (bits "111100011111100011") n⟩ = some ⟨4, bits "1011" ++ rep (bits "111011011111011011") n ++ bits "011011011" ++ rep (bits "011011011") n, bits "111100011111100011111100011"⟩ := by
    have hp := sweepR table 4 (bits "1011") (bits "111100011111100011111100011") (bits "111100011111100011") (bits "111011011111011011") 18 (by intro L R; rfl) n (bits "011011011" ++ rep (bits "011011011") n) ([])
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h40 : run0 table 31 ⟨4, bits "1011" ++ rep (bits "111011011111011011") n ++ bits "011011011" ++ rep (bits "011011011") n, bits "111100011111100011111100011"⟩ = some ⟨3, bits "00111011111011011111011011111011011" ++ rep (bits "111011011111011011") n ++ bits "011011011" ++ rep (bits "011011011") n, []⟩ := rfl
  have h41 : run0 table (34*n) ⟨3, bits "00111011111011011111011011111011011" ++ rep (bits "111011011111011011") n ++ bits "011011011" ++ rep (bits "011011011") n, []⟩ = some ⟨3, bits "00111011111011011111011011111011011011011011" ++ rep (bits "011011011") n, rep (bits "000111111000111111") n⟩ := by
    have hp := sweepL table 3 (bits "00111011111011011111011011111011011") (bits "") (bits "111011011111011011") (bits "000111111000111111") 34 (by intro L R; rfl) n (bits "011011011" ++ rep (bits "011011011") n) ([])
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h42 : run0 table 47 ⟨3, bits "00111011111011011111011011111011011011011011" ++ rep (bits "011011011") n, rep (bits "000111111000111111") n⟩ = some ⟨1, bits "11011011011011011" ++ rep (bits "011011011") n, bits "000111111000111111000111111" ++ rep (bits "000111111000111111") n⟩ := rfl
  have h43 : run0 table (21*n) ⟨1, bits "11011011011011011" ++ rep (bits "011011011") n, bits "000111111000111111000111111" ++ rep (bits "000111111000111111") n⟩ = some ⟨1, bits "11011011011011011", rep (bits "111111111") n ++ bits "000111111000111111000111111" ++ rep (bits "000111111000111111") n⟩ := by
    have hp := sweepL table 1 (bits "11011011011011011") (bits "") (bits "011011011") (bits "111111111") 21 (by intro L R; rfl) n ([]) (bits "000111111000111111000111111" ++ rep (bits "000111111000111111") n)
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h44 : run0 table 44 ⟨1, bits "11011011011011011", rep (bits "111111111") n ++ bits "000111111000111111000111111" ++ rep (bits "000111111000111111") n⟩ = some ⟨4, bits "101", bits "1111111111111111" ++ rep (bits "111111111") n ++ bits "000111111000111111000111111" ++ rep (bits "000111111000111111") n⟩ := rfl
  have h45 : run0 table (9*n) ⟨4, bits "101", bits "1111111111111111" ++ rep (bits "111111111") n ++ bits "000111111000111111000111111" ++ rep (bits "000111111000111111") n⟩ = some ⟨4, bits "101" ++ rep (bits "101101101") n, bits "1111111111111111000111111000111111000111111" ++ rep (bits "000111111000111111") n⟩ := by
    have hp := sweepR table 4 (bits "101") (bits "1111111111111111") (bits "111111111") (bits "101101101") 9 (by intro L R; rfl) n ([]) (bits "000111111000111111000111111" ++ rep (bits "000111111000111111") n)
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h46 : run0 table 12 ⟨4, bits "101" ++ rep (bits "101101101") n, bits "1111111111111111000111111000111111000111111" ++ rep (bits "000111111000111111") n⟩ = some ⟨4, bits "101101101101101" ++ rep (bits "101101101") n, bits "1111000111111000111111000111111" ++ rep (bits "000111111000111111") n⟩ := rfl
  have h47 : run0 table (18*n) ⟨4, bits "101101101101101" ++ rep (bits "101101101") n, bits "1111000111111000111111000111111" ++ rep (bits "000111111000111111") n⟩ = some ⟨4, bits "1011" ++ rep (bits "111011011111011011") n ++ bits "01101101101" ++ rep (bits "101101101") n, bits "1111000111111000111111000111111"⟩ := by
    have hp := sweepR table 4 (bits "1011") (bits "1111000111111000111111000111111") (bits "000111111000111111") (bits "111011011111011011") 18 (by intro L R; rfl) n (bits "01101101101" ++ rep (bits "101101101") n) ([])
    simp only [List.append_assoc,List.nil_append,List.append_nil,rep_nil] at hp ⊢
    exact hp
  have h48 : run0 table 32 ⟨4, bits "1011" ++ rep (bits "111011011111011011") n ++ bits "01101101101" ++ rep (bits "101101101") n, bits "1111000111111000111111000111111"⟩ = some ⟨5, bits "011011011111011011111011011111011011" ++ rep (bits "111011011111011011") n ++ bits "01101101101" ++ rep (bits "101101101") n, []⟩ := rfl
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
  have H := join0 H h21
  have H := join0 H h22
  have H := join0 H h23
  have H := join0 H h24
  have H := join0 H h25
  have H := join0 H h26
  have H := join0 H h27
  have H := join0 H h28
  have H := join0 H h29
  have H := join0 H h30
  have H := join0 H h31
  have H := join0 H h32
  have H := join0 H h33
  have H := join0 H h34
  have H := join0 H h35
  have H := join0 H h36
  have H := join0 H h37
  have H := join0 H h38
  have H := join0 H h39
  have H := join0 H h40
  have H := join0 H h41
  have H := join0 H h42
  have H := join0 H h43
  have H := join0 H h44
  have H := join0 H h45
  have H := join0 H h46
  have H := join0 H h47
  have H := join0 H h48
  rw [show 7+34*n+19+21*n+27+9*n+3+18*n+16+34*n+20+21*n+30+9*n+6+18*n+22+34*n+30+21*n+34+9*n+6+18*n+30+34*n+36+21*n+37+9*n+9+18*n+25+34*n+37+21*n+41+9*n+9+18*n+31+34*n+47+21*n+44+9*n+12+18*n+32 = 492*n+610 by omega] at H
  have hlast : (⟨5, bits "011011011111011011111011011111011011" ++ rep (bits "111011011111011011") n ++ bits "01101101101" ++ rep (bits "101101101") n, []⟩ : Z0) = ⟨5, bits "011011011111011011111011011111011" ++ rep (bits "011111011011111011") n ++ bits "011011011011" ++ rep (bits "011011011") n ++ bits "01", []⟩ := by
    congr 1
    ·
      calc
        bits "011011011111011011111011011111011011" ++ rep (bits "111011011111011011") n ++ bits "01101101101" ++ rep (bits "101101101") n = bits "0" ++ rep (bits "110110111110110111") n ++ bits "1101101111101101111101101111101101101101101101" ++ rep (bits "101101101") n := by
          skip
          have he := congrArg (fun w : List Bool => (bits "0") ++ w ++ (bits "01101101101" ++ rep (bits "101101101") n)) (conjRep (bits "11011011111011011111011011111011011") (bits "111011011111011011") (bits "110110111110110111") (by rfl) n)
          simp only [List.append_assoc, List.nil_append, List.append_nil] at he ⊢
          exact he
        bits "0" ++ rep (bits "110110111110110111") n ++ bits "1101101111101101111101101111101101101101101101" ++ rep (bits "101101101") n = bits "0" ++ rep (bits "110110111110110111") n ++ bits "110110111110110111110110111" ++ rep (bits "110110110") n ++ bits "1101101101101101101" := by
          skip
          have he := congrArg (fun w : List Bool => (bits "0" ++ rep (bits "110110111110110111") n ++ bits "110110111110110111110110111") ++ w ++ ([])) (conjRep (bits "1101101101101101101") (bits "101101101") (bits "110110110") (by rfl) n)
          simp only [List.append_assoc, List.nil_append, List.append_nil] at he ⊢
          exact he
        bits "0" ++ rep (bits "110110111110110111") n ++ bits "110110111110110111110110111" ++ rep (bits "110110110") n ++ bits "1101101101101101101" = bits "0" ++ rep (bits "110110111110110111") n ++ bits "11011011111011011111011011111011011011011011" ++ rep (bits "011011011") n ++ bits "01" := by
          symm
          have he := congrArg (fun w : List Bool => (bits "0" ++ rep (bits "110110111110110111") n ++ bits "110110111110110111110110111") ++ w ++ (bits "01")) (conjRep (bits "11011011011011011") (bits "011011011") (bits "110110110") (by rfl) n)
          simp only [List.append_assoc, List.nil_append, List.append_nil] at he ⊢
          exact he
        bits "0" ++ rep (bits "110110111110110111") n ++ bits "11011011111011011111011011111011011011011011" ++ rep (bits "011011011") n ++ bits "01" = bits "011011011111011011111011011111011" ++ rep (bits "011111011011111011") n ++ bits "011011011011" ++ rep (bits "011011011") n ++ bits "01" := by
          symm
          have he := congrArg (fun w : List Bool => (bits "0") ++ w ++ (bits "011011011011" ++ rep (bits "011011011") n ++ bits "01")) (conjRep (bits "11011011111011011111011011111011") (bits "011111011011111011") (bits "110110111110110111") (by rfl) n)
          simp only [List.append_assoc, List.nil_append, List.append_nil] at he ⊢
          exact he
  rw [hlast] at H
  simp only [family,rep,List.append_assoc,List.nil_append,List.append_nil] at H ⊢
  exact H

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 135 (fun n => 492*n+610) (entry) (by intro; omega) (growth) m hm
#print axioms entry
#print axioms growth
#print axioms never
end M219

end BB6.Agent38Raw44B10LBMulti219
