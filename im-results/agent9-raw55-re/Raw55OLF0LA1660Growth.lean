import SweepPumping
import OneHoleFirstQuery
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace BB6.Agent9Raw55OLF0LA1660
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true, true, 1⟩)
  | 0,true => some (some ⟨true, false, 1⟩)
  | 1,false => some (some ⟨true, true, 2⟩)
  | 1,true => some (some ⟨true, false, 3⟩)
  | 2,false => some (some ⟨false, true, 3⟩)
  | 2,true => some (some ⟨true, true, 4⟩)
  | 3,false => some (some ⟨true, false, 3⟩)
  | 3,true => some (some ⟨false, true, 4⟩)
  | 4,false => some (some ⟨false, true, 2⟩)
  | 4,true => some (some ⟨false, false, 5⟩)
  | 5,false => some (some ⟨false, false, 0⟩)
  | 5,true => none
  | _,_ => none

def w (s : String) : List Bool := s.toList.map (· == '1')

def P := w "000111111"
def H := w "000000111"
def Q := w "0000111101"
def E (v : List Bool) : Z0 := ⟨4,v,[]⟩

theorem rotateWord (A B : List Bool) (x : Nat) :
    A ++ rep (B ++ A) x = rep (A ++ B) x ++ A := by
  induction x with
  | zero => simp [rep]
  | succ x ih =>
    simp only [rep,List.append_assoc]
    rw [ih]

theorem phase0 (x : Nat) (L : List Bool) :
    run0 table (96+46*x)
      (E (rep P (x+1) ++ (w "00011110" ++ L))) =
      some (E (rep H (x+1) ++ (w "000000110011" ++ L))) := by
  have h0 : run0 table 4 ⟨4, w "000111111" ++ (rep (w "000111111") x ++ (w "00011110" ++ (L))), []⟩ =
      some ⟨3, w "000111111" ++ (rep (w "000111111") x ++ (w "00011110" ++ (L))), w "11"⟩ := by rfl
  have one1 (A B : List Bool) :
      run0 table 13 ⟨3, w "000111111" ++ w "000111111" ++ A, [] ++ B⟩ =
        some ⟨3, w "000111111" ++ A, [] ++ w "110010011" ++ B⟩ := by rfl
  have h1 : run0 table (13*x) ⟨3, w "000111111" ++ (rep (w "000111111") x ++ (w "00011110" ++ (L))), w "11"⟩ =
      some ⟨3, w "00011111100011110" ++ (L), rep (w "110010011") x ++ (w "11")⟩ := by
    have hh := sweepL table 3 (w "000111111") ([]) (w "000111111") (w "110010011") 13 one1 x (w "00011110" ++ (L)) (w "11")
    simp only [List.append_assoc,List.nil_append] at hh
    exact hh
  have h2 : run0 table 28 ⟨3, w "00011111100011110" ++ (L), rep (w "110010011") x ++ (w "11")⟩ =
      some ⟨4, w "00011" ++ (L), w "011110010011" ++ (rep (w "110010011") x ++ (w "11"))⟩ := by rfl
  have one3 (A B : List Bool) :
      run0 table 33 ⟨4, w "0" ++ A, w "011110010011" ++ w "110010011" ++ B⟩ =
        some ⟨4, w "0" ++ w "100000011" ++ A, w "011110010011" ++ B⟩ := by rfl
  have h3 : run0 table (33*x) ⟨4, w "00011" ++ (L), w "011110010011" ++ (rep (w "110010011") x ++ (w "11"))⟩ =
      some ⟨4, w "0" ++ (rep (w "100000011") x ++ (w "0011" ++ (L))), w "01111001001111"⟩ := by
    have hh := sweepR table 4 (w "0") (w "011110010011") (w "110010011") (w "100000011") 33 one3 x (w "0011" ++ (L)) (w "11")
    simp only [List.append_assoc,List.nil_append] at hh
    exact hh
  have h4 : run0 table 64 ⟨4, w "0" ++ (rep (w "100000011") x ++ (w "0011" ++ (L))), w "01111001001111"⟩ =
      some ⟨4, w "00000011100000011" ++ (rep (w "100000011") x ++ (w "0011" ++ (L))), []⟩ := by rfl
  have h := join0 (join0 (join0 (join0 (h0) h1) h2) h3) h4
  have hr := rotateWord (w "00000011") (w "1") x
  have he : rep (w "000000111") (x+1) ++ (w "000000110011" ++ L) =
      w "00000011100000011" ++ (rep (w "100000011") x ++ (w "0011" ++ (L))) := by
    simp only [rep,List.append_assoc]
    -- use rotation
    have hh : w "000000111" ++ (w "00000011" ++ (rep (w "100000011") x ++ (w "0011" ++ L))) =
        w "000000111" ++ (rep (w "000000111") x ++ (w "000000110011" ++ L)) := by
      have hh' := congrArg (fun t => w "000000111" ++ (t ++ (w "0011" ++ L))) hr
      simp only [List.append_assoc] at hh'
      exact hh'
    -- exact after rotation
    exact hh.symm
  rw [E, E]
  change run0 table (96+46*x) ⟨4,rep (w "000111111") (x+1) ++ (w "00011110" ++ L),[]⟩ =
      some ⟨4,rep (w "000000111") (x+1) ++ (w "000000110011" ++ L),[]⟩
  rw [he]
  rw [show 96+46*x = 4 + 13*x + 28 + 33*x + 64 by omega]
  simpa only [rep,List.append_assoc] using h

theorem phase1 (x : Nat) (L : List Bool) :
    run0 table (69+32*x)
      (E (rep H (x+1) ++ (w "000000110011" ++ L))) =
      some (E (rep P (x+2) ++ (w "011011" ++ L))) := by
  have h0 : run0 table 4 ⟨4, w "000000111" ++ (rep (w "000000111") x ++ (w "000000110011" ++ (L))), []⟩ =
      some ⟨3, w "000000111" ++ (rep (w "000000111") x ++ (w "000000110011" ++ (L))), w "11"⟩ := by rfl
  have one1 (A B : List Bool) :
      run0 table 11 ⟨3, w "000000111" ++ w "000000111" ++ A, [] ++ B⟩ =
        some ⟨3, w "000000111" ++ A, [] ++ w "110011111" ++ B⟩ := by rfl
  have h1 : run0 table (11*x) ⟨3, w "000000111" ++ (rep (w "000000111") x ++ (w "000000110011" ++ (L))), w "11"⟩ =
      some ⟨3, w "000000111000000110011" ++ (L), rep (w "110011111") x ++ (w "11")⟩ := by
    have hh := sweepL table 3 (w "000000111") ([]) (w "000000111") (w "110011111") 11 one1 x (w "000000110011" ++ (L)) (w "11")
    simp only [List.append_assoc,List.nil_append] at hh
    exact hh
  have h2 : run0 table 23 ⟨3, w "000000111000000110011" ++ (L), rep (w "110011111") x ++ (w "11")⟩ =
      some ⟨4, w "011011" ++ (L), w "011111110011111" ++ (rep (w "110011111") x ++ (w "11"))⟩ := by rfl
  have one3 (A B : List Bool) :
      run0 table 21 ⟨4, w "0" ++ A, w "011111110011111" ++ w "110011111" ++ B⟩ =
        some ⟨4, w "0" ++ w "001111110" ++ A, w "011111110011111" ++ B⟩ := by rfl
  have h3 : run0 table (21*x) ⟨4, w "011011" ++ (L), w "011111110011111" ++ (rep (w "110011111") x ++ (w "11"))⟩ =
      some ⟨4, w "0" ++ (rep (w "001111110") x ++ (w "11011" ++ (L))), w "01111111001111111"⟩ := by
    have hh := sweepR table 4 (w "0") (w "011111110011111") (w "110011111") (w "001111110") 21 one3 x (w "11011" ++ (L)) (w "11")
    simp only [List.append_assoc,List.nil_append] at hh
    exact hh
  have h4 : run0 table 42 ⟨4, w "0" ++ (rep (w "001111110") x ++ (w "11011" ++ (L))), w "01111111001111111"⟩ =
      some ⟨4, w "0001111110001111110" ++ (rep (w "001111110") x ++ (w "11011" ++ (L))), []⟩ := by rfl
  have h := join0 (join0 (join0 (join0 (h0) h1) h2) h3) h4
  have hr := rotateWord (w "0") (w "00111111") x
  have he : rep (w "000111111") (x+2) ++ (w "011011" ++ L) =
      w "0001111110001111110" ++ (rep (w "001111110") x ++ (w "11011" ++ (L))) := by
    simp only [rep,List.append_assoc]
    -- use rotation
    have hh : w "000111111000111111" ++ (w "0" ++ (rep (w "001111110") x ++ (w "11011" ++ L))) =
        w "000111111000111111" ++ (rep (w "000111111") x ++ (w "011011" ++ L)) := by
      have hh' := congrArg (fun t => w "000111111000111111" ++ (t ++ (w "11011" ++ L))) hr
      simp only [List.append_assoc] at hh'
      exact hh'
    -- exact after rotation
    exact hh.symm
  rw [E, E]
  change run0 table (69+32*x) ⟨4,rep (w "000000111") (x+1) ++ (w "000000110011" ++ L),[]⟩ =
      some ⟨4,rep (w "000111111") (x+2) ++ (w "011011" ++ L),[]⟩
  rw [he]
  rw [show 69+32*x = 4 + 11*x + 23 + 21*x + 42 by omega]
  simpa only [rep,List.append_assoc] using h

theorem phase2 (x : Nat) (L : List Bool) :
    run0 table (76+46*x)
      (E (rep P (x+1) ++ (w "011011" ++ L))) =
      some (E (rep H (x+1) ++ (w "0000111111" ++ L))) := by
  have h0 : run0 table 4 ⟨4, w "000111111" ++ (rep (w "000111111") x ++ (w "011011" ++ (L))), []⟩ =
      some ⟨3, w "000111111" ++ (rep (w "000111111") x ++ (w "011011" ++ (L))), w "11"⟩ := by rfl
  have one1 (A B : List Bool) :
      run0 table 13 ⟨3, w "000111111" ++ w "000111111" ++ A, [] ++ B⟩ =
        some ⟨3, w "000111111" ++ A, [] ++ w "110010011" ++ B⟩ := by rfl
  have h1 : run0 table (13*x) ⟨3, w "000111111" ++ (rep (w "000111111") x ++ (w "011011" ++ (L))), w "11"⟩ =
      some ⟨3, w "000111111011011" ++ (L), rep (w "110010011") x ++ (w "11")⟩ := by
    have hh := sweepL table 3 (w "000111111") ([]) (w "000111111") (w "110010011") 13 one1 x (w "011011" ++ (L)) (w "11")
    simp only [List.append_assoc,List.nil_append] at hh
    exact hh
  have h2 : run0 table 36 ⟨3, w "000111111011011" ++ (L), rep (w "110010011") x ++ (w "11")⟩ =
      some ⟨4, w "0111111" ++ (L), w "01010011" ++ (rep (w "110010011") x ++ (w "11"))⟩ := by rfl
  have one3 (A B : List Bool) :
      run0 table 33 ⟨4, w "0" ++ A, w "01010011" ++ w "110010011" ++ B⟩ =
        some ⟨4, w "0" ++ w "001110000" ++ A, w "01010011" ++ B⟩ := by rfl
  have h3 : run0 table (33*x) ⟨4, w "0111111" ++ (L), w "01010011" ++ (rep (w "110010011") x ++ (w "11"))⟩ =
      some ⟨4, w "0" ++ (rep (w "001110000") x ++ (w "111111" ++ (L))), w "0101001111"⟩ := by
    have hh := sweepR table 4 (w "0") (w "01010011") (w "110010011") (w "001110000") 33 one3 x (w "111111" ++ (L)) (w "11")
    simp only [List.append_assoc,List.nil_append] at hh
    exact hh
  have h4 : run0 table 36 ⟨4, w "0" ++ (rep (w "001110000") x ++ (w "111111" ++ (L))), w "0101001111"⟩ =
      some ⟨4, w "0000001110000" ++ (rep (w "001110000") x ++ (w "111111" ++ (L))), []⟩ := by rfl
  have h := join0 (join0 (join0 (join0 (h0) h1) h2) h3) h4
  have hr := rotateWord (w "0000") (w "00111") x
  have he : rep (w "000000111") (x+1) ++ (w "0000111111" ++ L) =
      w "0000001110000" ++ (rep (w "001110000") x ++ (w "111111" ++ (L))) := by
    simp only [rep,List.append_assoc]
    -- use rotation
    have hh : w "000000111" ++ (w "0000" ++ (rep (w "001110000") x ++ (w "111111" ++ L))) =
        w "000000111" ++ (rep (w "000000111") x ++ (w "0000111111" ++ L)) := by
      have hh' := congrArg (fun t => w "000000111" ++ (t ++ (w "111111" ++ L))) hr
      simp only [List.append_assoc] at hh'
      exact hh'
    -- exact after rotation
    exact hh.symm
  rw [E, E]
  change run0 table (76+46*x) ⟨4,rep (w "000111111") (x+1) ++ (w "011011" ++ L),[]⟩ =
      some ⟨4,rep (w "000000111") (x+1) ++ (w "0000111111" ++ L),[]⟩
  rw [he]
  rw [show 76+46*x = 4 + 13*x + 36 + 33*x + 36 by omega]
  simpa only [rep,List.append_assoc] using h

theorem phase3 (x : Nat) (L : List Bool) :
    run0 table (75+32*x)
      (E (rep H (x+1) ++ (w "0000111111100001" ++ L))) =
      some (E (rep P (x+1) ++ (w "0001111000000110001" ++ L))) := by
  have h0 : run0 table 4 ⟨4, w "000000111" ++ (rep (w "000000111") x ++ (w "0000111111100001" ++ (L))), []⟩ =
      some ⟨3, w "000000111" ++ (rep (w "000000111") x ++ (w "0000111111100001" ++ (L))), w "11"⟩ := by rfl
  have one1 (A B : List Bool) :
      run0 table 11 ⟨3, w "000000111" ++ w "000000111" ++ A, [] ++ B⟩ =
        some ⟨3, w "000000111" ++ A, [] ++ w "110011111" ++ B⟩ := by rfl
  have h1 : run0 table (11*x) ⟨3, w "000000111" ++ (rep (w "000000111") x ++ (w "0000111111100001" ++ (L))), w "11"⟩ =
      some ⟨3, w "0000001110000111111100001" ++ (L), rep (w "110011111") x ++ (w "11")⟩ := by
    have hh := sweepL table 3 (w "000000111") ([]) (w "000000111") (w "110011111") 11 one1 x (w "0000111111100001" ++ (L)) (w "11")
    simp only [List.append_assoc,List.nil_append] at hh
    exact hh
  have h2 : run0 table 36 ⟨3, w "0000001110000111111100001" ++ (L), rep (w "110011111") x ++ (w "11")⟩ =
      some ⟨2, w "0000000110001" ++ (L), w "111110011111" ++ (rep (w "110011111") x ++ (w "11"))⟩ := by rfl
  have one3 (A B : List Bool) :
      run0 table 21 ⟨2, w "0" ++ A, w "111110011111" ++ w "110011111" ++ B⟩ =
        some ⟨2, w "0" ++ w "110001111" ++ A, w "111110011111" ++ B⟩ := by rfl
  have h3 : run0 table (21*x) ⟨2, w "0000000110001" ++ (L), w "111110011111" ++ (rep (w "110011111") x ++ (w "11"))⟩ =
      some ⟨2, w "0" ++ (rep (w "110001111") x ++ (w "000000110001" ++ (L))), w "11111001111111"⟩ := by
    have hh := sweepR table 2 (w "0") (w "111110011111") (w "110011111") (w "110001111") 21 one3 x (w "000000110001" ++ (L)) (w "11")
    simp only [List.append_assoc,List.nil_append] at hh
    exact hh
  have h4 : run0 table 35 ⟨2, w "0" ++ (rep (w "110001111") x ++ (w "000000110001" ++ (L))), w "11111001111111"⟩ =
      some ⟨4, w "0001111110001111" ++ (rep (w "110001111") x ++ (w "000000110001" ++ (L))), []⟩ := by rfl
  have h := join0 (join0 (join0 (join0 (h0) h1) h2) h3) h4
  have hr := rotateWord (w "0001111") (w "11") x
  have he : rep (w "000111111") (x+1) ++ (w "0001111000000110001" ++ L) =
      w "0001111110001111" ++ (rep (w "110001111") x ++ (w "000000110001" ++ (L))) := by
    simp only [rep,List.append_assoc]
    -- use rotation
    have hh : w "000111111" ++ (w "0001111" ++ (rep (w "110001111") x ++ (w "000000110001" ++ L))) =
        w "000111111" ++ (rep (w "000111111") x ++ (w "0001111000000110001" ++ L)) := by
      have hh' := congrArg (fun t => w "000111111" ++ (t ++ (w "000000110001" ++ L))) hr
      simp only [List.append_assoc] at hh'
      exact hh'
    -- exact after rotation
    exact hh.symm
  rw [E, E]
  change run0 table (75+32*x) ⟨4,rep (w "000000111") (x+1) ++ (w "0000111111100001" ++ L),[]⟩ =
      some ⟨4,rep (w "000111111") (x+1) ++ (w "0001111000000110001" ++ L),[]⟩
  rw [he]
  rw [show 75+32*x = 4 + 11*x + 36 + 21*x + 35 by omega]
  simpa only [rep,List.append_assoc] using h

theorem phase4 (x : Nat) (L : List Bool) :
    run0 table (141+32*x)
      (E (rep H (x+1) ++ (w "000011111100000110001" ++ L))) =
      some (E (rep P (x+1) ++ (w "000111101000010000111101" ++ L))) := by
  have h0 : run0 table 4 ⟨4, w "000000111" ++ (rep (w "000000111") x ++ (w "000011111100000110001" ++ (L))), []⟩ =
      some ⟨3, w "000000111" ++ (rep (w "000000111") x ++ (w "000011111100000110001" ++ (L))), w "11"⟩ := by rfl
  have one1 (A B : List Bool) :
      run0 table 11 ⟨3, w "000000111" ++ w "000000111" ++ A, [] ++ B⟩ =
        some ⟨3, w "000000111" ++ A, [] ++ w "110011111" ++ B⟩ := by rfl
  have h1 : run0 table (11*x) ⟨3, w "000000111" ++ (rep (w "000000111") x ++ (w "000011111100000110001" ++ (L))), w "11"⟩ =
      some ⟨3, w "000000111000011111100000110001" ++ (L), rep (w "110011111") x ++ (w "11")⟩ := by
    have hh := sweepL table 3 (w "000000111") ([]) (w "000000111") (w "110011111") 11 one1 x (w "000011111100000110001" ++ (L)) (w "11")
    simp only [List.append_assoc,List.nil_append] at hh
    exact hh
  have h2 : run0 table 102 ⟨3, w "000000111000011111100000110001" ++ (L), rep (w "110011111") x ++ (w "11")⟩ =
      some ⟨2, w "001000010000111101" ++ (L), w "111110011111" ++ (rep (w "110011111") x ++ (w "11"))⟩ := by rfl
  have one3 (A B : List Bool) :
      run0 table 21 ⟨2, w "0" ++ A, w "111110011111" ++ w "110011111" ++ B⟩ =
        some ⟨2, w "0" ++ w "110001111" ++ A, w "111110011111" ++ B⟩ := by rfl
  have h3 : run0 table (21*x) ⟨2, w "001000010000111101" ++ (L), w "111110011111" ++ (rep (w "110011111") x ++ (w "11"))⟩ =
      some ⟨2, w "0" ++ (rep (w "110001111") x ++ (w "01000010000111101" ++ (L))), w "11111001111111"⟩ := by
    have hh := sweepR table 2 (w "0") (w "111110011111") (w "110011111") (w "110001111") 21 one3 x (w "01000010000111101" ++ (L)) (w "11")
    simp only [List.append_assoc,List.nil_append] at hh
    exact hh
  have h4 : run0 table 35 ⟨2, w "0" ++ (rep (w "110001111") x ++ (w "01000010000111101" ++ (L))), w "11111001111111"⟩ =
      some ⟨4, w "0001111110001111" ++ (rep (w "110001111") x ++ (w "01000010000111101" ++ (L))), []⟩ := by rfl
  have h := join0 (join0 (join0 (join0 (h0) h1) h2) h3) h4
  have hr := rotateWord (w "0001111") (w "11") x
  have he : rep (w "000111111") (x+1) ++ (w "000111101000010000111101" ++ L) =
      w "0001111110001111" ++ (rep (w "110001111") x ++ (w "01000010000111101" ++ (L))) := by
    simp only [rep,List.append_assoc]
    -- use rotation
    have hh : w "000111111" ++ (w "0001111" ++ (rep (w "110001111") x ++ (w "01000010000111101" ++ L))) =
        w "000111111" ++ (rep (w "000111111") x ++ (w "000111101000010000111101" ++ L)) := by
      have hh' := congrArg (fun t => w "000111111" ++ (t ++ (w "01000010000111101" ++ L))) hr
      simp only [List.append_assoc] at hh'
      exact hh'
    -- exact after rotation
    exact hh.symm
  rw [E, E]
  change run0 table (141+32*x) ⟨4,rep (w "000000111") (x+1) ++ (w "000011111100000110001" ++ L),[]⟩ =
      some ⟨4,rep (w "000111111") (x+1) ++ (w "000111101000010000111101" ++ L),[]⟩
  rw [he]
  rw [show 141+32*x = 4 + 11*x + 102 + 21*x + 35 by omega]
  simpa only [rep,List.append_assoc] using h


/-- Two round trips add two P packets and one Q packet, with the
    remaining left suffix untouched. -/
theorem epoch (x : Nat) (L : List Bool) :
    run0 table (1010+312*x)
      (E (rep P (x+1) ++ (w "00011110100001" ++ L))) =
      some (E (rep P (x+3) ++ (w "00011110100001" ++ (Q ++ L)))) := by
  have h0 := phase0 x (w "100001" ++ L)
  have h1 := phase1 x (w "100001" ++ L)
  have h2 := phase2 (x+1) (w "100001" ++ L)
  have h3 := phase3 (x+1) L
  have h4 := phase0 (x+1) (w "00000110001" ++ L)
  have h5 := phase1 (x+1) (w "00000110001" ++ L)
  have h6 := phase2 (x+2) (w "00000110001" ++ L)
  have h7 := phase4 (x+2) L
  have h := join0 (join0 (join0 (join0 (join0 (join0 (join0 h0 h1) h2) h3) h4) h5) h6) h7
  rw [show 1010+312*x =
    (96+46*x)+(69+32*x)+(76+46*(x+1))+(75+32*(x+1))+
    (96+46*(x+1))+(69+32*(x+1))+(76+46*(x+2))+(141+32*(x+2)) by omega]
  exact h

def family (k : Nat) : Z0 :=
  E (rep P (2*k+5) ++ (w "00011110100001" ++ (rep Q (k+1) ++ w "00000011001111")))

def cost (k : Nat) : Nat := 2258+624*k

theorem first : run0 table 2989 ⟨0,[],[]⟩ = some (family 0) := by rfl

theorem positive (k : Nat) : 0 < cost k := by unfold cost; omega

theorem growth (k : Nat) :
    run0 table (cost k) (family k) = some (family (k+1)) := by
  have h := epoch (2*k+4) (rep Q (k+1) ++ w "00000011001111")
  unfold cost family
  rw [show 2258+624*k=1010+312*(2*k+4) by omega]
  rw [show 2*k+5=2*k+4+1 by omega, show 2*(k+1)+5=2*k+4+3 by omega]
  exact h

#print axioms first
#print axioms epoch
#print axioms growth

open BB6Coverage.FAR BB6.Agent13BlankDelay

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 2989 cost first positive growth m hm

theorem table_match : table = fromCodes [7,6,11,14,13,19,14,17,9,20,0,24] := by
  funext s
  rcases s with ⟨q,b⟩
  have hc : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
    have h := q.isLt
    simp only [Fin.ext_iff]
    omega
  rcases hc with h|h|h|h|h|h <;> subst q <;> cases b <;> rfl

theorem weighted_codes : Cover (WeightedBound 0)
    (fromCodes [7,6,11,14,13,19,14,17,9,20,0,24]) := by
  rw [←table_match]
  apply Cover.leaf
  intro m hm
  exact weighted_never 0 m (never m hm)

#print axioms never
#print axioms weighted_codes
end BB6.Agent9Raw55OLF0LA1660
