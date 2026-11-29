import PaddedMacroCounter
import FARCheck
import WeightedTNF
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent43.Raw54RootOneRF.RunLengthPump
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay BB6Coverage.Agent50Zipper

def p : PartialMachine := FAR.fromCodes [7,13,11,17,13,24,14,16,3,23,14,20]
-- 1RB0RD_1RC0RE_0RD---_1LD0LE_1RA1RF_1LD0LF

abbrev F : List Bool := [true]
abbrev H : List Bool := [true,true,true,true,true]
abbrev P : List Bool := [true,true,true,true,true,false,false]
abbrev S : List Bool := [true,true,false,false]
abbrev Q : List Bool := [true,true,true,true,true,true,true,true,true,false,false]
abbrev Q13 : List Bool := [true,true,true,true,true,true,true,true,true,true,true,true,true,false,false]
abbrev U : List Bool := [true,true,true,false,false,true,true,false,false]
abbrev D : List Bool := [true,true,false,false]
abbrev J : List Bool := [true,true,true,false,false,true,true,true,true,true,true,false,false]
abbrev WU : List Bool := [false,true,true,true,false,true,true,true,true]
abbrev WV : List Bool := [false,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true]
abbrev T0 : List Bool := [true,true,true,true,false,false,true,false,false,true]
abbrev T1 : List Bool := [true,true,true,false,false,true,true,true,true,true,true,true,true,true,true,false,false,true]
abbrev T2 : List Bool := [true,true,true,false,false,true,true,true,true,true,true,false,false,false,false,true,true,false,false,true]
abbrev E1 : List Bool := [false,false,true,true,false,false,true]
abbrev T1pre : List Bool := [true,true,true,false,false,true,true,true,true,true,true,true,true,true,true,false,false]
abbrev V : List Bool := J++D
abbrev ZB : List Bool := D++J
abbrev zeros (n : Nat) : List Bool := List.replicate n false
theorem zeros_add (a b : Nat) : zeros (a+b) = zeros a ++ zeros b := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show a+1+b=a+b+1 by omega]
    simp only [List.replicate_succ,List.cons_append,ih]
abbrev C (L R : List Bool) : Z0 := ⟨0,false::L,R⟩

-- All rules are exact finite runs for arbitrary unmodified tails.
theorem setup (L R : List Bool) : run0 p 34 (C (H++zeros 2++L) (P++R)) = some (C (F++L) (S++U++R)) := by rfl
theorem scanU (L R : List Bool) : run0 p 15 (C (F++L) (S++U++R)) = some (C (F++WU++L) (S++R)) := by rfl
theorem scanV (L R : List Bool) : run0 p 41 (C (F++L) (S++V++R)) = some (C (F++WV++L) (S++R)) := by rfl
theorem popU (L R : List Bool) : run0 p 43 (C (H++WU++L) (P++R)) = some (C (H++L) (P++U++R)) := by rfl
theorem popV (L R : List Bool) : run0 p 75 (C (H++WV++L) (Q++R)) = some (C (H++L) (Q++ZB++R)) := by rfl
theorem switch (L R : List Bool) : run0 p 43 (C (H++WU++L) (Q++R)) = some (C (H++L) (P++J++R)) := by rfl
theorem specialV (L R : List Bool) : run0 p 75 (C (H++WV++L) (Q13++R)) = some (C (H++L) (Q++D++T1pre++R)) := by rfl
theorem turn0 (L R : List Bool) : run0 p 98 (C (F++L) (S++T0++zeros 6++R)) = some (C (H++L) (Q13++[true]++R)) := by rfl
theorem turn1 (L R : List Bool) : run0 p 84 (C (F++L) (S++T1++R)) = some (C (H++L) (Q++E1++R)) := by rfl
theorem turn2 (L R : List Bool) : run0 p 160 (C (F++L) (S++T2++zeros 5++R)) = some (C (H++L) (Q++D++T0++R)) := by rfl

theorem scansU (n : Nat) (L R : List Bool) : run0 p (15*n) (C (F++L) (S++rep U n++R)) = some (C (F++rep WU n++L) (S++R)) := by
  exact sweepR p 0 (false::F) S U WU 15 scanU n L R
theorem scansV (n : Nat) (L R : List Bool) : run0 p (41*n) (C (F++L) (S++rep V n++R)) = some (C (F++rep WV n++L) (S++R)) := by
  exact sweepR p 0 (false::F) S V WV 41 scanV n L R
theorem popsU (n : Nat) (L R : List Bool) : run0 p (43*n) (C (H++rep WU n++L) (P++R)) = some (C (H++L) (P++rep U n++R)) := by
  exact sweepL p 0 (false::H) P WU U 43 popU n L R
theorem popsV (n : Nat) (L R : List Bool) : run0 p (75*n) (C (H++rep WV n++L) (Q++R)) = some (C (H++L) (Q++rep ZB n++R)) := by
  exact sweepL p 0 (false::H) Q WV ZB 75 popV n L R

theorem rotateBlocks (n : Nat) : J++rep ZB n = rep V n++J := by
  induction n with
  | zero => simp only [rep,List.append_nil,List.nil_append]
  | succ n ih =>
    simp only [rep, V,ZB,List.append_assoc]
    rw [← List.append_assoc J D (J++rep (D++J) n), ← List.append_assoc (J++D) J (rep (D++J) n)]
    change (J++D)++(J++rep ZB n) = (J++D)++(rep V n++J)
    rw [ih]

theorem forward (n : Nat) (L R : List Bool) :
    run0 p (124+41*n) (C (H++zeros 2++L) (P++rep U 5++rep V n++R)) =
      some (C (F++rep WV n++rep WU 6++L) (S++R)) := by
  have a := setup L (rep U 5++rep V n++R)
  have b := scansU 6 L (rep V n++R)
  have ab := join0 a (by simpa only [rep,List.append_assoc] using b)
  have c := scansV n (rep WU 6++L) R
  have h := join0 ab c
  simpa only [List.append_assoc] using h

theorem backward (n : Nat) (L R : List Bool) :
    run0 p (75*n+258) (C (H++rep WV n++rep WU 6++L) (Q++R)) =
      some (C (H++L) (P++rep U 5++rep V n++J++R)) := by
  have a := popsV n (rep WU 6++L) R
  have b := switch (rep WU 5++L) (rep ZB n++R)
  have ab := join0 a (by simpa only [rep,List.append_assoc] using b)
  have c := popsU 5 L (J++rep ZB n++R)
  have h := join0 ab c
  have hh : J++(rep ZB n++R) = rep V n++J++R := by
    rw [← List.append_assoc,rotateBlocks]
  rw [show 75*n+258=(75*n+43)+(43*5) by omega]
  simpa only [List.append_assoc,hh] using h

theorem repV_snoc (n : Nat) : rep V n++J++D = rep V (n+1) := by
  rw [List.append_assoc]
  exact rep_snoc V n

theorem phase0 (n : Nat) (L R : List Bool) :
    run0 p (480+116*(n+1))
      (C (H++zeros 2++L) (P++rep U 5++rep V (n+1)++T0++zeros 6++R)) =
      some (C (H++L) (P++rep U 5++rep V (n+1)++T1++R)) := by
  have a := forward (n+1) L (T0++zeros 6++R)
  have b := turn0 (rep WV (n+1)++rep WU 6++L) R
  have ab := join0 a (by simpa only [List.append_assoc] using b)
  have c := specialV (rep WV n++rep WU 6++L) ([true]++R)
  have c' : run0 p 75 (C (H++(rep WV (n+1)++(rep WU 6++L))) (Q13++([true]++R))) =
      some (C (H++rep WV n++rep WU 6++L) (Q++(D++T1++R))) := by
    have he : T1pre++[true] = T1 := rfl
    rw [← he]
    simpa only [rep,List.append_assoc] using c
  have abc := join0 ab c'
  have d := backward n L (D++T1++R)
  have abcd := join0 abc d
  have h : rep V n++(J++(D++(T1++R))) = rep V (n+1)++(T1++R) := by
    rw [← List.append_assoc J D (T1++R), ← List.append_assoc (rep V n) (J++D) (T1++R),rep_snoc V n]
    rfl
  rw [show 480+116*(n+1) = ((124+41*(n+1))+98)+75+(75*n+258) by omega]
  simpa only [List.append_assoc,h] using abcd

theorem phase1 (n : Nat) (L R : List Bool) :
    run0 p (466+116*n)
      (C (H++zeros 2++L) (P++rep U 5++rep V n++T1++R)) =
      some (C (H++L) (P++rep U 5++rep V n++T2++R)) := by
  have a := forward n L (T1++R)
  have b := turn1 (rep WV n++rep WU 6++L) R
  have ab := join0 a (by simpa only [List.append_assoc] using b)
  have c := backward n L (E1++R)
  have h := join0 ab (by simpa only [List.append_assoc] using c)
  rw [show 466+116*n = (124+41*n)+84+(75*n+258) by omega]
  have he : J++E1 = T2 := rfl
  simpa only [← List.append_assoc J E1 R,he,List.append_assoc] using h

theorem phase2 (n : Nat) (L R : List Bool) :
    run0 p (542+116*n)
      (C (H++zeros 2++L) (P++rep U 5++rep V n++T2++zeros 5++R)) =
      some (C (H++L) (P++rep U 5++rep V (n+1)++T0++R)) := by
  have a := forward n L (T2++zeros 5++R)
  have b := turn2 (rep WV n++rep WU 6++L) R
  have ab := join0 a (by simpa only [List.append_assoc] using b)
  have c := backward n L (D++T0++R)
  have abc := join0 ab (by simpa only [List.append_assoc] using c)
  have h : rep V n++(J++(D++(T0++R))) = rep V (n+1)++(T0++R) := by
    rw [← List.append_assoc J D (T0++R), ← List.append_assoc (rep V n) (J++D) (T0++R),rep_snoc V n]
    rfl
  rw [show 542+116*n = (124+41*n)+160+(75*n+258) by omega]
  simpa only [List.append_assoc,h] using abc

theorem epoch (n : Nat) (L R : List Bool) :
    run0 p (1488+348*(n+1))
      (C (H++zeros 6++L) (P++rep U 5++rep V (n+1)++T0++zeros 11++R)) =
      some (C (H++L) (P++rep U 5++rep V (n+2)++T0++R)) := by
  have a := phase0 n (zeros 4++L) (zeros 5++R)
  have b := phase1 (n+1) (zeros 2++L) (zeros 5++R)
  have ab := join0 a b
  have c := phase2 (n+1) L R
  have h := join0 ab (by simpa only [List.append_assoc] using c)
  rw [show 1488+348*(n+1) = (480+116*(n+1))+(466+116*(n+1))+(542+116*(n+1)) by omega]
  rw [show zeros 6 = zeros 2 ++ zeros 4 by rfl, show zeros 11 = zeros 6 ++ zeros 5 by rfl]
  simpa only [List.append_assoc] using h

def bits (s : String) : List Bool := s.toList.map (· == '1')
private theorem seed_0 (L R : List Bool) : run0 p 100 ⟨0,bits "00000000000000000000000000000000000"++L,bits "00000000000000000000000000000000000000000000000000"++R⟩ = some ⟨3,bits "111011011101111000000000000000000000000000000"++L,bits "1100000000000000000000000000000000000000"++R⟩ := by rfl
private theorem seed_1 (L R : List Bool) : run0 p 100 ⟨3,bits "111011011101111000000000000000000000000000000"++L,bits "1100000000000000000000000000000000000000"++R⟩ = some ⟨0,bits "01110111011110000000000000000000000000000"++L,bits "10100100000000000000000000000000000000000000"++R⟩ := by rfl
private theorem seed_2 (L R : List Bool) : run0 p 100 ⟨0,bits "01110111011110000000000000000000000000000"++L,bits "10100100000000000000000000000000000000000000"++R⟩ = some ⟨5,bits "1101111110000000000000000000000000000"++L,bits "110011111111100100000000000000000000000000000000"++R⟩ := by rfl
private theorem seed_3 (L R : List Bool) : run0 p 100 ⟨5,bits "1101111110000000000000000000000000000"++L,bits "110011111111100100000000000000000000000000000000"++R⟩ = some ⟨5,bits "0111110111100000000000000000000000000"++L,bits "001110000111100100000000000000000000000000000000"++R⟩ := by rfl
private theorem seed_4 (L R : List Bool) : run0 p 100 ⟨5,bits "0111110111100000000000000000000000000"++L,bits "001110000111100100000000000000000000000000000000"++R⟩ = some ⟨4,bits "1011101111011101111000000000000000000000000"++L,bits "011110000100000000000000000000000000000000"++R⟩ := by rfl
private theorem seed_5 (L R : List Bool) : run0 p 100 ⟨4,bits "1011101111011101111000000000000000000000000"++L,bits "011110000100000000000000000000000000000000"++R⟩ = some ⟨4,bits "00000000000000000000000"++L,bits "01100111001100111001100110000100000000000000000000000000000000"++R⟩ := by rfl
private theorem seed_6 (L R : List Bool) : run0 p 100 ⟨4,bits "00000000000000000000000"++L,bits "01100111001100111001100110000100000000000000000000000000000000"++R⟩ = some ⟨3,bits "1011110111011110000000000000000000000"++L,bits "111110011100110100000000000000000000000000000000"++R⟩ := by rfl
private theorem seed_7 (L R : List Bool) : run0 p 100 ⟨3,bits "1011110111011110000000000000000000000"++L,bits "111110011100110100000000000000000000000000000000"++R⟩ = some ⟨0,bits "011101110111100000000000000000000"++L,bits "1011100110011100110100000000000000000000000000000000"++R⟩ := by rfl
private theorem seed_8 (L R : List Bool) : run0 p 100 ⟨0,bits "011101110111100000000000000000000"++L,bits "1011100110011100110100000000000000000000000000000000"++R⟩ = some ⟨4,bits "0111101110111101110111100000000000000000000"++L,bits "011111001111100100000000000000000000000000"++R⟩ := by rfl
private theorem seed_9 (L R : List Bool) : run0 p 100 ⟨4,bits "0111101110111101110111100000000000000000000"++L,bits "011111001111100100000000000000000000000000"++R⟩ = some ⟨4,bits "11100000000000000000000"++L,bits "01110011001110011001110011001111100100000000000000000000000000"++R⟩ := by rfl
private theorem seed_10 (L R : List Bool) : run0 p 100 ⟨4,bits "11100000000000000000000"++L,bits "01110011001110011001110011001111100100000000000000000000000000"++R⟩ = some ⟨5,bits "011111011101111011101111011101111000000000000000000"++L,bits "1000000100000000000000000000000000"++R⟩ := by rfl
private theorem seed_11 (L R : List Bool) : run0 p 100 ⟨5,bits "011111011101111011101111011101111000000000000000000"++L,bits "1000000100000000000000000000000000"++R⟩ = some ⟨4,bits "011101111000000000000000000"++L,bits "0111111001100111001100111000000100000000000000000000000000"++R⟩ := by rfl
private theorem seed_12 (L R : List Bool) : run0 p 100 ⟨4,bits "011101111000000000000000000"++L,bits "0111111001100111001100111000000100000000000000000000000000"++R⟩ = some ⟨0,bits "010111011110111011110111011110000000000000000"++L,bits "1100111000000100000000000000000000000000"++R⟩ := by rfl
private theorem seed_13 (L R : List Bool) : run0 p 100 ⟨0,bits "010111011110111011110111011110000000000000000"++L,bits "1100111000000100000000000000000000000000"++R⟩ = some ⟨3,bits "111110111011110111011110000000000000000"++L,bits "1100110011100110010100000000000000000000000000"++R⟩ := by rfl
private theorem seed_14 (L R : List Bool) : run0 p 100 ⟨3,bits "111110111011110111011110000000000000000"++L,bits "1100110011100110010100000000000000000000000000"++R⟩ = some ⟨0,bits "01000000000000000"++L,bits "11111100110011100110011100110011100110010100000000000000000000000000"++R⟩ := by rfl
private theorem seed_15 (L R : List Bool) : run0 p 100 ⟨0,bits "01000000000000000"++L,bits "11111100110011100110011100110011100110010100000000000000000000000000"++R⟩ = some ⟨3,bits "11101110111101110111101110111101110111100000000000000"++L,bits "11110000000000000000000000000000"++R⟩ := by rfl
private theorem seed_16 (L R : List Bool) : run0 p 100 ⟨3,bits "11101110111101110111101110111101110111100000000000000"++L,bits "11110000000000000000000000000000"++R⟩ = some ⟨3,bits "111110111101110111100000000000000"++L,bits "1001110011001110011001110000000000000000000000000000"++R⟩ := by rfl
private theorem seed_17 (L R : List Bool) : run0 p 100 ⟨3,bits "111110111101110111100000000000000"++L,bits "1001110011001110011001110000000000000000000000000000"++R⟩ = some ⟨0,bits "1101111000000000000"++L,bits "110011001110011001110011001110011001110000000000000000000000000000"++R⟩ := by rfl
private theorem seed_18 (L R : List Bool) : run0 p 100 ⟨0,bits "1101111000000000000"++L,bits "110011001110011001110011001110011001110000000000000000000000000000"++R⟩ = some ⟨1,bits "1111111011101111011101111011101111011101111000000000000"++L,bits "111100100000000000000000000000"++R⟩ := by rfl
private theorem seed_19 (L R : List Bool) : run0 p 100 ⟨1,bits "1111111011101111011101111011101111011101111000000000000"++L,bits "111100100000000000000000000000"++R⟩ = some ⟨3,bits "111011101111011101111000000000000"++L,bits "1111001100111001100111001100100000000000000000000000"++R⟩ := by rfl
private theorem seed_20 (L R : List Bool) : run0 p 100 ⟨3,bits "111011101111011101111000000000000"++L,bits "1111001100111001100111001100100000000000000000000000"++R⟩ = some ⟨3,bits "1100000000000"++L,bits "100111001100111001100111001100111001100111001100100000000000000000000000"++R⟩ := by rfl
private theorem seed_21 (L R : List Bool) : run0 p 100 ⟨3,bits "1100000000000"++L,bits "100111001100111001100111001100111001100111001100100000000000000000000000"++R⟩ = some ⟨0,bits "011111110111011110111011110111011110111011110111011110000000000"++L,bits "1000000000000000000000"++R⟩ := by rfl
private theorem seed_22 (L R : List Bool) : run0 p 100 ⟨0,bits "011111110111011110111011110111011110111011110111011110000000000"++L,bits "1000000000000000000000"++R⟩ = some ⟨3,bits "11111011110111011110111011110111011110000000000"++L,bits "10011100110011111110010000000000000000"++R⟩ := by rfl
private theorem seed_23 (L R : List Bool) : run0 p 100 ⟨3,bits "11111011110111011110111011110111011110000000000"++L,bits "10011100110011111110010000000000000000"++R⟩ = some ⟨0,bits "0111110111011110000000000"++L,bits "111110011100110011100110011100110011111110010000000000000000"++R⟩ := by rfl
private theorem seed_24 (L R : List Bool) : run0 p 100 ⟨0,bits "0111110111011110000000000"++L,bits "111110011100110011100110011100110011111110010000000000000000"++R⟩ = some ⟨4,bits "00111101110111100000000"++L,bits "11100110011100110011100110011100110011111110010000000000000000"++R⟩ := by rfl
private theorem seed_25 (L R : List Bool) : run0 p 100 ⟨4,bits "00111101110111100000000"++L,bits "11100110011100110011100110011100110011111110010000000000000000"++R⟩ = some ⟨4,bits "01110111101110111101110111101110111101110111100000000"++L,bits "01111110000110010000000000000000"++R⟩ := by rfl
private theorem seed_26 (L R : List Bool) : run0 p 100 ⟨4,bits "01110111101110111101110111101110111101110111100000000"++L,bits "01111110000110010000000000000000"++R⟩ = some ⟨4,bits "110111101110111101110111100000000"++L,bits "0111001110011001110011001110000110010000000000000000"++R⟩ := by rfl
private theorem seed_27 (L R : List Bool) : run0 p 100 ⟨4,bits "110111101110111101110111100000000"++L,bits "0111001110011001110011001110000110010000000000000000"++R⟩ = some ⟨4,bits "1111100000000"++L,bits "010011001110011001110011001110011001110011001110000110010000000000000000"++R⟩ := by rfl
private theorem seed_28 (L R : List Bool) : run0 p 100 ⟨4,bits "1111100000000"++L,bits "010011001110011001110011001110011001110011001110000110010000000000000000"++R⟩ = some ⟨1,bits "111101111011101111011101111011101111011101111000000"++L,bits "0011001110000110010000000000000000"++R⟩ := by rfl
private theorem seed_29 (L R : List Bool) : run0 p 100 ⟨1,bits "111101111011101111011101111011101111011101111000000"++L,bits "0011001110000110010000000000000000"++R⟩ = some ⟨4,bits "101111011101111011101111011101111011101111011101111000000"++L,bits "0111100111100100100000000000"++R⟩ := by rfl
private theorem seed_30 (L R : List Bool) : run0 p 100 ⟨4,bits "101111011101111011101111011101111011101111011101111000000"++L,bits "0111100111100100100000000000"++R⟩ = some ⟨4,bits "1111011101111011101111011101111000000"++L,bits "011001100111001100111001100111100100100000000000"++R⟩ := by rfl
private theorem seed_31 (L R : List Bool) : run0 p 100 ⟨4,bits "1111011101111011101111011101111000000"++L,bits "011001100111001100111001100111100100100000000000"++R⟩ = some ⟨1,bits "11111101111000000"++L,bits "11111001100111001100111001100111001100111001100111100100100000000000"++R⟩ := by rfl
private theorem seed_32 (L R : List Bool) : run0 p 100 ⟨1,bits "11111101111000000"++L,bits "11111001100111001100111001100111001100111001100111100100100000000000"++R⟩ = some ⟨4,bits "10110111011110111011110111011110000"++L,bits "00111001100111001100111001100111100100100000000000"++R⟩ := by rfl
private theorem seed_33 (L R : List Bool) : run0 p 100 ⟨4,bits "10110111011110111011110111011110000"++L,bits "00111001100111001100111001100111100100100000000000"++R⟩ = some ⟨5,bits "1101111111111111011110111011110111011110111011110111011110111011110111011110000"++L,bits "100000"++R⟩ := by rfl
private theorem seed_34 (L R : List Bool) : run0 p 100 ⟨5,bits "1101111111111111011110111011110111011110111011110111011110111011110111011110000"++L,bits "100000"++R⟩ = some ⟨4,bits "110111011110111011110111011110111011110111011110000"++L,bits "0111100110011100111111111100100000"++R⟩ := by rfl
private theorem seed_35 (L R : List Bool) : run0 p 100 ⟨4,bits "110111011110111011110111011110111011110111011110000"++L,bits "0111100110011100111111111100100000"++R⟩ = some ⟨4,bits "1111011110111011110111011110000"++L,bits "010011100110011100110011100110011100111111111100100000"++R⟩ := by rfl
private theorem seed_36 (L R : List Bool) : run0 p 100 ⟨4,bits "1111011110111011110111011110000"++L,bits "010011100110011100110011100110011100111111111100100000"++R⟩ = some ⟨1,bits "11111110000"++L,bits "11110011100110011100110011100110011100110011100110011100111111111100100000"++R⟩ := by rfl
private theorem seed_37 (L R : List Bool) : run0 p 100 ⟨1,bits "11111110000"++L,bits "11110011100110011100110011100110011100110011100110011100111111111100100000"++R⟩ = some ⟨1,bits "1111101110111101110111101110111101110111100"++L,bits "011100110011100110011100111111111100100000"++R⟩ := by rfl
private theorem seed_38 (L R : List Bool) : run0 p 100 ⟨1,bits "1111101110111101110111101110111101110111100"++L,bits "011100110011100110011100111111111100100000"++R⟩ = some ⟨4,bits "110111101110111101110111101110111101110111101110111101110111100"++L,bits "0111111100001100100000"++R⟩ := by rfl
private theorem seed_39 (L R : List Bool) : run0 p 100 ⟨4,bits "110111101110111101110111101110111101110111101110111101110111100"++L,bits "0111111100001100100000"++R⟩ = some ⟨4,bits "1111101110111101110111101110111101110111100"++L,bits "010011001110011001110011111100001100100000"++R⟩ := by rfl
private theorem seed_40 (L R : List Bool) : run0 p 100 ⟨4,bits "1111101110111101110111101110111101110111100"++L,bits "010011001110011001110011111100001100100000"++R⟩ = some ⟨3,bits "101110111101110111100"++L,bits "1111110011001110011001110011001110011001110011111100001100100000"++R⟩ := by rfl
private theorem seed_41 (L R : List Bool) : run0 p 100 ⟨3,bits "101110111101110111100"++L,bits "1111110011001110011001110011001110011001110011111100001100100000"++R⟩ = some ⟨1,bits "111"++L,bits "1001110011001110011001110011001110011001110011001110011001110011111100001100100000"++R⟩ := by rfl
private theorem seed_42 (L R : List Bool) : run0 p 100 ⟨1,bits "111"++L,bits "1001110011001110011001110011001110011001110011001110011001110011111100001100100000"++R⟩ = some ⟨4,bits "0101111011101111011101111011101111011101111011101111011101111"++L,bits "010011111100001100100000"++R⟩ := by rfl
private theorem seed_43 (L R : List Bool) : run0 p 100 ⟨4,bits "0101111011101111011101111011101111011101111011101111011101111"++L,bits "010011111100001100100000"++R⟩ = some ⟨5,bits "110111110111111101111011101111011101111011101111011101111011101111011101111"++L,bits "1111001001"++R⟩ := by rfl
private theorem seed_44 (L R : List Bool) : run0 p 100 ⟨5,bits "110111110111111101111011101111011101111011101111011101111011101111011101111"++L,bits "1111001001"++R⟩ = some ⟨5,bits "011111011101111011101111011101111011101111011101111"++L,bits "1001100111001111110011001111001001"++R⟩ := by rfl
private theorem seed_45 (L R : List Bool) : run0 p 100 ⟨5,bits "011111011101111011101111011101111011101111011101111"++L,bits "1001100111001111110011001111001001"++R⟩ = some ⟨4,bits "011101111011101111011101111"++L,bits "0111111001100111001100111001100111001111110011001111001001"++R⟩ := by rfl
private theorem seed_46 (L R : List Bool) : run0 p 100 ⟨4,bits "011101111011101111011101111"++L,bits "0111111001100111001100111001100111001111110011001111001001"++R⟩ = some ⟨4,bits "1101111"++L,bits "011100111001100111001100111001100111001100111001100111001111110011001111001001"++R⟩ := by rfl
private theorem seed_47 (L R : List Bool) : run0 p 7 ⟨4,bits "1101111"++L,bits "011100111001100111001100111001100111001100111001100111001111110011001111001001"++R⟩ = some ⟨0,bits "011111"++L,bits "1111100111001100111001100111001100111001100111001100111001111110011001111001001"++R⟩ := by rfl
theorem seed (L R : List Bool) : run0 p 4707 ⟨0,zeros 35++L,zeros 50++R⟩ =
    some (C (H++L) (P++rep U 5++rep V 1++T0++R)) := by
  have h0 := seed_0 L R
  have h1 := join0 h0 (seed_1 L R)
  have h2 := join0 h1 (seed_2 L R)
  have h3 := join0 h2 (seed_3 L R)
  have h4 := join0 h3 (seed_4 L R)
  have h5 := join0 h4 (seed_5 L R)
  have h6 := join0 h5 (seed_6 L R)
  have h7 := join0 h6 (seed_7 L R)
  have h8 := join0 h7 (seed_8 L R)
  have h9 := join0 h8 (seed_9 L R)
  have h10 := join0 h9 (seed_10 L R)
  have h11 := join0 h10 (seed_11 L R)
  have h12 := join0 h11 (seed_12 L R)
  have h13 := join0 h12 (seed_13 L R)
  have h14 := join0 h13 (seed_14 L R)
  have h15 := join0 h14 (seed_15 L R)
  have h16 := join0 h15 (seed_16 L R)
  have h17 := join0 h16 (seed_17 L R)
  have h18 := join0 h17 (seed_18 L R)
  have h19 := join0 h18 (seed_19 L R)
  have h20 := join0 h19 (seed_20 L R)
  have h21 := join0 h20 (seed_21 L R)
  have h22 := join0 h21 (seed_22 L R)
  have h23 := join0 h22 (seed_23 L R)
  have h24 := join0 h23 (seed_24 L R)
  have h25 := join0 h24 (seed_25 L R)
  have h26 := join0 h25 (seed_26 L R)
  have h27 := join0 h26 (seed_27 L R)
  have h28 := join0 h27 (seed_28 L R)
  have h29 := join0 h28 (seed_29 L R)
  have h30 := join0 h29 (seed_30 L R)
  have h31 := join0 h30 (seed_31 L R)
  have h32 := join0 h31 (seed_32 L R)
  have h33 := join0 h32 (seed_33 L R)
  have h34 := join0 h33 (seed_34 L R)
  have h35 := join0 h34 (seed_35 L R)
  have h36 := join0 h35 (seed_36 L R)
  have h37 := join0 h36 (seed_37 L R)
  have h38 := join0 h37 (seed_38 L R)
  have h39 := join0 h38 (seed_39 L R)
  have h40 := join0 h39 (seed_40 L R)
  have h41 := join0 h40 (seed_41 L R)
  have h42 := join0 h41 (seed_42 L R)
  have h43 := join0 h42 (seed_43 L R)
  have h44 := join0 h43 (seed_44 L R)
  have h45 := join0 h44 (seed_45 L R)
  have h46 := join0 h45 (seed_46 L R)
  have h47 := join0 h46 (seed_47 L R)
  exact h47

def frontier (m l r : Nat) : Z0 := C (H++zeros l) (P++rep U 5++rep V (m+1)++T0++zeros r)

theorem epoch_padded (m l r : Nat) : run0 p (1488+348*(m+1)) (frontier m (6+l) (11+r)) =
    some (frontier (m+1) l r) := by
  simpa only [frontier,zeros_add,List.append_assoc] using epoch m (zeros l) (zeros r)

theorem grow (n m : Nat) : ∃ k, n ≤ k ∧ run0 p k (frontier m (6*n) (11*n)) = some (frontier (m+n) 0 0) := by
  induction n generalizing m with
  | zero => exact ⟨0,by omega,rfl⟩
  | succ n ih =>
    have a := epoch_padded m (6*n) (11*n)
    obtain ⟨k,hk,b⟩ := ih (m+1)
    refine ⟨1488+348*(m+1)+k,by omega,?_⟩
    have h := join0 a b
    rw [show 6*(n+1)=6+6*n by omega, show 11*(n+1)=11+11*n by omega, show m+(n+1)=m+1+n by omega]
    exact h

theorem blank_prefix (n : Nat) : ∃ k, n ≤ k ∧ run0 p k ⟨0,zeros (35+6*n),zeros (50+11*n)⟩ = some (frontier n 0 0) := by
  have a : run0 p 4707 ⟨0,zeros (35+6*n),zeros (50+11*n)⟩ = some (frontier 0 (6*n) (11*n)) := by
    simpa only [zeros_add,frontier,List.append_assoc] using seed (zeros (6*n)) (zeros (11*n))
  obtain ⟨k,hk,b⟩ := grow n 0
  exact ⟨4707+k,by omega,by simpa only [Nat.zero_add] using join0 a b⟩

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m := by
  intro n
  obtain ⟨t,ht,hs⟩ := blank_prefix n
  let z : Z := ⟨0,0,zeros (35+6*n),zeros (50+11*n)⟩
  have hz := (run_project p t z).trans hs
  cases h : zrun p t z with
  | none => simp [h] at hz
  | some w =>
    have hrun := zrun_sound p m hm t z w h
    have hb : embed z = blank := BB6.Agent43.PaddedMacroCounter.padded_blank _ _ (by simp) (by simp)
    rw [hb,show t=n+(t-n) by omega,run_append] at hrun
    cases hn : run m n blank with
    | none =>
      change (run m n blank).bind (run m (t-n)) = some (embed w) at hrun
      rw [hn] at hrun
      contradiction
    | some c => rfl
theorem cover (B : Nat) : Cover (WeightedBound B) p := Cover.leaf p (fun m hm => weighted_never B m (never m hm))
#print axioms seed
#print axioms epoch
#print axioms blank_prefix
#print axioms never
#print axioms cover
end BB6.Agent43.Raw54RootOneRF.RunLengthPump
