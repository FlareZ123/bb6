import Raw55OLF874EntryWords
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent9Raw55OLF874Cycle
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent9Raw55OLF874Macro
open BB6.Agent9Raw55OLF874Packets BB6.Agent9Raw55OLF874Alternating BB6.Agent9Raw55OLF874Heterogeneous
private def e0_0 (L R : List Bool) : Z0 := ⟨1, (olfbits! "10100000") ++ L, (olfbits! "0100101000") ++ R⟩
private def e0_1 (L R : List Bool) : Z0 := ⟨1, (olfbits! "01111100") ++ L, (olfbits! "0100101000") ++ R⟩
private theorem es0_0 (L R : List Bool) : run0 table 38 (e0_0 L R) = some (e0_1 L R) := by rfl
private theorem ecore0 (L R : List Bool) : run0 table 38 (B ([true,false] ++ (olfbits! "100000") ++ L) (Q ++ R)) = some (B (false :: ((olfbits! "1111100") ++ L)) (Q ++ R)) := by
  have h0 := es0_0 L R
  exact h0
theorem entryStep0 : run0 table 93 ecfg0 = some ecfg1 := by
  have h := section_of_turn 0 38 ((olfbits! "100000") ++ List.replicate 289 false) ((olfbits! "1111100") ++ List.replicate 289 false) (List.replicate 1060 false) (by exact ecore0 (List.replicate 289 false) (rep Q 0 ++ List.replicate 1060 false))
  exact h
private def e1_0 (L R : List Bool) : Z0 := ⟨1, (olfbits! "10111111111000") ++ L, (olfbits! "0100101000") ++ R⟩
private def e1_1 (L R : List Bool) : Z0 := ⟨1, (olfbits! "01101010100100") ++ L, (olfbits! "0100101000") ++ R⟩
private theorem es1_0 (L R : List Bool) : run0 table 28 (e1_0 L R) = some (e1_1 L R) := by rfl
private theorem ecore1 (L R : List Bool) : run0 table 28 (B ([true,false] ++ (olfbits! "111111111000") ++ L) (Q ++ R)) = some (B (false :: ((olfbits! "1101010100100") ++ L)) (Q ++ R)) := by
  have h0 := es1_0 L R
  exact h0
theorem entryStep1 : run0 table 83 ecfg1 = some ecfg2 := by
  have h := section_of_turn 0 28 ((olfbits! "111111111000") ++ List.replicate 288 false) ((olfbits! "1101010100100") ++ List.replicate 288 false) (List.replicate 1055 false) (by exact ecore1 (List.replicate 288 false) (rep Q 0 ++ List.replicate 1055 false))
  exact h
private def e2_0 (L R : List Bool) : Z0 := ⟨1, (olfbits! "101111110101010010000000") ++ L, (olfbits! "0100101000") ++ R⟩
private def e2_1 (L R : List Bool) : Z0 := ⟨1, (olfbits! "011010011111111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private theorem es2_0 (L R : List Bool) : run0 table 284 (e2_0 L R) = some (e2_1 L R) := by rfl
private theorem ecore2 (L R : List Bool) : run0 table 284 (B ([true,false] ++ (olfbits! "1111110101010010000000") ++ L) (Q ++ R)) = some (B (false :: ((olfbits! "11010011111111111111100") ++ L)) (Q ++ R)) := by
  have h0 := es2_0 L R
  exact h0
theorem entryStep2 : run0 table 339 ecfg2 = some ecfg3 := by
  have h := section_of_turn 0 284 ((olfbits! "1111110101010010000000") ++ List.replicate 283 false) ((olfbits! "11010011111111111111100") ++ List.replicate 283 false) (List.replicate 1050 false) (by exact ecore2 (List.replicate 283 false) (rep Q 0 ++ List.replicate 1050 false))
  exact h
private def e3_0 (L R : List Bool) : Z0 := ⟨1, (olfbits! "10111111111111111000") ++ L, (olfbits! "0100101000") ++ R⟩
private def e3_1 (L R : List Bool) : Z0 := ⟨1, (olfbits! "01101010101010100100") ++ L, (olfbits! "0100101000") ++ R⟩
private theorem es3_0 (L R : List Bool) : run0 table 40 (e3_0 L R) = some (e3_1 L R) := by rfl
private theorem ecore3 (L R : List Bool) : run0 table 40 (B ([true,false] ++ (olfbits! "111111111111111000") ++ L) (Q ++ R)) = some (B (false :: ((olfbits! "1101010101010100100") ++ L)) (Q ++ R)) := by
  have h0 := es3_0 L R
  exact h0
theorem entryStep3 : run0 table 147 ecfg3 = some ecfg4 := by
  have h := section_of_turn 1 40 ((olfbits! "111111111111111000") ++ List.replicate 282 false) ((olfbits! "1101010101010100100") ++ List.replicate 282 false) (List.replicate 1045 false) (by exact ecore3 (List.replicate 282 false) (rep Q 1 ++ List.replicate 1045 false))
  exact h
private def e4_0 (L R : List Bool) : Z0 := ⟨1, (olfbits! "101111110101010101010010000000") ++ L, (olfbits! "0100101000") ++ R⟩
private def e4_1 (L R : List Bool) : Z0 := ⟨1, (olfbits! "011010011110011111111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private theorem es4_0 (L R : List Bool) : run0 table 352 (e4_0 L R) = some (e4_1 L R) := by rfl
private theorem ecore4 (L R : List Bool) : run0 table 352 (B ([true,false] ++ (olfbits! "1111110101010101010010000000") ++ L) (Q ++ R)) = some (B (false :: ((olfbits! "11010011110011111111111111100") ++ L)) (Q ++ R)) := by
  have h0 := es4_0 L R
  exact h0
theorem entryStep4 : run0 table 459 ecfg4 = some ecfg5 := by
  have h := section_of_turn 1 352 ((olfbits! "1111110101010101010010000000") ++ List.replicate 277 false) ((olfbits! "11010011110011111111111111100") ++ List.replicate 277 false) (List.replicate 1040 false) (by exact ecore4 (List.replicate 277 false) (rep Q 1 ++ List.replicate 1040 false))
  exact h
private def e5_0 (L R : List Bool) : Z0 := ⟨1, (olfbits! "1011110011111111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private def e5_1 (L R : List Bool) : Z0 := ⟨1, (olfbits! "0110011111111111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private theorem es5_0 (L R : List Bool) : run0 table 22 (e5_0 L R) = some (e5_1 L R) := by rfl
private theorem ecore5 (L R : List Bool) : run0 table 22 (B ([true,false] ++ (olfbits! "11110011111111111111100") ++ L) (Q ++ R)) = some (B (false :: ((olfbits! "110011111111111111111100") ++ L)) (Q ++ R)) := by
  have h0 := es5_0 L R
  exact h0
theorem entryStep5 : run0 table 181 ecfg5 = some ecfg6 := by
  have h := section_of_turn 2 22 ((olfbits! "11110011111111111111100") ++ List.replicate 277 false) ((olfbits! "110011111111111111111100") ++ List.replicate 277 false) (List.replicate 1035 false) (by exact ecore5 (List.replicate 277 false) (rep Q 2 ++ List.replicate 1035 false))
  exact h
private def e6_0 (L R : List Bool) : Z0 := ⟨1, (olfbits! "101111110011111111111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private def e6_1 (L R : List Bool) : Z0 := ⟨1, (olfbits! "011010011111111111111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private theorem es6_0 (L R : List Bool) : run0 table 26 (e6_0 L R) = some (e6_1 L R) := by rfl
private theorem ecore6 (L R : List Bool) : run0 table 26 (B ([true,false] ++ (olfbits! "1111110011111111111111111100") ++ L) (Q ++ R)) = some (B (false :: ((olfbits! "11010011111111111111111111100") ++ L)) (Q ++ R)) := by
  have h0 := es6_0 L R
  exact h0
theorem entryStep6 : run0 table 185 ecfg6 = some ecfg7 := by
  have h := section_of_turn 2 26 ((olfbits! "1111110011111111111111111100") ++ List.replicate 277 false) ((olfbits! "11010011111111111111111111100") ++ List.replicate 277 false) (List.replicate 1030 false) (by exact ecore6 (List.replicate 277 false) (rep Q 2 ++ List.replicate 1030 false))
  exact h
private def e7_0 (L R : List Bool) : Z0 := ⟨1, (olfbits! "10111111111111111111111000") ++ L, (olfbits! "0100101000") ++ R⟩
private def e7_1 (L R : List Bool) : Z0 := ⟨1, (olfbits! "01101010101010101010100100") ++ L, (olfbits! "0100101000") ++ R⟩
private theorem es7_0 (L R : List Bool) : run0 table 52 (e7_0 L R) = some (e7_1 L R) := by rfl
private theorem ecore7 (L R : List Bool) : run0 table 52 (B ([true,false] ++ (olfbits! "111111111111111111111000") ++ L) (Q ++ R)) = some (B (false :: ((olfbits! "1101010101010101010100100") ++ L)) (Q ++ R)) := by
  have h0 := es7_0 L R
  exact h0
theorem entryStep7 : run0 table 263 ecfg7 = some ecfg8 := by
  have h := section_of_turn 3 52 ((olfbits! "111111111111111111111000") ++ List.replicate 276 false) ((olfbits! "1101010101010101010100100") ++ List.replicate 276 false) (List.replicate 1025 false) (by exact ecore7 (List.replicate 276 false) (rep Q 3 ++ List.replicate 1025 false))
  exact h
private def e8_0 (L R : List Bool) : Z0 := ⟨1, (olfbits! "101111110101010101010101010010000000") ++ L, (olfbits! "0100101000") ++ R⟩
private def e8_1 (L R : List Bool) : Z0 := ⟨1, (olfbits! "011010011110011110011111111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private theorem es8_0 (L R : List Bool) : run0 table 420 (e8_0 L R) = some (e8_1 L R) := by rfl
private theorem ecore8 (L R : List Bool) : run0 table 420 (B ([true,false] ++ (olfbits! "1111110101010101010101010010000000") ++ L) (Q ++ R)) = some (B (false :: ((olfbits! "11010011110011110011111111111111100") ++ L)) (Q ++ R)) := by
  have h0 := es8_0 L R
  exact h0
theorem entryStep8 : run0 table 631 ecfg8 = some ecfg9 := by
  have h := section_of_turn 3 420 ((olfbits! "1111110101010101010101010010000000") ++ List.replicate 271 false) ((olfbits! "11010011110011110011111111111111100") ++ List.replicate 271 false) (List.replicate 1020 false) (by exact ecore8 (List.replicate 271 false) (rep Q 3 ++ List.replicate 1020 false))
  exact h
private def e9_0 (L R : List Bool) : Z0 := ⟨1, (olfbits! "1011110011110011111111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private def e9_1 (L R : List Bool) : Z0 := ⟨1, (olfbits! "0110011111110011111111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private theorem es9_0 (L R : List Bool) : run0 table 22 (e9_0 L R) = some (e9_1 L R) := by rfl
private theorem ecore9 (L R : List Bool) : run0 table 22 (B ([true,false] ++ (olfbits! "11110011110011111111111111100") ++ L) (Q ++ R)) = some (B (false :: ((olfbits! "110011111110011111111111111100") ++ L)) (Q ++ R)) := by
  have h0 := es9_0 L R
  exact h0
theorem entryStep9 : run0 table 285 ecfg9 = some ecfg10 := by
  have h := section_of_turn 4 22 ((olfbits! "11110011110011111111111111100") ++ List.replicate 271 false) ((olfbits! "110011111110011111111111111100") ++ List.replicate 271 false) (List.replicate 1015 false) (by exact ecore9 (List.replicate 271 false) (rep Q 4 ++ List.replicate 1015 false))
  exact h
private def e10_0 (L R : List Bool) : Z0 := ⟨1, (olfbits! "101111110011111110011111111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private def e10_1 (L R : List Bool) : Z0 := ⟨1, (olfbits! "011010011111111110011111111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private theorem es10_0 (L R : List Bool) : run0 table 26 (e10_0 L R) = some (e10_1 L R) := by rfl
private theorem ecore10 (L R : List Bool) : run0 table 26 (B ([true,false] ++ (olfbits! "1111110011111110011111111111111100") ++ L) (Q ++ R)) = some (B (false :: ((olfbits! "11010011111111110011111111111111100") ++ L)) (Q ++ R)) := by
  have h0 := es10_0 L R
  exact h0
theorem entryStep10 : run0 table 289 ecfg10 = some ecfg11 := by
  have h := section_of_turn 4 26 ((olfbits! "1111110011111110011111111111111100") ++ List.replicate 271 false) ((olfbits! "11010011111111110011111111111111100") ++ List.replicate 271 false) (List.replicate 1010 false) (by exact ecore10 (List.replicate 271 false) (rep Q 4 ++ List.replicate 1010 false))
  exact h
private def e11_0 (L R : List Bool) : Z0 := ⟨1, (olfbits! "1011111111110011111111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private def e11_1 (L R : List Bool) : Z0 := ⟨1, (olfbits! "0110101010011111111111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private theorem es11_0 (L R : List Bool) : run0 table 34 (e11_0 L R) = some (e11_1 L R) := by rfl
private theorem ecore11 (L R : List Bool) : run0 table 34 (B ([true,false] ++ (olfbits! "11111111110011111111111111100") ++ L) (Q ++ R)) = some (B (false :: ((olfbits! "110101010011111111111111111100") ++ L)) (Q ++ R)) := by
  have h0 := es11_0 L R
  exact h0
theorem entryStep11 : run0 table 349 ecfg11 = some ecfg12 := by
  have h := section_of_turn 5 34 ((olfbits! "11111111110011111111111111100") ++ List.replicate 271 false) ((olfbits! "110101010011111111111111111100") ++ List.replicate 271 false) (List.replicate 1005 false) (by exact ecore11 (List.replicate 271 false) (rep Q 5 ++ List.replicate 1005 false))
  exact h
private def e12_0 (L R : List Bool) : Z0 := ⟨1, (olfbits! "101111110101010011111111111111111100000") ++ L, (olfbits! "0100101000") ++ R⟩
private def e12_1 (L R : List Bool) : Z0 := ⟨1, (olfbits! "011010011111110011110011110011111100100") ++ L, (olfbits! "0100101000") ++ R⟩
private theorem es12_0 (L R : List Bool) : run0 table 412 (e12_0 L R) = some (e12_1 L R) := by rfl
private theorem ecore12 (L R : List Bool) : run0 table 412 (B ([true,false] ++ (olfbits! "1111110101010011111111111111111100000") ++ L) (Q ++ R)) = some (B (false :: ((olfbits! "11010011111110011110011110011111100100") ++ L)) (Q ++ R)) := by
  have h0 := es12_0 L R
  exact h0
theorem entryStep12 : run0 table 727 ecfg12 = some ecfg13 := by
  have h := section_of_turn 5 412 ((olfbits! "1111110101010011111111111111111100000") ++ List.replicate 268 false) ((olfbits! "11010011111110011110011110011111100100") ++ List.replicate 268 false) (List.replicate 1000 false) (by exact ecore12 (List.replicate 268 false) (rep Q 5 ++ List.replicate 1000 false))
  exact h
private def e13_0 (L R : List Bool) : Z0 := ⟨1, (olfbits! "1011111110011110011110011111100100") ++ L, (olfbits! "0100101000") ++ R⟩
private def e13_1 (L R : List Bool) : Z0 := ⟨1, (olfbits! "0110101001011110011110011111100100") ++ L, (olfbits! "0100101000") ++ R⟩
private theorem es13_0 (L R : List Bool) : run0 table 24 (e13_0 L R) = some (e13_1 L R) := by rfl
private theorem ecore13 (L R : List Bool) : run0 table 24 (B ([true,false] ++ (olfbits! "11111110011110011110011111100100") ++ L) (Q ++ R)) = some (B (false :: ((olfbits! "110101001011110011110011111100100") ++ L)) (Q ++ R)) := by
  have h0 := es13_0 L R
  exact h0
theorem entryStep13 : run0 table 391 ecfg13 = some ecfg14 := by
  have h := section_of_turn 6 24 ((olfbits! "11111110011110011110011111100100") ++ List.replicate 268 false) ((olfbits! "110101001011110011110011111100100") ++ List.replicate 268 false) (List.replicate 995 false) (by exact ecore13 (List.replicate 268 false) (rep Q 6 ++ List.replicate 995 false))
  exact h
private def e14_0 (L R : List Bool) : Z0 := ⟨1, (olfbits! "101111110101001011110011110011111100100") ++ L, (olfbits! "0100101000") ++ R⟩
private def e14_1 (L R : List Bool) : Z0 := ⟨1, (olfbits! "011010011111111101001011110011111100100") ++ L, (olfbits! "0100101000") ++ R⟩
private theorem es14_0 (L R : List Bool) : run0 table 164 (e14_0 L R) = some (e14_1 L R) := by rfl
private theorem ecore14 (L R : List Bool) : run0 table 164 (B ([true,false] ++ (olfbits! "1111110101001011110011110011111100100") ++ L) (Q ++ R)) = some (B (false :: ((olfbits! "11010011111111101001011110011111100100") ++ L)) (Q ++ R)) := by
  have h0 := es14_0 L R
  exact h0
theorem entryStep14 : run0 table 531 ecfg14 = some ecfg15 := by
  have h := section_of_turn 6 164 ((olfbits! "1111110101001011110011110011111100100") ++ List.replicate 268 false) ((olfbits! "11010011111111101001011110011111100100") ++ List.replicate 268 false) (List.replicate 990 false) (by exact ecore14 (List.replicate 268 false) (rep Q 6 ++ List.replicate 990 false))
  exact h
private def e15_0 (L R : List Bool) : Z0 := ⟨1, (olfbits! "1011111111101001011110011111100100") ++ L, (olfbits! "0100101000") ++ R⟩
private def e15_1 (L R : List Bool) : Z0 := ⟨1, (olfbits! "0110101010011001011110011111100100") ++ L, (olfbits! "0100101000") ++ R⟩
private theorem es15_0 (L R : List Bool) : run0 table 28 (e15_0 L R) = some (e15_1 L R) := by rfl
private theorem ecore15 (L R : List Bool) : run0 table 28 (B ([true,false] ++ (olfbits! "11111111101001011110011111100100") ++ L) (Q ++ R)) = some (B (false :: ((olfbits! "110101010011001011110011111100100") ++ L)) (Q ++ R)) := by
  have h0 := es15_0 L R
  exact h0
theorem entryStep15 : run0 table 447 ecfg15 = some ecfg16 := by
  have h := section_of_turn 7 28 ((olfbits! "11111111101001011110011111100100") ++ List.replicate 268 false) ((olfbits! "110101010011001011110011111100100") ++ List.replicate 268 false) (List.replicate 985 false) (by exact ecore15 (List.replicate 268 false) (rep Q 7 ++ List.replicate 985 false))
  exact h
private def e16_0 (L R : List Bool) : Z0 := ⟨1, (olfbits! "101111110101010011001011110011111100100") ++ L, (olfbits! "0100101000") ++ R⟩
private def e16_1 (L R : List Bool) : Z0 := ⟨1, (olfbits! "011010011111111111111111101010100111100") ++ L, (olfbits! "0100101000") ++ R⟩
private theorem es16_0 (L R : List Bool) : run0 table 500 (e16_0 L R) = some (e16_1 L R) := by rfl
private theorem ecore16 (L R : List Bool) : run0 table 500 (B ([true,false] ++ (olfbits! "1111110101010011001011110011111100100") ++ L) (Q ++ R)) = some (B (false :: ((olfbits! "11010011111111111111111101010100111100") ++ L)) (Q ++ R)) := by
  have h0 := es16_0 L R
  exact h0
theorem entryStep16 : run0 table 919 ecfg16 = some ecfg17 := by
  have h := section_of_turn 7 500 ((olfbits! "1111110101010011001011110011111100100") ++ List.replicate 268 false) ((olfbits! "11010011111111111111111101010100111100") ++ List.replicate 268 false) (List.replicate 980 false) (by exact ecore16 (List.replicate 268 false) (rep Q 7 ++ List.replicate 980 false))
  exact h
private def e17_0 (L R : List Bool) : Z0 := ⟨1, (olfbits! "101111111111111111110101010011110000000000") ++ L, (olfbits! "0100101000") ++ R⟩
private def e17_1 (L R : List Bool) : Z0 := ⟨1, (olfbits! "011010101010101010011111111111111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private theorem es17_0 (L R : List Bool) : run0 table 526 (e17_0 L R) = some (e17_1 L R) := by rfl
private theorem ecore17 (L R : List Bool) : run0 table 526 (B ([true,false] ++ (olfbits! "1111111111111111110101010011110000000000") ++ L) (Q ++ R)) = some (B (false :: ((olfbits! "11010101010101010011111111111111111111100") ++ L)) (Q ++ R)) := by
  have h0 := es17_0 L R
  exact h0
theorem entryStep17 : run0 table 997 ecfg17 = some ecfg18 := by
  have h := section_of_turn 8 526 ((olfbits! "1111111111111111110101010011110000000000") ++ List.replicate 260 false) ((olfbits! "11010101010101010011111111111111111111100") ++ List.replicate 260 false) (List.replicate 975 false) (by exact ecore17 (List.replicate 260 false) (rep Q 8 ++ List.replicate 975 false))
  exact h
private def e18_0 (L R : List Bool) : Z0 := ⟨1, (olfbits! "101111110101010101010100111111111111111111111000") ++ L, (olfbits! "0100101000") ++ R⟩
private def e18_1 (L R : List Bool) : Z0 := ⟨1, (olfbits! "011010011110011110011111101010101010101010100100") ++ L, (olfbits! "0100101000") ++ R⟩
private theorem es18_0 (L R : List Bool) : run0 table 240 (e18_0 L R) = some (e18_1 L R) := by rfl
private theorem ecore18 (L R : List Bool) : run0 table 240 (B ([true,false] ++ (olfbits! "1111110101010101010100111111111111111111111000") ++ L) (Q ++ R)) = some (B (false :: ((olfbits! "11010011110011110011111101010101010101010100100") ++ L)) (Q ++ R)) := by
  have h0 := es18_0 L R
  exact h0
theorem entryStep18 : run0 table 711 ecfg18 = some ecfg19 := by
  have h := section_of_turn 8 240 ((olfbits! "1111110101010101010100111111111111111111111000") ++ List.replicate 259 false) ((olfbits! "11010011110011110011111101010101010101010100100") ++ List.replicate 259 false) (List.replicate 970 false) (by exact ecore18 (List.replicate 259 false) (rep Q 8 ++ List.replicate 970 false))
  exact h
private def e19_0 (L R : List Bool) : Z0 := ⟨1, (olfbits! "1011110011110011111101010101010101010100100") ++ L, (olfbits! "0100101000") ++ R⟩
private def e19_1 (L R : List Bool) : Z0 := ⟨1, (olfbits! "0110011111110011111101010101010101010100100") ++ L, (olfbits! "0100101000") ++ R⟩
private theorem es19_0 (L R : List Bool) : run0 table 22 (e19_0 L R) = some (e19_1 L R) := by rfl
private theorem ecore19 (L R : List Bool) : run0 table 22 (B ([true,false] ++ (olfbits! "11110011110011111101010101010101010100100") ++ L) (Q ++ R)) = some (B (false :: ((olfbits! "110011111110011111101010101010101010100100") ++ L)) (Q ++ R)) := by
  have h0 := es19_0 L R
  exact h0
theorem entryStep19 : run0 table 545 ecfg19 = some ecfg20 := by
  have h := section_of_turn 9 22 ((olfbits! "11110011110011111101010101010101010100100") ++ List.replicate 259 false) ((olfbits! "110011111110011111101010101010101010100100") ++ List.replicate 259 false) (List.replicate 965 false) (by exact ecore19 (List.replicate 259 false) (rep Q 9 ++ List.replicate 965 false))
  exact h
private def e20_0 (L R : List Bool) : Z0 := ⟨1, (olfbits! "101111110011111110011111101010101010101010100100") ++ L, (olfbits! "0100101000") ++ R⟩
private def e20_1 (L R : List Bool) : Z0 := ⟨1, (olfbits! "011010011111111110011111101010101010101010100100") ++ L, (olfbits! "0100101000") ++ R⟩
private theorem es20_0 (L R : List Bool) : run0 table 26 (e20_0 L R) = some (e20_1 L R) := by rfl
private theorem ecore20 (L R : List Bool) : run0 table 26 (B ([true,false] ++ (olfbits! "1111110011111110011111101010101010101010100100") ++ L) (Q ++ R)) = some (B (false :: ((olfbits! "11010011111111110011111101010101010101010100100") ++ L)) (Q ++ R)) := by
  have h0 := es20_0 L R
  exact h0
theorem entryStep20 : run0 table 549 ecfg20 = some ecfg21 := by
  have h := section_of_turn 9 26 ((olfbits! "1111110011111110011111101010101010101010100100") ++ List.replicate 259 false) ((olfbits! "11010011111111110011111101010101010101010100100") ++ List.replicate 259 false) (List.replicate 960 false) (by exact ecore20 (List.replicate 259 false) (rep Q 9 ++ List.replicate 960 false))
  exact h
private def e21_0 (L R : List Bool) : Z0 := ⟨1, (olfbits! "1011111111110011111101010101010101010100100") ++ L, (olfbits! "0100101000") ++ R⟩
private def e21_1 (L R : List Bool) : Z0 := ⟨1, (olfbits! "0110101010011111111101010101010101010100100") ++ L, (olfbits! "0100101000") ++ R⟩
private theorem es21_0 (L R : List Bool) : run0 table 34 (e21_0 L R) = some (e21_1 L R) := by rfl
private theorem ecore21 (L R : List Bool) : run0 table 34 (B ([true,false] ++ (olfbits! "11111111110011111101010101010101010100100") ++ L) (Q ++ R)) = some (B (false :: ((olfbits! "110101010011111111101010101010101010100100") ++ L)) (Q ++ R)) := by
  have h0 := es21_0 L R
  exact h0
theorem entryStep21 : run0 table 609 ecfg21 = some ecfg22 := by
  have h := section_of_turn 10 34 ((olfbits! "11111111110011111101010101010101010100100") ++ List.replicate 259 false) ((olfbits! "110101010011111111101010101010101010100100") ++ List.replicate 259 false) (List.replicate 955 false) (by exact ecore21 (List.replicate 259 false) (rep Q 10 ++ List.replicate 955 false))
  exact h
private def e22_0 (L R : List Bool) : Z0 := ⟨1, (olfbits! "101111110101010011111111101010101010101010100100000000000000") ++ L, (olfbits! "0100101000") ++ R⟩
private def e22_1 (L R : List Bool) : Z0 := ⟨4, (olfbits! "101111111111110000000000") ++ L, (olfbits! "1001000001001001001001011001001010000100101000") ++ R⟩
private def e22_2 (L R : List Bool) : Z0 := ⟨1, (olfbits! "011010011111110011111111111110011111110011111111111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private theorem es22_0 (L R : List Bool) : run0 table 800 (e22_0 L R) = some (e22_1 L R) := by rfl
private theorem es22_1 (L R : List Bool) : run0 table 606 (e22_1 L R) = some (e22_2 L R) := by rfl
private theorem ecore22 (L R : List Bool) : run0 table 1406 (B ([true,false] ++ (olfbits! "1111110101010011111111101010101010101010100100000000000000") ++ L) (Q ++ R)) = some (B (false :: ((olfbits! "11010011111110011111111111110011111110011111111111111111100") ++ L)) (Q ++ R)) := by
  have h0 := es22_0 L R
  have h1 := join0 h0 (es22_1 L R)
  exact h1
theorem entryStep22 : run0 table 1981 ecfg22 = some ecfg23 := by
  have h := section_of_turn 10 1406 ((olfbits! "1111110101010011111111101010101010101010100100000000000000") ++ List.replicate 247 false) ((olfbits! "11010011111110011111111111110011111110011111111111111111100") ++ List.replicate 247 false) (List.replicate 950 false) (by exact ecore22 (List.replicate 247 false) (rep Q 10 ++ List.replicate 950 false))
  exact h
private def e23_0 (L R : List Bool) : Z0 := ⟨1, (olfbits! "1011111110011111111111110011111110011111111111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private def e23_1 (L R : List Bool) : Z0 := ⟨1, (olfbits! "0110101001011111111111110011111110011111111111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private theorem es23_0 (L R : List Bool) : run0 table 24 (e23_0 L R) = some (e23_1 L R) := by rfl
private theorem ecore23 (L R : List Bool) : run0 table 24 (B ([true,false] ++ (olfbits! "11111110011111111111110011111110011111111111111111100") ++ L) (Q ++ R)) = some (B (false :: ((olfbits! "110101001011111111111110011111110011111111111111111100") ++ L)) (Q ++ R)) := by
  have h0 := es23_0 L R
  exact h0
theorem entryStep23 : run0 table 651 ecfg23 = some ecfg24 := by
  have h := section_of_turn 11 24 ((olfbits! "11111110011111111111110011111110011111111111111111100") ++ List.replicate 247 false) ((olfbits! "110101001011111111111110011111110011111111111111111100") ++ List.replicate 247 false) (List.replicate 945 false) (by exact ecore23 (List.replicate 247 false) (rep Q 11 ++ List.replicate 945 false))
  exact h
private def e24_0 (L R : List Bool) : Z0 := ⟨1, (olfbits! "101111110101001011111111111110011111110011111111111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private def e24_1 (L R : List Bool) : Z0 := ⟨1, (olfbits! "011010011111111101010101010011111111110011111111111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private theorem es24_0 (L R : List Bool) : run0 table 186 (e24_0 L R) = some (e24_1 L R) := by rfl
private theorem ecore24 (L R : List Bool) : run0 table 186 (B ([true,false] ++ (olfbits! "1111110101001011111111111110011111110011111111111111111100") ++ L) (Q ++ R)) = some (B (false :: ((olfbits! "11010011111111101010101010011111111110011111111111111111100") ++ L)) (Q ++ R)) := by
  have h0 := es24_0 L R
  exact h0
theorem entryStep24 : run0 table 813 ecfg24 = some ecfg25 := by
  have h := section_of_turn 11 186 ((olfbits! "1111110101001011111111111110011111110011111111111111111100") ++ List.replicate 247 false) ((olfbits! "11010011111111101010101010011111111110011111111111111111100") ++ List.replicate 247 false) (List.replicate 940 false) (by exact ecore24 (List.replicate 247 false) (rep Q 11 ++ List.replicate 940 false))
  exact h
private def e25_0 (L R : List Bool) : Z0 := ⟨1, (olfbits! "1011111111101010101010011111111110011111111111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private def e25_1 (L R : List Bool) : Z0 := ⟨1, (olfbits! "0110101010011010101010011111111110011111111111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private theorem es25_0 (L R : List Bool) : run0 table 28 (e25_0 L R) = some (e25_1 L R) := by rfl
private theorem ecore25 (L R : List Bool) : run0 table 28 (B ([true,false] ++ (olfbits! "11111111101010101010011111111110011111111111111111100") ++ L) (Q ++ R)) = some (B (false :: ((olfbits! "110101010011010101010011111111110011111111111111111100") ++ L)) (Q ++ R)) := by
  have h0 := es25_0 L R
  exact h0
theorem entryStep25 : run0 table 707 ecfg25 = some ecfg26 := by
  have h := section_of_turn 12 28 ((olfbits! "11111111101010101010011111111110011111111111111111100") ++ List.replicate 247 false) ((olfbits! "110101010011010101010011111111110011111111111111111100") ++ List.replicate 247 false) (List.replicate 935 false) (by exact ecore25 (List.replicate 247 false) (rep Q 12 ++ List.replicate 935 false))
  exact h
private def e26_0 (L R : List Bool) : Z0 := ⟨1, (olfbits! "10111111010101001101010101001111111111001111111111111111110000000") ++ L, (olfbits! "0100101000") ++ R⟩
private def e26_1 (L R : List Bool) : Z0 := ⟨3, (olfbits! "10110101001000000") ++ L, (olfbits! "1100101100101100100101001001011001001001001010000100101000") ++ R⟩
private def e26_2 (L R : List Bool) : Z0 := ⟨1, (olfbits! "01101001111111111111001111111110101001011110011110011111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private theorem es26_0 (L R : List Bool) : run0 table 800 (e26_0 L R) = some (e26_1 L R) := by rfl
private theorem es26_1 (L R : List Bool) : run0 table 380 (e26_1 L R) = some (e26_2 L R) := by rfl
private theorem ecore26 (L R : List Bool) : run0 table 1180 (B ([true,false] ++ (olfbits! "111111010101001101010101001111111111001111111111111111110000000") ++ L) (Q ++ R)) = some (B (false :: ((olfbits! "1101001111111111111001111111110101001011110011110011111111111100") ++ L)) (Q ++ R)) := by
  have h0 := es26_0 L R
  have h1 := join0 h0 (es26_1 L R)
  exact h1
theorem entryStep26 : run0 table 1859 ecfg26 = some ecfg27 := by
  have h := section_of_turn 12 1180 ((olfbits! "111111010101001101010101001111111111001111111111111111110000000") ++ List.replicate 242 false) ((olfbits! "1101001111111111111001111111110101001011110011110011111111111100") ++ List.replicate 242 false) (List.replicate 930 false) (by exact ecore26 (List.replicate 242 false) (rep Q 12 ++ List.replicate 930 false))
  exact h

theorem entryGroup0 : run0 table 15741 ecfg0 = some ecfg27 := by
  have h := entryStep0
  have h := join0 h entryStep1
  have h := join0 h entryStep2
  have h := join0 h entryStep3
  have h := join0 h entryStep4
  have h := join0 h entryStep5
  have h := join0 h entryStep6
  have h := join0 h entryStep7
  have h := join0 h entryStep8
  have h := join0 h entryStep9
  have h := join0 h entryStep10
  have h := join0 h entryStep11
  have h := join0 h entryStep12
  have h := join0 h entryStep13
  have h := join0 h entryStep14
  have h := join0 h entryStep15
  have h := join0 h entryStep16
  have h := join0 h entryStep17
  have h := join0 h entryStep18
  have h := join0 h entryStep19
  have h := join0 h entryStep20
  have h := join0 h entryStep21
  have h := join0 h entryStep22
  have h := join0 h entryStep23
  have h := join0 h entryStep24
  have h := join0 h entryStep25
  have h := join0 h entryStep26
  exact h

end BB6.Agent9Raw55OLF874Cycle
