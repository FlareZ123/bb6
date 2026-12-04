import Raw55OLF874EntryWords
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent9Raw55OLF874Cycle
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent9Raw55OLF874Macro
open BB6.Agent9Raw55OLF874Packets BB6.Agent9Raw55OLF874Alternating BB6.Agent9Raw55OLF874Heterogeneous
private def e27_0 (L R : List Bool) : Z0 := ⟨1, (olfbits! "101111111111111001111111110101001011110011110011111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private def e27_1 (L R : List Bool) : Z0 := ⟨1, (olfbits! "011010101010100101111111110101001011110011110011111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private theorem es27_0 (L R : List Bool) : run0 table 36 (e27_0 L R) = some (e27_1 L R) := by rfl
private theorem ecore27 (L R : List Bool) : run0 table 36 (B ([true,false] ++ (olfbits! "1111111111111001111111110101001011110011110011111111111100") ++ L) (Q ++ R)) = some (B (false :: ((olfbits! "11010101010100101111111110101001011110011110011111111111100") ++ L)) (Q ++ R)) := by
  have h0 := es27_0 L R
  exact h0
theorem entryStep27 : run0 table 767 ecfg27 = some ecfg28 := by
  have h := section_of_turn 13 36 ((olfbits! "1111111111111001111111110101001011110011110011111111111100") ++ List.replicate 242 false) ((olfbits! "11010101010100101111111110101001011110011110011111111111100") ++ List.replicate 242 false) (List.replicate 925 false) (by exact ecore27 (List.replicate 242 false) (rep Q 13 ++ List.replicate 925 false))
  exact h
private def e28_0 (L R : List Bool) : Z0 := ⟨1, (olfbits! "10111111010101010100101111111110101001011110011110011111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private def e28_1 (L R : List Bool) : Z0 := ⟨1, (olfbits! "01101001111001111111110101010011111111101001011110011111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private theorem es28_0 (L R : List Bool) : run0 table 384 (e28_0 L R) = some (e28_1 L R) := by rfl
private theorem ecore28 (L R : List Bool) : run0 table 384 (B ([true,false] ++ (olfbits! "111111010101010100101111111110101001011110011110011111111111100") ++ L) (Q ++ R)) = some (B (false :: ((olfbits! "1101001111001111111110101010011111111101001011110011111111111100") ++ L)) (Q ++ R)) := by
  have h0 := es28_0 L R
  exact h0
theorem entryStep28 : run0 table 1115 ecfg28 = some ecfg29 := by
  have h := section_of_turn 13 384 ((olfbits! "111111010101010100101111111110101001011110011110011111111111100") ++ List.replicate 242 false) ((olfbits! "1101001111001111111110101010011111111101001011110011111111111100") ++ List.replicate 242 false) (List.replicate 920 false) (by exact ecore28 (List.replicate 242 false) (rep Q 13 ++ List.replicate 920 false))
  exact h
private def e29_0 (L R : List Bool) : Z0 := ⟨1, (olfbits! "101111001111111110101010011111111101001011110011111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private def e29_1 (L R : List Bool) : Z0 := ⟨1, (olfbits! "011001111111111110101010011111111101001011110011111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private theorem es29_0 (L R : List Bool) : run0 table 22 (e29_0 L R) = some (e29_1 L R) := by rfl
private theorem ecore29 (L R : List Bool) : run0 table 22 (B ([true,false] ++ (olfbits! "1111001111111110101010011111111101001011110011111111111100") ++ L) (Q ++ R)) = some (B (false :: ((olfbits! "11001111111111110101010011111111101001011110011111111111100") ++ L)) (Q ++ R)) := by
  have h0 := es29_0 L R
  exact h0
theorem entryStep29 : run0 table 805 ecfg29 = some ecfg30 := by
  have h := section_of_turn 14 22 ((olfbits! "1111001111111110101010011111111101001011110011111111111100") ++ List.replicate 242 false) ((olfbits! "11001111111111110101010011111111101001011110011111111111100") ++ List.replicate 242 false) (List.replicate 915 false) (by exact ecore29 (List.replicate 242 false) (rep Q 14 ++ List.replicate 915 false))
  exact h
private def e30_0 (L R : List Bool) : Z0 := ⟨1, (olfbits! "10111111001111111111110101010011111111101001011110011111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private def e30_1 (L R : List Bool) : Z0 := ⟨1, (olfbits! "01101001111111111111110101010011111111101001011110011111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private theorem es30_0 (L R : List Bool) : run0 table 26 (e30_0 L R) = some (e30_1 L R) := by rfl
private theorem ecore30 (L R : List Bool) : run0 table 26 (B ([true,false] ++ (olfbits! "111111001111111111110101010011111111101001011110011111111111100") ++ L) (Q ++ R)) = some (B (false :: ((olfbits! "1101001111111111111110101010011111111101001011110011111111111100") ++ L)) (Q ++ R)) := by
  have h0 := es30_0 L R
  exact h0
theorem entryStep30 : run0 table 809 ecfg30 = some ecfg31 := by
  have h := section_of_turn 14 26 ((olfbits! "111111001111111111110101010011111111101001011110011111111111100") ++ List.replicate 242 false) ((olfbits! "1101001111111111111110101010011111111101001011110011111111111100") ++ List.replicate 242 false) (List.replicate 910 false) (by exact ecore30 (List.replicate 242 false) (rep Q 14 ++ List.replicate 910 false))
  exact h
private def e31_0 (L R : List Bool) : Z0 := ⟨1, (olfbits! "101111111111111110101010011111111101001011110011111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private def e31_1 (L R : List Bool) : Z0 := ⟨1, (olfbits! "011010101010101001101010011111111101001011110011111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private theorem es31_0 (L R : List Bool) : run0 table 40 (e31_0 L R) = some (e31_1 L R) := by rfl
private theorem ecore31 (L R : List Bool) : run0 table 40 (B ([true,false] ++ (olfbits! "1111111111111110101010011111111101001011110011111111111100") ++ L) (Q ++ R)) = some (B (false :: ((olfbits! "11010101010101001101010011111111101001011110011111111111100") ++ L)) (Q ++ R)) := by
  have h0 := es31_0 L R
  exact h0
theorem entryStep31 : run0 table 875 ecfg31 = some ecfg32 := by
  have h := section_of_turn 15 40 ((olfbits! "1111111111111110101010011111111101001011110011111111111100") ++ List.replicate 242 false) ((olfbits! "11010101010101001101010011111111101001011110011111111111100") ++ List.replicate 242 false) (List.replicate 905 false) (by exact ecore31 (List.replicate 242 false) (rep Q 15 ++ List.replicate 905 false))
  exact h
private def e32_0 (L R : List Bool) : Z0 := ⟨1, (olfbits! "10111111010101010101001101010011111111101001011110011111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private def e32_1 (L R : List Bool) : Z0 := ⟨5, (olfbits! "11010101110011111111111111100") ++ L, (olfbits! "1001011001000001001001001011001010000100101000") ++ R⟩
private def e32_2 (L R : List Bool) : Z0 := ⟨1, (olfbits! "01101001111001111111111001111111001111111110011111111111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private theorem es32_0 (L R : List Bool) : run0 table 800 (e32_0 L R) = some (e32_1 L R) := by rfl
private theorem es32_1 (L R : List Bool) : run0 table 198 (e32_1 L R) = some (e32_2 L R) := by rfl
private theorem ecore32 (L R : List Bool) : run0 table 998 (B ([true,false] ++ (olfbits! "111111010101010101001101010011111111101001011110011111111111100") ++ L) (Q ++ R)) = some (B (false :: ((olfbits! "1101001111001111111111001111111001111111110011111111111111111100") ++ L)) (Q ++ R)) := by
  have h0 := es32_0 L R
  have h1 := join0 h0 (es32_1 L R)
  exact h1
theorem entryStep32 : run0 table 1833 ecfg32 = some ecfg33 := by
  have h := section_of_turn 15 998 ((olfbits! "111111010101010101001101010011111111101001011110011111111111100") ++ List.replicate 242 false) ((olfbits! "1101001111001111111111001111111001111111110011111111111111111100") ++ List.replicate 242 false) (List.replicate 900 false) (by exact ecore32 (List.replicate 242 false) (rep Q 15 ++ List.replicate 900 false))
  exact h
private def e33_0 (L R : List Bool) : Z0 := ⟨1, (olfbits! "101111001111111111001111111001111111110011111111111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private def e33_1 (L R : List Bool) : Z0 := ⟨1, (olfbits! "011001111111111111001111111001111111110011111111111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private theorem es33_0 (L R : List Bool) : run0 table 22 (e33_0 L R) = some (e33_1 L R) := by rfl
private theorem ecore33 (L R : List Bool) : run0 table 22 (B ([true,false] ++ (olfbits! "1111001111111111001111111001111111110011111111111111111100") ++ L) (Q ++ R)) = some (B (false :: ((olfbits! "11001111111111111001111111001111111110011111111111111111100") ++ L)) (Q ++ R)) := by
  have h0 := es33_0 L R
  exact h0
theorem entryStep33 : run0 table 909 ecfg33 = some ecfg34 := by
  have h := section_of_turn 16 22 ((olfbits! "1111001111111111001111111001111111110011111111111111111100") ++ List.replicate 242 false) ((olfbits! "11001111111111111001111111001111111110011111111111111111100") ++ List.replicate 242 false) (List.replicate 895 false) (by exact ecore33 (List.replicate 242 false) (rep Q 16 ++ List.replicate 895 false))
  exact h
private def e34_0 (L R : List Bool) : Z0 := ⟨1, (olfbits! "10111111001111111111111001111111001111111110011111111111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private def e34_1 (L R : List Bool) : Z0 := ⟨1, (olfbits! "01101001111111111111111001111111001111111110011111111111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private theorem es34_0 (L R : List Bool) : run0 table 26 (e34_0 L R) = some (e34_1 L R) := by rfl
private theorem ecore34 (L R : List Bool) : run0 table 26 (B ([true,false] ++ (olfbits! "111111001111111111111001111111001111111110011111111111111111100") ++ L) (Q ++ R)) = some (B (false :: ((olfbits! "1101001111111111111111001111111001111111110011111111111111111100") ++ L)) (Q ++ R)) := by
  have h0 := es34_0 L R
  exact h0
theorem entryStep34 : run0 table 913 ecfg34 = some ecfg35 := by
  have h := section_of_turn 16 26 ((olfbits! "111111001111111111111001111111001111111110011111111111111111100") ++ List.replicate 242 false) ((olfbits! "1101001111111111111111001111111001111111110011111111111111111100") ++ List.replicate 242 false) (List.replicate 890 false) (by exact ecore34 (List.replicate 242 false) (rep Q 16 ++ List.replicate 890 false))
  exact h
private def e35_0 (L R : List Bool) : Z0 := ⟨1, (olfbits! "101111111111111111001111111001111111110011111111111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private def e35_1 (L R : List Bool) : Z0 := ⟨1, (olfbits! "011010101010101001111111111001111111110011111111111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private theorem es35_0 (L R : List Bool) : run0 table 46 (e35_0 L R) = some (e35_1 L R) := by rfl
private theorem ecore35 (L R : List Bool) : run0 table 46 (B ([true,false] ++ (olfbits! "1111111111111111001111111001111111110011111111111111111100") ++ L) (Q ++ R)) = some (B (false :: ((olfbits! "11010101010101001111111111001111111110011111111111111111100") ++ L)) (Q ++ R)) := by
  have h0 := es35_0 L R
  exact h0
theorem entryStep35 : run0 table 985 ecfg35 = some ecfg36 := by
  have h := section_of_turn 17 46 ((olfbits! "1111111111111111001111111001111111110011111111111111111100") ++ List.replicate 242 false) ((olfbits! "11010101010101001111111111001111111110011111111111111111100") ++ List.replicate 242 false) (List.replicate 885 false) (by exact ecore35 (List.replicate 242 false) (rep Q 17 ++ List.replicate 885 false))
  exact h
private def e36_0 (L R : List Bool) : Z0 := ⟨1, (olfbits! "101111110101010101010011111111110011111111100111111111111111111000") ++ L, (olfbits! "0100101000") ++ R⟩
private def e36_1 (L R : List Bool) : Z0 := ⟨1, (olfbits! "011010011110011111110011111110011110011111101010101010101010100100") ++ L, (olfbits! "0100101000") ++ R⟩
private theorem es36_0 (L R : List Bool) : run0 table 628 (e36_0 L R) = some (e36_1 L R) := by rfl
private theorem ecore36 (L R : List Bool) : run0 table 628 (B ([true,false] ++ (olfbits! "1111110101010101010011111111110011111111100111111111111111111000") ++ L) (Q ++ R)) = some (B (false :: ((olfbits! "11010011110011111110011111110011110011111101010101010101010100100") ++ L)) (Q ++ R)) := by
  have h0 := es36_0 L R
  exact h0
theorem entryStep36 : run0 table 1567 ecfg36 = some ecfg37 := by
  have h := section_of_turn 17 628 ((olfbits! "1111110101010101010011111111110011111111100111111111111111111000") ++ List.replicate 241 false) ((olfbits! "11010011110011111110011111110011110011111101010101010101010100100") ++ List.replicate 241 false) (List.replicate 880 false) (by exact ecore36 (List.replicate 241 false) (rep Q 17 ++ List.replicate 880 false))
  exact h
private def e37_0 (L R : List Bool) : Z0 := ⟨1, (olfbits! "1011110011111110011111110011110011111101010101010101010100100") ++ L, (olfbits! "0100101000") ++ R⟩
private def e37_1 (L R : List Bool) : Z0 := ⟨1, (olfbits! "0110011111111110011111110011110011111101010101010101010100100") ++ L, (olfbits! "0100101000") ++ R⟩
private theorem es37_0 (L R : List Bool) : run0 table 22 (e37_0 L R) = some (e37_1 L R) := by rfl
private theorem ecore37 (L R : List Bool) : run0 table 22 (B ([true,false] ++ (olfbits! "11110011111110011111110011110011111101010101010101010100100") ++ L) (Q ++ R)) = some (B (false :: ((olfbits! "110011111111110011111110011110011111101010101010101010100100") ++ L)) (Q ++ R)) := by
  have h0 := es37_0 L R
  exact h0
theorem entryStep37 : run0 table 1013 ecfg37 = some ecfg38 := by
  have h := section_of_turn 18 22 ((olfbits! "11110011111110011111110011110011111101010101010101010100100") ++ List.replicate 241 false) ((olfbits! "110011111111110011111110011110011111101010101010101010100100") ++ List.replicate 241 false) (List.replicate 875 false) (by exact ecore37 (List.replicate 241 false) (rep Q 18 ++ List.replicate 875 false))
  exact h
private def e38_0 (L R : List Bool) : Z0 := ⟨1, (olfbits! "101111110011111111110011111110011110011111101010101010101010100100") ++ L, (olfbits! "0100101000") ++ R⟩
private def e38_1 (L R : List Bool) : Z0 := ⟨1, (olfbits! "011010011111111111110011111110011110011111101010101010101010100100") ++ L, (olfbits! "0100101000") ++ R⟩
private theorem es38_0 (L R : List Bool) : run0 table 26 (e38_0 L R) = some (e38_1 L R) := by rfl
private theorem ecore38 (L R : List Bool) : run0 table 26 (B ([true,false] ++ (olfbits! "1111110011111111110011111110011110011111101010101010101010100100") ++ L) (Q ++ R)) = some (B (false :: ((olfbits! "11010011111111111110011111110011110011111101010101010101010100100") ++ L)) (Q ++ R)) := by
  have h0 := es38_0 L R
  exact h0
theorem entryStep38 : run0 table 1017 ecfg38 = some ecfg39 := by
  have h := section_of_turn 18 26 ((olfbits! "1111110011111111110011111110011110011111101010101010101010100100") ++ List.replicate 241 false) ((olfbits! "11010011111111111110011111110011110011111101010101010101010100100") ++ List.replicate 241 false) (List.replicate 870 false) (by exact ecore38 (List.replicate 241 false) (rep Q 18 ++ List.replicate 870 false))
  exact h
private def e39_0 (L R : List Bool) : Z0 := ⟨1, (olfbits! "1011111111111110011111110011110011111101010101010101010100100") ++ L, (olfbits! "0100101000") ++ R⟩
private def e39_1 (L R : List Bool) : Z0 := ⟨1, (olfbits! "0110101010101001011111110011110011111101010101010101010100100") ++ L, (olfbits! "0100101000") ++ R⟩
private theorem es39_0 (L R : List Bool) : run0 table 36 (e39_0 L R) = some (e39_1 L R) := by rfl
private theorem ecore39 (L R : List Bool) : run0 table 36 (B ([true,false] ++ (olfbits! "11111111111110011111110011110011111101010101010101010100100") ++ L) (Q ++ R)) = some (B (false :: ((olfbits! "110101010101001011111110011110011111101010101010101010100100") ++ L)) (Q ++ R)) := by
  have h0 := es39_0 L R
  exact h0
theorem entryStep39 : run0 table 1079 ecfg39 = some ecfg40 := by
  have h := section_of_turn 19 36 ((olfbits! "11111111111110011111110011110011111101010101010101010100100") ++ List.replicate 241 false) ((olfbits! "110101010101001011111110011110011111101010101010101010100100") ++ List.replicate 241 false) (List.replicate 865 false) (by exact ecore39 (List.replicate 241 false) (rep Q 19 ++ List.replicate 865 false))
  exact h
private def e40_0 (L R : List Bool) : Z0 := ⟨1, (olfbits! "101111110101010101001011111110011110011111101010101010101010100100") ++ L, (olfbits! "0100101000") ++ R⟩
private def e40_1 (L R : List Bool) : Z0 := ⟨1, (olfbits! "011010011110011111111101010011111110011111101010101010101010100100") ++ L, (olfbits! "0100101000") ++ R⟩
private theorem es40_0 (L R : List Bool) : run0 table 242 (e40_0 L R) = some (e40_1 L R) := by rfl
private theorem ecore40 (L R : List Bool) : run0 table 242 (B ([true,false] ++ (olfbits! "1111110101010101001011111110011110011111101010101010101010100100") ++ L) (Q ++ R)) = some (B (false :: ((olfbits! "11010011110011111111101010011111110011111101010101010101010100100") ++ L)) (Q ++ R)) := by
  have h0 := es40_0 L R
  exact h0
theorem entryStep40 : run0 table 1285 ecfg40 = some ecfg41 := by
  have h := section_of_turn 19 242 ((olfbits! "1111110101010101001011111110011110011111101010101010101010100100") ++ List.replicate 241 false) ((olfbits! "11010011110011111111101010011111110011111101010101010101010100100") ++ List.replicate 241 false) (List.replicate 860 false) (by exact ecore40 (List.replicate 241 false) (rep Q 19 ++ List.replicate 860 false))
  exact h
private def e41_0 (L R : List Bool) : Z0 := ⟨1, (olfbits! "1011110011111111101010011111110011111101010101010101010100100") ++ L, (olfbits! "0100101000") ++ R⟩
private def e41_1 (L R : List Bool) : Z0 := ⟨1, (olfbits! "0110011111111111101010011111110011111101010101010101010100100") ++ L, (olfbits! "0100101000") ++ R⟩
private theorem es41_0 (L R : List Bool) : run0 table 22 (e41_0 L R) = some (e41_1 L R) := by rfl
private theorem ecore41 (L R : List Bool) : run0 table 22 (B ([true,false] ++ (olfbits! "11110011111111101010011111110011111101010101010101010100100") ++ L) (Q ++ R)) = some (B (false :: ((olfbits! "110011111111111101010011111110011111101010101010101010100100") ++ L)) (Q ++ R)) := by
  have h0 := es41_0 L R
  exact h0
theorem entryStep41 : run0 table 1117 ecfg41 = some ecfg42 := by
  have h := section_of_turn 20 22 ((olfbits! "11110011111111101010011111110011111101010101010101010100100") ++ List.replicate 241 false) ((olfbits! "110011111111111101010011111110011111101010101010101010100100") ++ List.replicate 241 false) (List.replicate 855 false) (by exact ecore41 (List.replicate 241 false) (rep Q 20 ++ List.replicate 855 false))
  exact h
private def e42_0 (L R : List Bool) : Z0 := ⟨1, (olfbits! "101111110011111111111101010011111110011111101010101010101010100100") ++ L, (olfbits! "0100101000") ++ R⟩
private def e42_1 (L R : List Bool) : Z0 := ⟨1, (olfbits! "011010011111111111111101010011111110011111101010101010101010100100") ++ L, (olfbits! "0100101000") ++ R⟩
private theorem es42_0 (L R : List Bool) : run0 table 26 (e42_0 L R) = some (e42_1 L R) := by rfl
private theorem ecore42 (L R : List Bool) : run0 table 26 (B ([true,false] ++ (olfbits! "1111110011111111111101010011111110011111101010101010101010100100") ++ L) (Q ++ R)) = some (B (false :: ((olfbits! "11010011111111111111101010011111110011111101010101010101010100100") ++ L)) (Q ++ R)) := by
  have h0 := es42_0 L R
  exact h0
theorem entryStep42 : run0 table 1121 ecfg42 = some ecfg43 := by
  have h := section_of_turn 20 26 ((olfbits! "1111110011111111111101010011111110011111101010101010101010100100") ++ List.replicate 241 false) ((olfbits! "11010011111111111111101010011111110011111101010101010101010100100") ++ List.replicate 241 false) (List.replicate 850 false) (by exact ecore42 (List.replicate 241 false) (rep Q 20 ++ List.replicate 850 false))
  exact h
private def e43_0 (L R : List Bool) : Z0 := ⟨1, (olfbits! "1011111111111111101010011111110011111101010101010101010100100") ++ L, (olfbits! "0100101000") ++ R⟩
private def e43_1 (L R : List Bool) : Z0 := ⟨1, (olfbits! "0110101010101010011010011111110011111101010101010101010100100") ++ L, (olfbits! "0100101000") ++ R⟩
private theorem es43_0 (L R : List Bool) : run0 table 40 (e43_0 L R) = some (e43_1 L R) := by rfl
private theorem ecore43 (L R : List Bool) : run0 table 40 (B ([true,false] ++ (olfbits! "11111111111111101010011111110011111101010101010101010100100") ++ L) (Q ++ R)) = some (B (false :: ((olfbits! "110101010101010011010011111110011111101010101010101010100100") ++ L)) (Q ++ R)) := by
  have h0 := es43_0 L R
  exact h0
theorem entryStep43 : run0 table 1187 ecfg43 = some ecfg44 := by
  have h := section_of_turn 21 40 ((olfbits! "11111111111111101010011111110011111101010101010101010100100") ++ List.replicate 241 false) ((olfbits! "110101010101010011010011111110011111101010101010101010100100") ++ List.replicate 241 false) (List.replicate 845 false) (by exact ecore43 (List.replicate 241 false) (rep Q 21 ++ List.replicate 845 false))
  exact h
private def e44_0 (L R : List Bool) : Z0 := ⟨1, (olfbits! "101111110101010101010011010011111110011111101010101010101010100100000000000") ++ L, (olfbits! "0100101000") ++ R⟩
private def e44_1 (L R : List Bool) : Z0 := ⟨3, (olfbits! "01011010100100000000000") ++ L, (olfbits! "10010110010110010101001001011001001001001011001010000100101000") ++ R⟩
private def e44_2 (L R : List Bool) : Z0 := ⟨0, (olfbits! "11100100000") ++ L, (olfbits! "01001011001011001001000001001001001001011001001001001011001010000100101000") ++ R⟩
private def e44_3 (L R : List Bool) : Z0 := ⟨1, (olfbits! "011010011110011111111111110011111111111110011111111110011110011111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private theorem es44_0 (L R : List Bool) : run0 table 800 (e44_0 L R) = some (e44_1 L R) := by rfl
private theorem es44_1 (L R : List Bool) : run0 table 800 (e44_1 L R) = some (e44_2 L R) := by rfl
private theorem es44_2 (L R : List Bool) : run0 table 282 (e44_2 L R) = some (e44_3 L R) := by rfl
private theorem ecore44 (L R : List Bool) : run0 table 1882 (B ([true,false] ++ (olfbits! "1111110101010101010011010011111110011111101010101010101010100100000000000") ++ L) (Q ++ R)) = some (B (false :: ((olfbits! "11010011110011111111111110011111111111110011111111110011110011111111111100") ++ L)) (Q ++ R)) := by
  have h0 := es44_0 L R
  have h1 := join0 h0 (es44_1 L R)
  have h2 := join0 h1 (es44_2 L R)
  exact h2
theorem entryStep44 : run0 table 3029 ecfg44 = some ecfg45 := by
  have h := section_of_turn 21 1882 ((olfbits! "1111110101010101010011010011111110011111101010101010101010100100000000000") ++ List.replicate 232 false) ((olfbits! "11010011110011111111111110011111111111110011111111110011110011111111111100") ++ List.replicate 232 false) (List.replicate 840 false) (by exact ecore44 (List.replicate 232 false) (rep Q 21 ++ List.replicate 840 false))
  exact h
private def e45_0 (L R : List Bool) : Z0 := ⟨1, (olfbits! "1011110011111111111110011111111111110011111111110011110011111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private def e45_1 (L R : List Bool) : Z0 := ⟨1, (olfbits! "0110011111111111111110011111111111110011111111110011110011111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private theorem es45_0 (L R : List Bool) : run0 table 22 (e45_0 L R) = some (e45_1 L R) := by rfl
private theorem ecore45 (L R : List Bool) : run0 table 22 (B ([true,false] ++ (olfbits! "11110011111111111110011111111111110011111111110011110011111111111100") ++ L) (Q ++ R)) = some (B (false :: ((olfbits! "110011111111111111110011111111111110011111111110011110011111111111100") ++ L)) (Q ++ R)) := by
  have h0 := es45_0 L R
  exact h0
theorem entryStep45 : run0 table 1221 ecfg45 = some ecfg46 := by
  have h := section_of_turn 22 22 ((olfbits! "11110011111111111110011111111111110011111111110011110011111111111100") ++ List.replicate 232 false) ((olfbits! "110011111111111111110011111111111110011111111110011110011111111111100") ++ List.replicate 232 false) (List.replicate 835 false) (by exact ecore45 (List.replicate 232 false) (rep Q 22 ++ List.replicate 835 false))
  exact h
private def e46_0 (L R : List Bool) : Z0 := ⟨1, (olfbits! "101111110011111111111111110011111111111110011111111110011110011111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private def e46_1 (L R : List Bool) : Z0 := ⟨1, (olfbits! "011010011111111111111111110011111111111110011111111110011110011111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private theorem es46_0 (L R : List Bool) : run0 table 26 (e46_0 L R) = some (e46_1 L R) := by rfl
private theorem ecore46 (L R : List Bool) : run0 table 26 (B ([true,false] ++ (olfbits! "1111110011111111111111110011111111111110011111111110011110011111111111100") ++ L) (Q ++ R)) = some (B (false :: ((olfbits! "11010011111111111111111110011111111111110011111111110011110011111111111100") ++ L)) (Q ++ R)) := by
  have h0 := es46_0 L R
  exact h0
theorem entryStep46 : run0 table 1225 ecfg46 = some ecfg47 := by
  have h := section_of_turn 22 26 ((olfbits! "1111110011111111111111110011111111111110011111111110011110011111111111100") ++ List.replicate 232 false) ((olfbits! "11010011111111111111111110011111111111110011111111110011110011111111111100") ++ List.replicate 232 false) (List.replicate 830 false) (by exact ecore46 (List.replicate 232 false) (rep Q 22 ++ List.replicate 830 false))
  exact h
private def e47_0 (L R : List Bool) : Z0 := ⟨1, (olfbits! "1011111111111111111110011111111111110011111111110011110011111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private def e47_1 (L R : List Bool) : Z0 := ⟨1, (olfbits! "0110101010101010101001011111111111110011111111110011110011111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private theorem es47_0 (L R : List Bool) : run0 table 48 (e47_0 L R) = some (e47_1 L R) := by rfl
private theorem ecore47 (L R : List Bool) : run0 table 48 (B ([true,false] ++ (olfbits! "11111111111111111110011111111111110011111111110011110011111111111100") ++ L) (Q ++ R)) = some (B (false :: ((olfbits! "110101010101010101001011111111111110011111111110011110011111111111100") ++ L)) (Q ++ R)) := by
  have h0 := es47_0 L R
  exact h0
theorem entryStep47 : run0 table 1299 ecfg47 = some ecfg48 := by
  have h := section_of_turn 23 48 ((olfbits! "11111111111111111110011111111111110011111111110011110011111111111100") ++ List.replicate 232 false) ((olfbits! "110101010101010101001011111111111110011111111110011110011111111111100") ++ List.replicate 232 false) (List.replicate 825 false) (by exact ecore47 (List.replicate 232 false) (rep Q 23 ++ List.replicate 825 false))
  exact h
private def e48_0 (L R : List Bool) : Z0 := ⟨1, (olfbits! "101111110101010101010101001011111111111110011111111110011110011111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private def e48_1 (L R : List Bool) : Z0 := ⟨1, (olfbits! "011010011110011110011111111101010101010011111111111110011110011111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private theorem es48_0 (L R : List Bool) : run0 table 322 (e48_0 L R) = some (e48_1 L R) := by rfl
private theorem ecore48 (L R : List Bool) : run0 table 322 (B ([true,false] ++ (olfbits! "1111110101010101010101001011111111111110011111111110011110011111111111100") ++ L) (Q ++ R)) = some (B (false :: ((olfbits! "11010011110011110011111111101010101010011111111111110011110011111111111100") ++ L)) (Q ++ R)) := by
  have h0 := es48_0 L R
  exact h0
theorem entryStep48 : run0 table 1573 ecfg48 = some ecfg49 := by
  have h := section_of_turn 23 322 ((olfbits! "1111110101010101010101001011111111111110011111111110011110011111111111100") ++ List.replicate 232 false) ((olfbits! "11010011110011110011111111101010101010011111111111110011110011111111111100") ++ List.replicate 232 false) (List.replicate 820 false) (by exact ecore48 (List.replicate 232 false) (rep Q 23 ++ List.replicate 820 false))
  exact h
private def e49_0 (L R : List Bool) : Z0 := ⟨1, (olfbits! "1011110011110011111111101010101010011111111111110011110011111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private def e49_1 (L R : List Bool) : Z0 := ⟨1, (olfbits! "0110011111110011111111101010101010011111111111110011110011111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private theorem es49_0 (L R : List Bool) : run0 table 22 (e49_0 L R) = some (e49_1 L R) := by rfl
private theorem ecore49 (L R : List Bool) : run0 table 22 (B ([true,false] ++ (olfbits! "11110011110011111111101010101010011111111111110011110011111111111100") ++ L) (Q ++ R)) = some (B (false :: ((olfbits! "110011111110011111111101010101010011111111111110011110011111111111100") ++ L)) (Q ++ R)) := by
  have h0 := es49_0 L R
  exact h0
theorem entryStep49 : run0 table 1325 ecfg49 = some ecfg50 := by
  have h := section_of_turn 24 22 ((olfbits! "11110011110011111111101010101010011111111111110011110011111111111100") ++ List.replicate 232 false) ((olfbits! "110011111110011111111101010101010011111111111110011110011111111111100") ++ List.replicate 232 false) (List.replicate 815 false) (by exact ecore49 (List.replicate 232 false) (rep Q 24 ++ List.replicate 815 false))
  exact h
private def e50_0 (L R : List Bool) : Z0 := ⟨1, (olfbits! "101111110011111110011111111101010101010011111111111110011110011111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private def e50_1 (L R : List Bool) : Z0 := ⟨1, (olfbits! "011010011111111110011111111101010101010011111111111110011110011111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private theorem es50_0 (L R : List Bool) : run0 table 26 (e50_0 L R) = some (e50_1 L R) := by rfl
private theorem ecore50 (L R : List Bool) : run0 table 26 (B ([true,false] ++ (olfbits! "1111110011111110011111111101010101010011111111111110011110011111111111100") ++ L) (Q ++ R)) = some (B (false :: ((olfbits! "11010011111111110011111111101010101010011111111111110011110011111111111100") ++ L)) (Q ++ R)) := by
  have h0 := es50_0 L R
  exact h0
theorem entryStep50 : run0 table 1329 ecfg50 = some ecfg51 := by
  have h := section_of_turn 24 26 ((olfbits! "1111110011111110011111111101010101010011111111111110011110011111111111100") ++ List.replicate 232 false) ((olfbits! "11010011111111110011111111101010101010011111111111110011110011111111111100") ++ List.replicate 232 false) (List.replicate 810 false) (by exact ecore50 (List.replicate 232 false) (rep Q 24 ++ List.replicate 810 false))
  exact h
private def e51_0 (L R : List Bool) : Z0 := ⟨1, (olfbits! "1011111111110011111111101010101010011111111111110011110011111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private def e51_1 (L R : List Bool) : Z0 := ⟨1, (olfbits! "0110101010011111111111101010101010011111111111110011110011111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private theorem es51_0 (L R : List Bool) : run0 table 34 (e51_0 L R) = some (e51_1 L R) := by rfl
private theorem ecore51 (L R : List Bool) : run0 table 34 (B ([true,false] ++ (olfbits! "11111111110011111111101010101010011111111111110011110011111111111100") ++ L) (Q ++ R)) = some (B (false :: ((olfbits! "110101010011111111111101010101010011111111111110011110011111111111100") ++ L)) (Q ++ R)) := by
  have h0 := es51_0 L R
  exact h0
theorem entryStep51 : run0 table 1389 ecfg51 = some ecfg52 := by
  have h := section_of_turn 25 34 ((olfbits! "11111111110011111111101010101010011111111111110011110011111111111100") ++ List.replicate 232 false) ((olfbits! "110101010011111111111101010101010011111111111110011110011111111111100") ++ List.replicate 232 false) (List.replicate 805 false) (by exact ecore51 (List.replicate 232 false) (rep Q 25 ++ List.replicate 805 false))
  exact h
private def e52_0 (L R : List Bool) : Z0 := ⟨1, (olfbits! "10111111010101001111111111110101010101001111111111111001111001111111111110000000") ++ L, (olfbits! "0100101000") ++ R⟩
private def e52_1 (L R : List Bool) : Z0 := ⟨3, (olfbits! "1011111111111100") ++ L, (olfbits! "01100101100100100000100101100100101100101010101010101001001010000100101000") ++ R⟩
private def e52_2 (L R : List Bool) : Z0 := ⟨1, (olfbits! "01101001111111001111001111110011111111110011110011111111110011110011111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private theorem es52_0 (L R : List Bool) : run0 table 800 (e52_0 L R) = some (e52_1 L R) := by rfl
private theorem es52_1 (L R : List Bool) : run0 table 342 (e52_1 L R) = some (e52_2 L R) := by rfl
private theorem ecore52 (L R : List Bool) : run0 table 1142 (B ([true,false] ++ (olfbits! "111111010101001111111111110101010101001111111111111001111001111111111110000000") ++ L) (Q ++ R)) = some (B (false :: ((olfbits! "1101001111111001111001111110011111111110011110011111111110011110011111111111100") ++ L)) (Q ++ R)) := by
  have h0 := es52_0 L R
  have h1 := join0 h0 (es52_1 L R)
  exact h1
theorem entryStep52 : run0 table 2497 ecfg52 = some ecfg53 := by
  have h := section_of_turn 25 1142 ((olfbits! "111111010101001111111111110101010101001111111111111001111001111111111110000000") ++ List.replicate 227 false) ((olfbits! "1101001111111001111001111110011111111110011110011111111110011110011111111111100") ++ List.replicate 227 false) (List.replicate 800 false) (by exact ecore52 (List.replicate 227 false) (rep Q 25 ++ List.replicate 800 false))
  exact h
private def e53_0 (L R : List Bool) : Z0 := ⟨1, (olfbits! "101111111001111001111110011111111110011110011111111110011110011111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private def e53_1 (L R : List Bool) : Z0 := ⟨1, (olfbits! "011010100101111001111110011111111110011110011111111110011110011111111111100") ++ L, (olfbits! "0100101000") ++ R⟩
private theorem es53_0 (L R : List Bool) : run0 table 24 (e53_0 L R) = some (e53_1 L R) := by rfl
private theorem ecore53 (L R : List Bool) : run0 table 24 (B ([true,false] ++ (olfbits! "1111111001111001111110011111111110011110011111111110011110011111111111100") ++ L) (Q ++ R)) = some (B (false :: ((olfbits! "11010100101111001111110011111111110011110011111111110011110011111111111100") ++ L)) (Q ++ R)) := by
  have h0 := es53_0 L R
  exact h0
theorem entryStep53 : run0 table 1431 ecfg53 = some ecfg54 := by
  have h := section_of_turn 26 24 ((olfbits! "1111111001111001111110011111111110011110011111111110011110011111111111100") ++ List.replicate 227 false) ((olfbits! "11010100101111001111110011111111110011110011111111110011110011111111111100") ++ List.replicate 227 false) (List.replicate 795 false) (by exact ecore53 (List.replicate 227 false) (rep Q 26 ++ List.replicate 795 false))
  exact h

theorem entryGroup1 : run0 table 34715 ecfg27 = some ecfg54 := by
  have h := entryStep27
  have h := join0 h entryStep28
  have h := join0 h entryStep29
  have h := join0 h entryStep30
  have h := join0 h entryStep31
  have h := join0 h entryStep32
  have h := join0 h entryStep33
  have h := join0 h entryStep34
  have h := join0 h entryStep35
  have h := join0 h entryStep36
  have h := join0 h entryStep37
  have h := join0 h entryStep38
  have h := join0 h entryStep39
  have h := join0 h entryStep40
  have h := join0 h entryStep41
  have h := join0 h entryStep42
  have h := join0 h entryStep43
  have h := join0 h entryStep44
  have h := join0 h entryStep45
  have h := join0 h entryStep46
  have h := join0 h entryStep47
  have h := join0 h entryStep48
  have h := join0 h entryStep49
  have h := join0 h entryStep50
  have h := join0 h entryStep51
  have h := join0 h entryStep52
  have h := join0 h entryStep53
  exact h

end BB6.Agent9Raw55OLF874Cycle
