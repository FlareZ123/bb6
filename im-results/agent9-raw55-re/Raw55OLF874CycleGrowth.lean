import Raw55OLF874CyclePhase0
import Raw55OLF874CyclePhase1
import Raw55OLF874CyclePhase2
import Raw55OLF874CyclePhase3
import Raw55OLF874CyclePhase4
import Raw55OLF874CyclePhase5
import Raw55OLF874CyclePhase6
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent9Raw55OLF874Cycle
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent9Raw55OLF874Macro
open BB6.Agent9Raw55OLF874Packets BB6.Agent9Raw55OLF874Alternating BB6.Agent9Raw55OLF874Heterogeneous

def familyLeft (x : Nat) : List Bool := H ++ rep P (106+17*x) ++ word0 x
theorem cycleSections (n x : Nat) (L R : List Bool) : run0 table (1768*n+66172+6580*x) (B (H ++ rep P n ++ word0 x ++ (olfbits! "000000000000000000000000000000000000000000000") ++ L) (rep fiveZeros 34 ++ R)) = some (B (H ++ rep P n ++ word34 x ++ L) R) := by
  have h0 := section0 n x ((olfbits! "000000000000000000000000000000000000000000000") ++ L) (rep fiveZeros 33 ++ R)
  have h := h0
  have h1 := section1 n x ((olfbits! "000000000000000000000000000000000000000000000") ++ L) (rep fiveZeros 32 ++ R)
  have h := join0 h (by simpa only [List.append_assoc] using h1)
  have h2 := section2 n x ((olfbits! "000000000000000000000000000000000000000000000") ++ L) (rep fiveZeros 31 ++ R)
  have h := join0 h (by simpa only [List.append_assoc] using h2)
  have h3 := section3 n x ((olfbits! "00000000000000000000000000000000") ++ L) (rep fiveZeros 30 ++ R)
  have h := join0 h (by simpa only [List.append_assoc] using h3)
  have h4 := section4 n x ((olfbits! "00000000000000000000000000000000") ++ L) (rep fiveZeros 29 ++ R)
  have h := join0 h (by simpa only [List.append_assoc] using h4)
  have h5 := section5 n x ((olfbits! "00000000000000000000000000000000") ++ L) (rep fiveZeros 28 ++ R)
  have h := join0 h (by simpa only [List.append_assoc] using h5)
  have h6 := section6 n x ((olfbits! "00000000000000000000000000000000") ++ L) (rep fiveZeros 27 ++ R)
  have h := join0 h (by simpa only [List.append_assoc] using h6)
  have h7 := section7 n x ((olfbits! "000000000000000000000000000") ++ L) (rep fiveZeros 26 ++ R)
  have h := join0 h (by simpa only [List.append_assoc] using h7)
  have h8 := section8 n x ((olfbits! "000000000000000000000000000") ++ L) (rep fiveZeros 25 ++ R)
  have h := join0 h (by simpa only [List.append_assoc] using h8)
  have h9 := section9 n x ((olfbits! "000000000000000000000000000") ++ L) (rep fiveZeros 24 ++ R)
  have h := join0 h (by simpa only [List.append_assoc] using h9)
  have h10 := section10 n x ((olfbits! "000000000000000000000000000") ++ L) (rep fiveZeros 23 ++ R)
  have h := join0 h (by simpa only [List.append_assoc] using h10)
  have h11 := section11 n x ((olfbits! "000000000000000000000000000") ++ L) (rep fiveZeros 22 ++ R)
  have h := join0 h (by simpa only [List.append_assoc] using h11)
  have h12 := section12 n x ((olfbits! "000000000000000000000000000") ++ L) (rep fiveZeros 21 ++ R)
  have h := join0 h (by simpa only [List.append_assoc] using h12)
  have h13 := section13 n x ((olfbits! "0000000000000000000") ++ L) (rep fiveZeros 20 ++ R)
  have h := join0 h (by simpa only [List.append_assoc] using h13)
  have h14 := section14 n x ((olfbits! "0000000000000000000") ++ L) (rep fiveZeros 19 ++ R)
  have h := join0 h (by simpa only [List.append_assoc] using h14)
  have h15 := section15 n x ((olfbits! "0000000000000000000") ++ L) (rep fiveZeros 18 ++ R)
  have h := join0 h (by simpa only [List.append_assoc] using h15)
  have h16 := section16 n x ((olfbits! "0000000000000000000") ++ L) (rep fiveZeros 17 ++ R)
  have h := join0 h (by simpa only [List.append_assoc] using h16)
  have h17 := section17 n x ((olfbits! "00000000000") ++ L) (rep fiveZeros 16 ++ R)
  have h := join0 h (by simpa only [List.append_assoc] using h17)
  have h18 := section18 n x ((olfbits! "00000000000") ++ L) (rep fiveZeros 15 ++ R)
  have h := join0 h (by simpa only [List.append_assoc] using h18)
  have h19 := section19 n x ((olfbits! "00000000000") ++ L) (rep fiveZeros 14 ++ R)
  have h := join0 h (by simpa only [List.append_assoc] using h19)
  have h20 := section20 n x ((olfbits! "00000000000") ++ L) (rep fiveZeros 13 ++ R)
  have h := join0 h (by simpa only [List.append_assoc] using h20)
  have h21 := section21 n x ((olfbits! "00000000000") ++ L) (rep fiveZeros 12 ++ R)
  have h := join0 h (by simpa only [List.append_assoc] using h21)
  have h22 := section22 n x ((olfbits! "00000000000") ++ L) (rep fiveZeros 11 ++ R)
  have h := join0 h (by simpa only [List.append_assoc] using h22)
  have h23 := section23 n x ((olfbits! "0000000000") ++ L) (rep fiveZeros 10 ++ R)
  have h := join0 h (by simpa only [List.append_assoc] using h23)
  have h24 := section24 n x ((olfbits! "0000000000") ++ L) (rep fiveZeros 9 ++ R)
  have h := join0 h (by simpa only [List.append_assoc] using h24)
  have h25 := section25 n x ((olfbits! "0000000000") ++ L) (rep fiveZeros 8 ++ R)
  have h := join0 h (by simpa only [List.append_assoc] using h25)
  have h26 := section26 n x ((olfbits! "0000000000") ++ L) (rep fiveZeros 7 ++ R)
  have h := join0 h (by simpa only [List.append_assoc] using h26)
  have h27 := section27 n x ((olfbits! "0000000000") ++ L) (rep fiveZeros 6 ++ R)
  have h := join0 h (by simpa only [List.append_assoc] using h27)
  have h28 := section28 n x ((olfbits! "0000000000") ++ L) (rep fiveZeros 5 ++ R)
  have h := join0 h (by simpa only [List.append_assoc] using h28)
  have h29 := section29 n x ((olfbits! "000000") ++ L) (rep fiveZeros 4 ++ R)
  have h := join0 h (by simpa only [List.append_assoc] using h29)
  have h30 := section30 n x ((olfbits! "000000") ++ L) (rep fiveZeros 3 ++ R)
  have h := join0 h (by simpa only [List.append_assoc] using h30)
  have h31 := section31 n x ((olfbits! "000000") ++ L) (rep fiveZeros 2 ++ R)
  have h := join0 h (by simpa only [List.append_assoc] using h31)
  have h32 := section32 n x ((olfbits! "000000") ++ L) (rep fiveZeros 1 ++ R)
  have h := join0 h (by simpa only [List.append_assoc] using h32)
  have h33 := section33 n x ((olfbits! "") ++ L) (rep fiveZeros 0 ++ R)
  have h := join0 h (by simpa only [List.append_assoc] using h33)
  convert h using 1 <;> try omega <;> simp only [rep, List.append_assoc, List.nil_append]

#print axioms cycleSections

end BB6.Agent9Raw55OLF874Cycle
