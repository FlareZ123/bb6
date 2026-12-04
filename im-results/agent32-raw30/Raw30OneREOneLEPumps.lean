import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent32Raw30OneREOneLEPumps
open BB6Coverage BB6Coverage.Agent31Pump
def w (s : String) : List Bool := s.toList.map (· == '1')
namespace R1
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨true,true,5⟩)
  | 4,false => some (some ⟨true,false,4⟩)
  | 4,true => some (some ⟨false,false,1⟩)
  | 5,false => some (some ⟨false,true,0⟩)
  | _,_ => none
theorem seed0 : run0 table 40 ⟨0,w "",w ""⟩ = some ⟨0,w "11",w "0001001"⟩ := rfl
theorem seed40 : run0 table 40 ⟨0,w "11",w "0001001"⟩ = some ⟨0,w "101011111011",w ""⟩ := rfl
theorem seed80 : run0 table 40 ⟨0,w "101011111011",w ""⟩ = some ⟨0,w "11",w "0010100001001"⟩ := rfl
theorem seed120 : run0 table 40 ⟨0,w "11",w "0010100001001"⟩ = some ⟨0,w "101111",w "01010001001"⟩ := rfl
theorem seed160 : run0 table 40 ⟨0,w "101111",w "01010001001"⟩ = some ⟨1,w "011",w "100000010011001"⟩ := rfl
theorem seed200 : run0 table 40 ⟨1,w "011",w "100000010011001"⟩ = some ⟨2,w "011",w "00010010010011001"⟩ := rfl
theorem seed240 : run0 table 40 ⟨2,w "011",w "00010010010011001"⟩ = some ⟨3,w "10111011111011",w "0011001"⟩ := rfl
theorem seed280 : run0 table 40 ⟨3,w "10111011111011",w "0011001"⟩ = some ⟨0,w "111011",w "000010100100001"⟩ := rfl
theorem seed320 : run0 table 40 ⟨0,w "111011",w "000010100100001"⟩ = some ⟨0,w "1011",w "0101100010100100001"⟩ := rfl
theorem seed360 : run0 table 40 ⟨0,w "1011",w "0101100010100100001"⟩ = some ⟨4,w "1111111111",w "1100100100001"⟩ := rfl
theorem seed400 : run0 table 40 ⟨4,w "1111111111",w "1100100100001"⟩ = some ⟨1,w "0111",w "001010101100100100001"⟩ := rfl
theorem seed440 : run0 table 40 ⟨1,w "0111",w "001010101100100100001"⟩ = some ⟨4,w "011110111011",w "101100100100001"⟩ := rfl
theorem seed480 : run0 table 40 ⟨4,w "011110111011",w "101100100100001"⟩ = some ⟨1,w "11111111111011",w "0000100100001"⟩ := rfl
theorem seed520 : run0 table 40 ⟨1,w "11111111111011",w "0000100100001"⟩ = some ⟨0,w "101011",w "10100000010000100100001"⟩ := rfl
theorem seed560 : run0 table 40 ⟨0,w "101011",w "10100000010000100100001"⟩ = some ⟨0,w "10111111",w "001010010000100100001"⟩ := rfl
theorem seed600 : run0 table 40 ⟨0,w "10111111",w "001010010000100100001"⟩ = some ⟨2,w "11111011",w "00010010010000100100001"⟩ := rfl
theorem seed640 : run0 table 40 ⟨2,w "11111011",w "00010010010000100100001"⟩ = some ⟨3,w "10111011",w "0010010010010000100100001"⟩ := rfl
theorem seed680 : run0 table 40 ⟨3,w "10111011",w "0010010010010000100100001"⟩ = some ⟨0,w "101011111011111011",w "010000100100001"⟩ := rfl
theorem seed720 : run0 table 40 ⟨0,w "101011111011111011",w "010000100100001"⟩ = some ⟨0,w "01111010111011111011111011",w "0001011"⟩ := rfl
theorem seed760 : run0 table 40 ⟨0,w "01111010111011111011111011",w "0001011"⟩ = some ⟨0,w "1011111011111011",w "00000100100010011"⟩ := rfl
theorem seed800 : run0 table 13 ⟨0,w "1011111011111011",w "00000100100010011"⟩ = some ⟨0,w "1111011111011",w "00010100100100010011"⟩ := rfl
theorem seed : run0 table 813 ⟨0,[],[]⟩ = some ⟨0,w "1111011111011",w "00010100100100010011"⟩ := by
  exact (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 seed0 seed40) seed80) seed120) seed160) seed200) seed240) seed280) seed320) seed360) seed400) seed440) seed480) seed520) seed560) seed600) seed640) seed680) seed720) seed760) seed800)
theorem cycle0 (R : List Bool) : run0 table 8 ⟨0,w "1111011111011",w "000101" ++ R⟩ = some ⟨1,w "01111111011",w "10000101" ++ R⟩ := rfl
theorem cycle8 (R : List Bool) : run0 table 8 ⟨1,w "01111111011",w "10000101" ++ R⟩ = some ⟨0,w "1111011",w "000101000101" ++ R⟩ := rfl
theorem cycle16 (R : List Bool) : run0 table 8 ⟨0,w "1111011",w "000101000101" ++ R⟩ = some ⟨1,w "01111",w "10000101000101" ++ R⟩ := rfl
theorem cycle24 (R : List Bool) : run0 table 8 ⟨1,w "01111",w "10000101000101" ++ R⟩ = some ⟨0,w "1",w "000101000101000101" ++ R⟩ := rfl
theorem cycle32 (R : List Bool) : run0 table 8 ⟨0,w "1",w "000101000101000101" ++ R⟩ = some ⟨4,w "1111",w "1101000101000101" ++ R⟩ := rfl
theorem cycle40 (R : List Bool) : run0 table 8 ⟨4,w "1111",w "1101000101000101" ++ R⟩ = some ⟨5,w "01011",w "1101000101000101" ++ R⟩ := rfl
theorem cycle48 (R : List Bool) : run0 table 8 ⟨5,w "01011",w "1101000101000101" ++ R⟩ = some ⟨0,w "11011",w "1011000101000101" ++ R⟩ := rfl
theorem cycle56 (R : List Bool) : run0 table 8 ⟨0,w "11011",w "1011000101000101" ++ R⟩ = some ⟨0,w "0101111",w "01000101000101" ++ R⟩ := rfl
theorem cycle64 (R : List Bool) : run0 table 8 ⟨0,w "0101111",w "01000101000101" ++ R⟩ = some ⟨0,w "01111",w "0010100101000101" ++ R⟩ := rfl
theorem cycle72 (R : List Bool) : run0 table 8 ⟨0,w "01111",w "0010100101000101" ++ R⟩ = some ⟨2,w "01110111111",w "0101000101" ++ R⟩ := rfl
theorem cycle80 (R : List Bool) : run0 table 8 ⟨2,w "01110111111",w "0101000101" ++ R⟩ = some ⟨0,w "110111111",w "001001000101" ++ R⟩ := rfl
theorem cycle88 (R : List Bool) : run0 table 8 ⟨0,w "110111111",w "001001000101" ++ R⟩ = some ⟨4,w "01111111111",w "1001000101" ++ R⟩ := rfl
theorem cycle96 (R : List Bool) : run0 table 8 ⟨4,w "01111111111",w "1001000101" ++ R⟩ = some ⟨0,w "111",w "000001011001000101" ++ R⟩ := rfl
theorem cycle104 (R : List Bool) : run0 table 8 ⟨0,w "111",w "000001011001000101" ++ R⟩ = some ⟨2,w "1111",w "000001011001000101" ++ R⟩ := rfl
theorem cycle112 (R : List Bool) : run0 table 8 ⟨2,w "1111",w "000001011001000101" ++ R⟩ = some ⟨2,w "011",w "10100001011001000101" ++ R⟩ := rfl
theorem cycle120 (R : List Bool) : run0 table 8 ⟨2,w "011",w "10100001011001000101" ++ R⟩ = some ⟨1,w "0111011",w "1001011001000101" ++ R⟩ := rfl
theorem cycle128 (R : List Bool) : run0 table 8 ⟨1,w "0111011",w "1001011001000101" ++ R⟩ = some ⟨0,w "011",w "00010101011001000101" ++ R⟩ := rfl
theorem cycle136 (R : List Bool) : run0 table 8 ⟨0,w "011",w "00010101011001000101" ++ R⟩ = some ⟨0,w "11111",w "100101011001000101" ++ R⟩ := rfl
theorem cycle144 (R : List Bool) : run0 table 8 ⟨0,w "11111",w "100101011001000101" ++ R⟩ = some ⟨3,w "0011",w "00100101011001000101" ++ R⟩ := rfl
theorem cycle152 (R : List Bool) : run0 table 8 ⟨3,w "0011",w "00100101011001000101" ++ R⟩ = some ⟨0,w "",w "001010100101011001000101" ++ R⟩ := rfl
theorem cycle160 (R : List Bool) : run0 table 8 ⟨0,w "",w "001010100101011001000101" ++ R⟩ = some ⟨2,w "0111011",w "100101011001000101" ++ R⟩ := rfl
theorem cycle168 (R : List Bool) : run0 table 8 ⟨2,w "0111011",w "100101011001000101" ++ R⟩ = some ⟨2,w "11110111011",w "01011001000101" ++ R⟩ := rfl
theorem cycle176 (R : List Bool) : run0 table 8 ⟨2,w "11110111011",w "01011001000101" ++ R⟩ = some ⟨2,w "011111011",w "1011011001000101" ++ R⟩ := rfl
theorem cycle184 (R : List Bool) : run0 table 8 ⟨2,w "011111011",w "1011011001000101" ++ R⟩ = some ⟨4,w "1111011111011",w "111001000101" ++ R⟩ := rfl
theorem cycle192 (R : List Bool) : run0 table 8 ⟨4,w "1111011111011",w "111001000101" ++ R⟩ = some ⟨5,w "0101111111011",w "111001000101" ++ R⟩ := rfl
theorem cycle200 (R : List Bool) : run0 table 8 ⟨5,w "0101111111011",w "111001000101" ++ R⟩ = some ⟨0,w "1101111111011",w "010001000101" ++ R⟩ := rfl
theorem cycle208 (R : List Bool) : run0 table 8 ⟨0,w "1101111111011",w "010001000101" ++ R⟩ = some ⟨4,w "111111111111011",w "0001000101" ++ R⟩ := rfl
theorem cycle216 (R : List Bool) : run0 table 8 ⟨4,w "111111111111011",w "0001000101" ++ R⟩ = some ⟨0,w "1111011",w "000000100001000101" ++ R⟩ := rfl
theorem cycle224 (R : List Bool) : run0 table 8 ⟨0,w "1111011",w "000000100001000101" ++ R⟩ = some ⟨1,w "01111",w "10000000100001000101" ++ R⟩ := rfl
theorem cycle232 (R : List Bool) : run0 table 8 ⟨1,w "01111",w "10000000100001000101" ++ R⟩ = some ⟨0,w "1",w "000101000000100001000101" ++ R⟩ := rfl
theorem cycle240 (R : List Bool) : run0 table 8 ⟨0,w "1",w "000101000000100001000101" ++ R⟩ = some ⟨4,w "1111",w "1101000000100001000101" ++ R⟩ := rfl
theorem cycle248 (R : List Bool) : run0 table 8 ⟨4,w "1111",w "1101000000100001000101" ++ R⟩ = some ⟨5,w "01011",w "1101000000100001000101" ++ R⟩ := rfl
theorem cycle256 (R : List Bool) : run0 table 8 ⟨5,w "01011",w "1101000000100001000101" ++ R⟩ = some ⟨0,w "11011",w "1011000000100001000101" ++ R⟩ := rfl
theorem cycle264 (R : List Bool) : run0 table 8 ⟨0,w "11011",w "1011000000100001000101" ++ R⟩ = some ⟨0,w "0101111",w "01000000100001000101" ++ R⟩ := rfl
theorem cycle272 (R : List Bool) : run0 table 8 ⟨0,w "0101111",w "01000000100001000101" ++ R⟩ = some ⟨0,w "01111",w "0010100000100001000101" ++ R⟩ := rfl
theorem cycle280 (R : List Bool) : run0 table 8 ⟨0,w "01111",w "0010100000100001000101" ++ R⟩ = some ⟨2,w "01110111111",w "0000100001000101" ++ R⟩ := rfl
theorem cycle288 (R : List Bool) : run0 table 8 ⟨2,w "01110111111",w "0000100001000101" ++ R⟩ = some ⟨0,w "110111111",w "010100100001000101" ++ R⟩ := rfl
theorem cycle296 (R : List Bool) : run0 table 8 ⟨0,w "110111111",w "010100100001000101" ++ R⟩ = some ⟨4,w "11111111111",w "0100100001000101" ++ R⟩ := rfl
theorem cycle304 (R : List Bool) : run0 table 8 ⟨4,w "11111111111",w "0100100001000101" ++ R⟩ = some ⟨0,w "111",w "000000100100100001000101" ++ R⟩ := rfl
theorem cycle312 (R : List Bool) : run0 table 8 ⟨0,w "111",w "000000100100100001000101" ++ R⟩ = some ⟨2,w "1111",w "000000100100100001000101" ++ R⟩ := rfl
theorem cycle320 (R : List Bool) : run0 table 8 ⟨2,w "1111",w "000000100100100001000101" ++ R⟩ = some ⟨2,w "011",w "10100000100100100001000101" ++ R⟩ := rfl
theorem cycle328 (R : List Bool) : run0 table 8 ⟨2,w "011",w "10100000100100100001000101" ++ R⟩ = some ⟨1,w "0111011",w "1000100100100001000101" ++ R⟩ := rfl
theorem cycle336 (R : List Bool) : run0 table 8 ⟨1,w "0111011",w "1000100100100001000101" ++ R⟩ = some ⟨0,w "011",w "00010100100100100001000101" ++ R⟩ := rfl
theorem cycle344 (R : List Bool) : run0 table 8 ⟨0,w "011",w "00010100100100100001000101" ++ R⟩ = some ⟨0,w "11111",w "100100100100100001000101" ++ R⟩ := rfl
theorem cycle352 (R : List Bool) : run0 table 8 ⟨0,w "11111",w "100100100100100001000101" ++ R⟩ = some ⟨3,w "0011",w "00100100100100100001000101" ++ R⟩ := rfl
theorem cycle360 (R : List Bool) : run0 table 8 ⟨3,w "0011",w "00100100100100100001000101" ++ R⟩ = some ⟨0,w "",w "001010100100100100100001000101" ++ R⟩ := rfl
theorem cycle368 (R : List Bool) : run0 table 8 ⟨0,w "",w "001010100100100100100001000101" ++ R⟩ = some ⟨2,w "0111011",w "100100100100100001000101" ++ R⟩ := rfl
theorem cycle376 (R : List Bool) : run0 table 8 ⟨2,w "0111011",w "100100100100100001000101" ++ R⟩ = some ⟨2,w "11110111011",w "00100100100001000101" ++ R⟩ := rfl
theorem cycle384 (R : List Bool) : run0 table 8 ⟨2,w "11110111011",w "00100100100001000101" ++ R⟩ = some ⟨2,w "011111011",w "1010100100100001000101" ++ R⟩ := rfl
theorem cycle392 (R : List Bool) : run0 table 8 ⟨2,w "011111011",w "1010100100100001000101" ++ R⟩ = some ⟨5,w "010111011111011",w "0100100001000101" ++ R⟩ := rfl
theorem cycle400 (R : List Bool) : run0 table 8 ⟨5,w "010111011111011",w "0100100001000101" ++ R⟩ = some ⟨4,w "11110111011111011",w "10100001000101" ++ R⟩ := rfl
theorem cycle408 (R : List Bool) : run0 table 8 ⟨4,w "11110111011111011",w "10100001000101" ++ R⟩ = some ⟨5,w "01011111011111011",w "10100001000101" ++ R⟩ := rfl
theorem cycle416 (R : List Bool) : run0 table 8 ⟨5,w "01011111011111011",w "10100001000101" ++ R⟩ = some ⟨1,w "01010111011111011111011",w "01000101" ++ R⟩ := rfl
theorem cycle424 (R : List Bool) : run0 table 8 ⟨1,w "01010111011111011111011",w "01000101" ++ R⟩ = some ⟨4,w "11101011010111011111011111011",w "11" ++ R⟩ := rfl
theorem cycle432 (R : List Bool) : run0 table 8 ⟨4,w "11101011010111011111011111011",w "11" ++ R⟩ = some ⟨1,w "111011010111011111011111011",w "0111" ++ R⟩ := rfl
theorem cycle440 (R : List Bool) : run0 table 8 ⟨1,w "111011010111011111011111011",w "0111" ++ R⟩ = some ⟨0,w "10101111010111011111011111011",w "11" ++ R⟩ := rfl
theorem cycle448 (R : List Bool) : run0 table 8 ⟨0,w "10101111010111011111011111011",w "11" ++ R⟩ = some ⟨0,w "101111010111011111011111011",w "0010" ++ R⟩ := rfl
theorem cycle456 (R : List Bool) : run0 table 8 ⟨0,w "101111010111011111011111011",w "0010" ++ R⟩ = some ⟨1,w "11111111010111011111011111011",w "00" ++ R⟩ := rfl
theorem cycle464 (R : List Bool) : run0 table 8 ⟨1,w "11111111010111011111011111011",w "00" ++ R⟩ = some ⟨0,w "010111011111011111011",w "0000000100" ++ R⟩ := rfl
theorem cycle472 (R : List Bool) : run0 table 8 ⟨0,w "010111011111011111011",w "0000000100" ++ R⟩ = some ⟨1,w "11110111011111011111011",w "01000100" ++ R⟩ := rfl
theorem cycle480 (R : List Bool) : run0 table 8 ⟨1,w "11110111011111011111011",w "01000100" ++ R⟩ = some ⟨1,w "011111011111011111011",w "1101000100" ++ R⟩ := rfl
theorem cycle488 (R : List Bool) : run0 table 8 ⟨1,w "011111011111011111011",w "1101000100" ++ R⟩ = some ⟨0,w "11011111011111011",w "00001001000100" ++ R⟩ := rfl
theorem cycle496 (R : List Bool) : run0 table 8 ⟨0,w "11011111011111011",w "00001001000100" ++ R⟩ = some ⟨4,w "0111111111011111011",w "001001000100" ++ R⟩ := rfl
theorem cycle504 (R : List Bool) : run0 table 6 ⟨4,w "0111111111011111011",w "001001000100" ++ R⟩ = some ⟨0,w "1111011111011",w "000101001001000100" ++ R⟩ := rfl
theorem cycle (R : List Bool) : run0 table 510 ⟨0,w "1111011111011",w "000101" ++ R⟩ = some ⟨0,w "1111011111011",w "000101" ++ w "001001000100" ++ R⟩ := by
  exact (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (cycle0 R) (cycle8 R)) (cycle16 R)) (cycle24 R)) (cycle32 R)) (cycle40 R)) (cycle48 R)) (cycle56 R)) (cycle64 R)) (cycle72 R)) (cycle80 R)) (cycle88 R)) (cycle96 R)) (cycle104 R)) (cycle112 R)) (cycle120 R)) (cycle128 R)) (cycle136 R)) (cycle144 R)) (cycle152 R)) (cycle160 R)) (cycle168 R)) (cycle176 R)) (cycle184 R)) (cycle192 R)) (cycle200 R)) (cycle208 R)) (cycle216 R)) (cycle224 R)) (cycle232 R)) (cycle240 R)) (cycle248 R)) (cycle256 R)) (cycle264 R)) (cycle272 R)) (cycle280 R)) (cycle288 R)) (cycle296 R)) (cycle304 R)) (cycle312 R)) (cycle320 R)) (cycle328 R)) (cycle336 R)) (cycle344 R)) (cycle352 R)) (cycle360 R)) (cycle368 R)) (cycle376 R)) (cycle384 R)) (cycle392 R)) (cycle400 R)) (cycle408 R)) (cycle416 R)) (cycle424 R)) (cycle432 R)) (cycle440 R)) (cycle448 R)) (cycle456 R)) (cycle464 R)) (cycle472 R)) (cycle480 R)) (cycle488 R)) (cycle496 R)) (cycle504 R))
def family (n : Nat) : Z0 := ⟨0,w "1111011111011",w "000101" ++ (rep (w "001001000100") n ++ w "00100100010011")⟩
theorem first : run0 table 813 ⟨0,[],[]⟩ = some (family 0) := seed
theorem growth (n : Nat) : run0 table 510 (family n) = some (family (n+1)) := by
  have H := cycle (rep (w "001001000100") n ++ w "00100100010011")
  simpa only [family,rep,List.append_assoc] using H
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 813 (fun _ => 510) first (by intro; decide) growth m hm
#print axioms never
end R1
namespace R5
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨false,false,3⟩)
  | 4,false => some (some ⟨true,false,4⟩)
  | 4,true => some (some ⟨false,true,5⟩)
  | 5,false => some (some ⟨false,true,0⟩)
  | 5,true => some (some ⟨true,true,3⟩)
  | _,_ => none
theorem seed0 : run0 table 40 ⟨0,w "",w ""⟩ = some ⟨2,w "111",w "01010"⟩ := rfl
theorem seed40 : run0 table 40 ⟨2,w "111",w "01010"⟩ = some ⟨3,w "10110111",w "00"⟩ := rfl
theorem seed80 : run0 table 40 ⟨3,w "10110111",w "00"⟩ = some ⟨1,w "0110111111",w "0110"⟩ := rfl
theorem seed120 : run0 table 40 ⟨1,w "0110111111",w "0110"⟩ = some ⟨1,w "111",w "100000100010"⟩ := rfl
theorem seed160 : run0 table 40 ⟨1,w "111",w "100000100010"⟩ = some ⟨1,w "1100111",w "0010100010"⟩ := rfl
theorem seed200 : run0 table 40 ⟨1,w "1100111",w "0010100010"⟩ = some ⟨4,w "0111",w "00100010100010"⟩ := rfl
theorem seed240 : run0 table 40 ⟨4,w "0111",w "00100010100010"⟩ = some ⟨2,w "010111",w "01000010100010"⟩ := rfl
theorem seed280 : run0 table 40 ⟨2,w "010111",w "01000010100010"⟩ = some ⟨1,w "011101110111",w "00010010"⟩ := rfl
theorem seed320 : run0 table 40 ⟨1,w "011101110111",w "00010010"⟩ = some ⟨2,w "111111",w "00001001000010"⟩ := rfl
theorem seed360 : run0 table 40 ⟨2,w "111111",w "00001001000010"⟩ = some ⟨5,w "1011",w "100010001001000010"⟩ := rfl
theorem seed400 : run0 table 40 ⟨5,w "1011",w "100010001001000010"⟩ = some ⟨2,w "1110111100111",w "0101000010"⟩ := rfl
theorem seed440 : run0 table 40 ⟨2,w "1110111100111",w "0101000010"⟩ = some ⟨3,w "10110111111100111",w "000010"⟩ := rfl
theorem seed480 : run0 table 40 ⟨3,w "10110111111100111",w "000010"⟩ = some ⟨3,w "0010111100111111111100111",w "0010"⟩ := rfl
theorem seed520 : run0 table 40 ⟨3,w "0010111100111111111100111",w "0010"⟩ = some ⟨3,w "010110111111111100111",w "00100010"⟩ := rfl
theorem seed560 : run0 table 40 ⟨3,w "010110111111111100111",w "00100010"⟩ = some ⟨3,w "010110111",w "00000000100000100010"⟩ := rfl
theorem seed600 : run0 table 40 ⟨3,w "010110111",w "00000000100000100010"⟩ = some ⟨1,w "11",w "0100100000000000100000100010"⟩ := rfl
theorem seed640 : run0 table 40 ⟨1,w "11",w "0100100000000000100000100010"⟩ = some ⟨1,w "011001110111",w "10000000100000100010"⟩ := rfl
theorem seed680 : run0 table 40 ⟨1,w "011001110111",w "10000000100000100010"⟩ = some ⟨3,w "110111110111",w "01000000100000100010"⟩ := rfl
theorem seed720 : run0 table 40 ⟨3,w "110111110111",w "01000000100000100010"⟩ = some ⟨3,w "10111",w "0010010001000000100000100010"⟩ := rfl
theorem seed760 : run0 table 40 ⟨3,w "10111",w "0010010001000000100000100010"⟩ = some ⟨2,w "1110111100111",w "0001000000100000100010"⟩ := rfl
theorem seed800 : run0 table 40 ⟨2,w "1110111100111",w "0001000000100000100010"⟩ = some ⟨1,w "0110111",w "0100100001000000100000100010"⟩ := rfl
theorem seed840 : run0 table 40 ⟨1,w "0110111",w "0100100001000000100000100010"⟩ = some ⟨1,w "",w "000100100000100001000000100000100010"⟩ := rfl
theorem seed880 : run0 table 40 ⟨1,w "",w "000100100000100001000000100000100010"⟩ = some ⟨4,w "01111001110111",w "100001000000100000100010"⟩ := rfl
theorem seed920 : run0 table 40 ⟨4,w "01111001110111",w "100001000000100000100010"⟩ = some ⟨1,w "0111001111110111",w "0101000000100000100010"⟩ := rfl
theorem seed960 : run0 table 40 ⟨1,w "0111001111110111",w "0101000000100000100010"⟩ = some ⟨1,w "11110111",w "000010001001000000100000100010"⟩ := rfl
theorem seed1000 : run0 table 40 ⟨1,w "11110111",w "000010001001000000100000100010"⟩ = some ⟨1,w "1",w "00100010000010001001000000100000100010"⟩ := rfl
theorem seed1040 : run0 table 40 ⟨1,w "1",w "00100010000010001001000000100000100010"⟩ = some ⟨4,w "011100111100111100111",w "01000000100000100010"⟩ := rfl
theorem seed1080 : run0 table 40 ⟨4,w "011100111100111100111",w "01000000100000100010"⟩ = some ⟨1,w "01100111111100111100111",w "010000100000100010"⟩ := rfl
theorem seed1120 : run0 table 40 ⟨1,w "01100111111100111100111",w "010000100000100010"⟩ = some ⟨3,w "10111100111111111100111100111",w "100000100010"⟩ := rfl
theorem seed1160 : run0 table 37 ⟨3,w "10111100111111111100111100111",w "100000100010"⟩ = some ⟨1,w "11111111100111100111",w "000100010100000100010"⟩ := rfl
theorem seed : run0 table 1197 ⟨0,[],[]⟩ = some ⟨1,w "11111111100111100111",w "000100010100000100010"⟩ := by
  exact (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 seed0 seed40) seed80) seed120) seed160) seed200) seed240) seed280) seed320) seed360) seed400) seed440) seed480) seed520) seed560) seed600) seed640) seed680) seed720) seed760) seed800) seed840) seed880) seed920) seed960) seed1000) seed1040) seed1080) seed1120) seed1160)
theorem cycle0 (R : List Bool) : run0 table 8 ⟨1,w "11111111100111100111",w "" ++ R⟩ = some ⟨1,w "100111100111",w "00000000" ++ R⟩ := rfl
theorem cycle8 (R : List Bool) : run0 table 8 ⟨1,w "100111100111",w "00000000" ++ R⟩ = some ⟨5,w "10110111100111",w "000000" ++ R⟩ := rfl
theorem cycle16 (R : List Bool) : run0 table 8 ⟨5,w "10110111100111",w "000000" ++ R⟩ = some ⟨1,w "110111100111",w "01000000" ++ R⟩ := rfl
theorem cycle24 (R : List Bool) : run0 table 8 ⟨1,w "110111100111",w "01000000" ++ R⟩ = some ⟨4,w "111111100111",w "11000000" ++ R⟩ := rfl
theorem cycle32 (R : List Bool) : run0 table 8 ⟨4,w "111111100111",w "11000000" ++ R⟩ = some ⟨1,w "11100111",w "000100000000" ++ R⟩ := rfl
theorem cycle40 (R : List Bool) : run0 table 8 ⟨1,w "11100111",w "000100000000" ++ R⟩ = some ⟨4,w "01110111",w "000100000000" ++ R⟩ := rfl
theorem cycle48 (R : List Bool) : run0 table 8 ⟨4,w "01110111",w "000100000000" ++ R⟩ = some ⟨3,w "01110111",w "000100000000" ++ R⟩ := rfl
theorem cycle56 (R : List Bool) : run0 table 8 ⟨3,w "01110111",w "000100000000" ++ R⟩ = some ⟨2,w "111111",w "01000100000000" ++ R⟩ := rfl
theorem cycle64 (R : List Bool) : run0 table 8 ⟨2,w "111111",w "01000100000000" ++ R⟩ = some ⟨1,w "1111",w "0100000100000000" ++ R⟩ := rfl
theorem cycle72 (R : List Bool) : run0 table 8 ⟨1,w "1111",w "0100000100000000" ++ R⟩ = some ⟨2,w "111",w "000100000100000000" ++ R⟩ := rfl
theorem cycle80 (R : List Bool) : run0 table 8 ⟨2,w "111",w "000100000100000000" ++ R⟩ = some ⟨3,w "10111",w "0100000100000000" ++ R⟩ := rfl
theorem cycle88 (R : List Bool) : run0 table 8 ⟨3,w "10111",w "0100000100000000" ++ R⟩ = some ⟨1,w "01",w "10100100000100000000" ++ R⟩ := rfl
theorem cycle96 (R : List Bool) : run0 table 8 ⟨1,w "01",w "10100100000100000000" ++ R⟩ = some ⟨1,w "11",w "10000100000100000000" ++ R⟩ := rfl
theorem cycle104 (R : List Bool) : run0 table 8 ⟨1,w "11",w "10000100000100000000" ++ R⟩ = some ⟨5,w "00111",w "000100000100000000" ++ R⟩ := rfl
theorem cycle112 (R : List Bool) : run0 table 8 ⟨5,w "00111",w "000100000100000000" ++ R⟩ = some ⟨1,w "00111",w "001000000100000000" ++ R⟩ := rfl
theorem cycle120 (R : List Bool) : run0 table 8 ⟨1,w "00111",w "001000000100000000" ++ R⟩ = some ⟨1,w "01001110111",w "000100000000" ++ R⟩ := rfl
theorem cycle128 (R : List Bool) : run0 table 8 ⟨1,w "01001110111",w "000100000000" ++ R⟩ = some ⟨3,w "110111001110111",w "00000000" ++ R⟩ := rfl
theorem cycle136 (R : List Bool) : run0 table 8 ⟨3,w "110111001110111",w "00000000" ++ R⟩ = some ⟨3,w "00101110111",w "010000000000" ++ R⟩ := rfl
theorem cycle144 (R : List Bool) : run0 table 8 ⟨3,w "00101110111",w "010000000000" ++ R⟩ = some ⟨3,w "01101110111",w "000000000000" ++ R⟩ := rfl
theorem cycle152 (R : List Bool) : run0 table 8 ⟨3,w "01101110111",w "000000000000" ++ R⟩ = some ⟨4,w "11111110111",w "000000000000" ++ R⟩ := rfl
theorem cycle160 (R : List Bool) : run0 table 8 ⟨4,w "11111110111",w "000000000000" ++ R⟩ = some ⟨4,w "01111001111110111",w "000000" ++ R⟩ := rfl
theorem cycle168 (R : List Bool) : run0 table 8 ⟨4,w "01111001111110111",w "000000" ++ R⟩ = some ⟨3,w "01111001111110111",w "000000" ++ R⟩ := rfl
theorem cycle176 (R : List Bool) : run0 table 8 ⟨3,w "01111001111110111",w "000000" ++ R⟩ = some ⟨1,w "0101111110111",w "1001000000" ++ R⟩ := rfl
theorem cycle184 (R : List Bool) : run0 table 8 ⟨1,w "0101111110111",w "1001000000" ++ R⟩ = some ⟨2,w "011101111110111",w "11000000" ++ R⟩ := rfl
theorem cycle192 (R : List Bool) : run0 table 8 ⟨2,w "011101111110111",w "11000000" ++ R⟩ = some ⟨3,w "0011111110111",w "0101000000" ++ R⟩ := rfl
theorem cycle200 (R : List Bool) : run0 table 8 ⟨3,w "0011111110111",w "0101000000" ++ R⟩ = some ⟨3,w "0111111110111",w "0001000000" ++ R⟩ := rfl
theorem cycle208 (R : List Bool) : run0 table 8 ⟨3,w "0111111110111",w "0001000000" ++ R⟩ = some ⟨1,w "10111",w "000000010001000000" ++ R⟩ := rfl
theorem cycle216 (R : List Bool) : run0 table 8 ⟨1,w "10111",w "000000010001000000" ++ R⟩ = some ⟨5,w "1011111",w "0000010001000000" ++ R⟩ := rfl
theorem cycle224 (R : List Bool) : run0 table 8 ⟨5,w "1011111",w "0000010001000000" ++ R⟩ = some ⟨1,w "11111",w "010000010001000000" ++ R⟩ := rfl
theorem cycle232 (R : List Bool) : run0 table 8 ⟨1,w "11111",w "010000010001000000" ++ R⟩ = some ⟨1,w "01",w "1000010000010001000000" ++ R⟩ := rfl
theorem cycle240 (R : List Bool) : run0 table 8 ⟨1,w "01",w "1000010000010001000000" ++ R⟩ = some ⟨2,w "0111",w "10010000010001000000" ++ R⟩ := rfl
theorem cycle248 (R : List Bool) : run0 table 8 ⟨2,w "0111",w "10010000010001000000" ++ R⟩ = some ⟨3,w "001",w "0100010000010001000000" ++ R⟩ := rfl
theorem cycle256 (R : List Bool) : run0 table 8 ⟨3,w "001",w "0100010000010001000000" ++ R⟩ = some ⟨3,w "011",w "0000010000010001000000" ++ R⟩ := rfl
theorem cycle264 (R : List Bool) : run0 table 8 ⟨3,w "011",w "0000010000010001000000" ++ R⟩ = some ⟨4,w "1111",w "0000010000010001000000" ++ R⟩ := rfl
theorem cycle272 (R : List Bool) : run0 table 8 ⟨4,w "1111",w "0000010000010001000000" ++ R⟩ = some ⟨4,w "1111100111",w "0000010001000000" ++ R⟩ := rfl
theorem cycle280 (R : List Bool) : run0 table 8 ⟨4,w "1111100111",w "0000010001000000" ++ R⟩ = some ⟨4,w "1111100111100111",w "0001000000" ++ R⟩ := rfl
theorem cycle288 (R : List Bool) : run0 table 8 ⟨4,w "1111100111100111",w "0001000000" ++ R⟩ = some ⟨3,w "0101100111100111100111",w "0000" ++ R⟩ := rfl
theorem cycle296 (R : List Bool) : run0 table 8 ⟨3,w "0101100111100111100111",w "0000" ++ R⟩ = some ⟨1,w "100111100111100111",w "00100000" ++ R⟩ := rfl
theorem cycle304 (R : List Bool) : run0 table 8 ⟨1,w "100111100111100111",w "00100000" ++ R⟩ = some ⟨5,w "10110111100111100111",w "100000" ++ R⟩ := rfl
theorem cycle312 (R : List Bool) : run0 table 8 ⟨5,w "10110111100111100111",w "100000" ++ R⟩ = some ⟨3,w "001111100111100111",w "10000000" ++ R⟩ := rfl
theorem cycle320 (R : List Bool) : run0 table 8 ⟨3,w "001111100111100111",w "10000000" ++ R⟩ = some ⟨3,w "001100111111100111100111",w "00" ++ R⟩ := rfl
theorem cycle328 (R : List Bool) : run0 table 8 ⟨3,w "001100111111100111100111",w "00" ++ R⟩ = some ⟨1,w "011100111111100111100111",w "01" ++ R⟩ := rfl
theorem cycle336 (R : List Bool) : run0 table 8 ⟨1,w "011100111111100111100111",w "01" ++ R⟩ = some ⟨1,w "00111111100111100111",w "000010" ++ R⟩ := rfl
theorem cycle344 (R : List Bool) : run0 table 8 ⟨1,w "00111111100111100111",w "000010" ++ R⟩ = some ⟨3,w "010110111111100111100111",w "10" ++ R⟩ := rfl
theorem cycle352 (R : List Bool) : run0 table 8 ⟨3,w "010110111111100111100111",w "10" ++ R⟩ = some ⟨1,w "10111111100111100111",w "001010" ++ R⟩ := rfl
theorem cycle360 (R : List Bool) : run0 table 8 ⟨1,w "10111111100111100111",w "001010" ++ R⟩ = some ⟨5,w "1011111111100111100111",w "1010" ++ R⟩ := rfl
theorem cycle368 (R : List Bool) : run0 table 4 ⟨5,w "1011111111100111100111",w "1010" ++ R⟩ = some ⟨1,w "11111111100111100111",w "100010" ++ R⟩ := rfl
theorem cycle (R : List Bool) : run0 table 372 ⟨1,w "11111111100111100111",w "" ++ R⟩ = some ⟨1,w "11111111100111100111",w "" ++ w "100010" ++ R⟩ := by
  exact (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (cycle0 R) (cycle8 R)) (cycle16 R)) (cycle24 R)) (cycle32 R)) (cycle40 R)) (cycle48 R)) (cycle56 R)) (cycle64 R)) (cycle72 R)) (cycle80 R)) (cycle88 R)) (cycle96 R)) (cycle104 R)) (cycle112 R)) (cycle120 R)) (cycle128 R)) (cycle136 R)) (cycle144 R)) (cycle152 R)) (cycle160 R)) (cycle168 R)) (cycle176 R)) (cycle184 R)) (cycle192 R)) (cycle200 R)) (cycle208 R)) (cycle216 R)) (cycle224 R)) (cycle232 R)) (cycle240 R)) (cycle248 R)) (cycle256 R)) (cycle264 R)) (cycle272 R)) (cycle280 R)) (cycle288 R)) (cycle296 R)) (cycle304 R)) (cycle312 R)) (cycle320 R)) (cycle328 R)) (cycle336 R)) (cycle344 R)) (cycle352 R)) (cycle360 R)) (cycle368 R))
def family (n : Nat) : Z0 := ⟨1,w "11111111100111100111",w "" ++ (rep (w "100010") n ++ w "000100010100000100010")⟩
theorem first : run0 table 1197 ⟨0,[],[]⟩ = some (family 0) := seed
theorem growth (n : Nat) : run0 table 372 (family n) = some (family (n+1)) := by
  have H := cycle (rep (w "100010") n ++ w "000100010100000100010")
  simpa only [family,rep,List.append_assoc] using H
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 1197 (fun _ => 372) first (by intro; decide) growth m hm
#print axioms never
end R5
namespace R6
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨true,true,0⟩)
  | 4,false => some (some ⟨true,false,4⟩)
  | 4,true => some (some ⟨true,false,5⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | 5,true => some (some ⟨false,false,2⟩)
  | _,_ => none
theorem seed0 : run0 table 40 ⟨0,w "",w ""⟩ = some ⟨3,w "10111111",w ""⟩ := rfl
theorem seed40 : run0 table 40 ⟨3,w "10111111",w ""⟩ = some ⟨3,w "00",w "1111000011111"⟩ := rfl
theorem seed80 : run0 table 40 ⟨3,w "00",w "1111000011111"⟩ = some ⟨4,w "0110111111",w "1111111"⟩ := rfl
theorem seed120 : run0 table 40 ⟨4,w "0110111111",w "1111111"⟩ = some ⟨1,w "011111",w "0111111111111"⟩ := rfl
theorem seed160 : run0 table 40 ⟨1,w "011111",w "0111111111111"⟩ = some ⟨2,w "11111111111111111111",w ""⟩ := rfl
theorem seed200 : run0 table 40 ⟨2,w "11111111111111111111",w ""⟩ = some ⟨2,w "",w "011111111111111111111"⟩ := rfl
theorem seed240 : run0 table 40 ⟨2,w "",w "011111111111111111111"⟩ = some ⟨0,w "1101111111111",w "11111111111"⟩ := rfl
theorem seed280 : run0 table 40 ⟨0,w "1101111111111",w "11111111111"⟩ = some ⟨1,w "011101111111111111111111111",w "1"⟩ := rfl
theorem seed320 : run0 table 28 ⟨1,w "011101111111111111111111111",w "1"⟩ = some ⟨0,w "111111111",w "00000000000000011111"⟩ := rfl
theorem seed : run0 table 348 ⟨0,[],[]⟩ = some ⟨0,w "111111111",w "00000000000000011111"⟩ := by
  exact (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 seed0 seed40) seed80) seed120) seed160) seed200) seed240) seed280) seed320)
theorem cycle0 (R : List Bool) : run0 table 8 ⟨0,w "111111111",w "0000000" ++ R⟩ = some ⟨0,w "1",w "000000000000000" ++ R⟩ := rfl
theorem cycle8 (R : List Bool) : run0 table 8 ⟨0,w "1",w "000000000000000" ++ R⟩ = some ⟨4,w "1111",w "1000000000000" ++ R⟩ := rfl
theorem cycle16 (R : List Bool) : run0 table 8 ⟨4,w "1111",w "1000000000000" ++ R⟩ = some ⟨1,w "0",w "11111000000000000" ++ R⟩ := rfl
theorem cycle24 (R : List Bool) : run0 table 8 ⟨1,w "0",w "11111000000000000" ++ R⟩ = some ⟨0,w "11",w "11111000000000000" ++ R⟩ := rfl
theorem cycle32 (R : List Bool) : run0 table 8 ⟨0,w "11",w "11111000000000000" ++ R⟩ = some ⟨0,w "011",w "00111000000000000" ++ R⟩ := rfl
theorem cycle40 (R : List Bool) : run0 table 8 ⟨0,w "011",w "00111000000000000" ++ R⟩ = some ⟨2,w "0111111",w "1000000000000" ++ R⟩ := rfl
theorem cycle48 (R : List Bool) : run0 table 8 ⟨2,w "0111111",w "1000000000000" ++ R⟩ = some ⟨4,w "0111110111111",w "0000000" ++ R⟩ := rfl
theorem cycle56 (R : List Bool) : run0 table 8 ⟨4,w "0111110111111",w "0000000" ++ R⟩ = some ⟨4,w "010111111",w "11110000000" ++ R⟩ := rfl
theorem cycle64 (R : List Bool) : run0 table 8 ⟨4,w "010111111",w "11110000000" ++ R⟩ = some ⟨0,w "111",w "00000111110000000" ++ R⟩ := rfl
theorem cycle72 (R : List Bool) : run0 table 8 ⟨0,w "111",w "00000111110000000" ++ R⟩ = some ⟨2,w "1111",w "00000111110000000" ++ R⟩ := rfl
theorem cycle80 (R : List Bool) : run0 table 8 ⟨2,w "1111",w "00000111110000000" ++ R⟩ = some ⟨2,w "",w "011110000111110000000" ++ R⟩ := rfl
theorem cycle88 (R : List Bool) : run0 table 8 ⟨2,w "",w "011110000111110000000" ++ R⟩ = some ⟨4,w "1",w "111110000111110000000" ++ R⟩ := rfl
theorem cycle96 (R : List Bool) : run0 table 8 ⟨4,w "1",w "111110000111110000000" ++ R⟩ = some ⟨0,w "11011",w "1110000111110000000" ++ R⟩ := rfl
theorem cycle104 (R : List Bool) : run0 table 8 ⟨0,w "11011",w "1110000111110000000" ++ R⟩ = some ⟨0,w "01111",w "0010000111110000000" ++ R⟩ := rfl
theorem cycle112 (R : List Bool) : run0 table 8 ⟨0,w "01111",w "0010000111110000000" ++ R⟩ = some ⟨1,w "01110111111",w "1111110000000" ++ R⟩ := rfl
theorem cycle120 (R : List Bool) : run0 table 8 ⟨1,w "01110111111",w "1111110000000" ++ R⟩ = some ⟨2,w "110111111",w "011111110000000" ++ R⟩ := rfl
theorem cycle128 (R : List Bool) : run0 table 8 ⟨2,w "110111111",w "011111110000000" ++ R⟩ = some ⟨4,w "111111111",w "111111110000000" ++ R⟩ := rfl
theorem cycle136 (R : List Bool) : run0 table 8 ⟨4,w "111111111",w "111111110000000" ++ R⟩ = some ⟨4,w "11111",w "1111111111110000000" ++ R⟩ := rfl
theorem cycle144 (R : List Bool) : run0 table 8 ⟨4,w "11111",w "1111111111110000000" ++ R⟩ = some ⟨4,w "1",w "11111111111111110000000" ++ R⟩ := rfl
theorem cycle152 (R : List Bool) : run0 table 8 ⟨4,w "1",w "11111111111111110000000" ++ R⟩ = some ⟨0,w "11011",w "111111111111110000000" ++ R⟩ := rfl
theorem cycle160 (R : List Bool) : run0 table 8 ⟨0,w "11011",w "111111111111110000000" ++ R⟩ = some ⟨0,w "01111",w "001111111111110000000" ++ R⟩ := rfl
theorem cycle168 (R : List Bool) : run0 table 8 ⟨0,w "01111",w "001111111111110000000" ++ R⟩ = some ⟨2,w "011111111",w "11111111110000000" ++ R⟩ := rfl
theorem cycle176 (R : List Bool) : run0 table 8 ⟨2,w "011111111",w "11111111110000000" ++ R⟩ = some ⟨0,w "1101111111111",w "1111110000000" ++ R⟩ := rfl
theorem cycle184 (R : List Bool) : run0 table 8 ⟨0,w "1101111111111",w "1111110000000" ++ R⟩ = some ⟨0,w "0111111111111",w "0011110000000" ++ R⟩ := rfl
theorem cycle192 (R : List Bool) : run0 table 8 ⟨0,w "0111111111111",w "0011110000000" ++ R⟩ = some ⟨2,w "01111111111111111",w "110000000" ++ R⟩ := rfl
theorem cycle200 (R : List Bool) : run0 table 8 ⟨2,w "01111111111111111",w "110000000" ++ R⟩ = some ⟨1,w "0111111111111111111",w "1000000" ++ R⟩ := rfl
theorem cycle208 (R : List Bool) : run0 table 8 ⟨1,w "0111111111111111111",w "1000000" ++ R⟩ = some ⟨5,w "11111111111111111",w "111100000" ++ R⟩ := rfl
theorem cycle216 (R : List Bool) : run0 table 8 ⟨5,w "11111111111111111",w "111100000" ++ R⟩ = some ⟨5,w "1111111111111",w "1111111100000" ++ R⟩ := rfl
theorem cycle224 (R : List Bool) : run0 table 8 ⟨5,w "1111111111111",w "1111111100000" ++ R⟩ = some ⟨5,w "111111111",w "11111111111100000" ++ R⟩ := rfl
theorem cycle232 (R : List Bool) : run0 table 8 ⟨5,w "111111111",w "11111111111100000" ++ R⟩ = some ⟨5,w "11111",w "111111111111111100000" ++ R⟩ := rfl
theorem cycle240 (R : List Bool) : run0 table 8 ⟨5,w "11111",w "111111111111111100000" ++ R⟩ = some ⟨5,w "1",w "1111111111111111111100000" ++ R⟩ := rfl
theorem cycle248 (R : List Bool) : run0 table 8 ⟨5,w "1",w "1111111111111111111100000" ++ R⟩ = some ⟨4,w "01",w "1111111111111111111100000" ++ R⟩ := rfl
theorem cycle256 (R : List Bool) : run0 table 8 ⟨4,w "01",w "1111111111111111111100000" ++ R⟩ = some ⟨3,w "1011",w "1111111111111111111100000" ++ R⟩ := rfl
theorem cycle264 (R : List Bool) : run0 table 8 ⟨3,w "1011",w "1111111111111111111100000" ++ R⟩ = some ⟨0,w "101111",w "01111111111111111100000" ++ R⟩ := rfl
theorem cycle272 (R : List Bool) : run0 table 8 ⟨0,w "101111",w "01111111111111111100000" ++ R⟩ = some ⟨1,w "01111111",w "011111111111111100000" ++ R⟩ := rfl
theorem cycle280 (R : List Bool) : run0 table 8 ⟨1,w "01111111",w "011111111111111100000" ++ R⟩ = some ⟨3,w "101111111111",w "11111111111100000" ++ R⟩ := rfl
theorem cycle288 (R : List Bool) : run0 table 8 ⟨3,w "101111111111",w "11111111111100000" ++ R⟩ = some ⟨0,w "10111111111111",w "011111111100000" ++ R⟩ := rfl
theorem cycle296 (R : List Bool) : run0 table 8 ⟨0,w "10111111111111",w "011111111100000" ++ R⟩ = some ⟨1,w "0111111111111111",w "0111111100000" ++ R⟩ := rfl
theorem cycle304 (R : List Bool) : run0 table 8 ⟨1,w "0111111111111111",w "0111111100000" ++ R⟩ = some ⟨3,w "10111111111111111111",w "111100000" ++ R⟩ := rfl
theorem cycle312 (R : List Bool) : run0 table 8 ⟨3,w "10111111111111111111",w "111100000" ++ R⟩ = some ⟨0,w "1011111111111111111111",w "0100000" ++ R⟩ := rfl
theorem cycle320 (R : List Bool) : run0 table 8 ⟨0,w "1011111111111111111111",w "0100000" ++ R⟩ = some ⟨3,w "0011101111111111111111111111",w "0" ++ R⟩ := rfl
theorem cycle328 (R : List Bool) : run0 table 8 ⟨3,w "0011101111111111111111111111",w "0" ++ R⟩ = some ⟨4,w "11101111111111111111111111",w "111" ++ R⟩ := rfl
theorem cycle336 (R : List Bool) : run0 table 8 ⟨4,w "11101111111111111111111111",w "111" ++ R⟩ = some ⟨0,w "1111111111111111111111",w "0011111" ++ R⟩ := rfl
theorem cycle344 (R : List Bool) : run0 table 8 ⟨0,w "1111111111111111111111",w "0011111" ++ R⟩ = some ⟨0,w "11111111111111",w "000000000011111" ++ R⟩ := rfl
theorem cycle352 (R : List Bool) : run0 table 5 ⟨0,w "11111111111111",w "000000000011111" ++ R⟩ = some ⟨0,w "111111111",w "00000000000000011111" ++ R⟩ := rfl
theorem cycle (R : List Bool) : run0 table 357 ⟨0,w "111111111",w "0000000" ++ R⟩ = some ⟨0,w "111111111",w "0000000" ++ w "0000000011111" ++ R⟩ := by
  exact (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (cycle0 R) (cycle8 R)) (cycle16 R)) (cycle24 R)) (cycle32 R)) (cycle40 R)) (cycle48 R)) (cycle56 R)) (cycle64 R)) (cycle72 R)) (cycle80 R)) (cycle88 R)) (cycle96 R)) (cycle104 R)) (cycle112 R)) (cycle120 R)) (cycle128 R)) (cycle136 R)) (cycle144 R)) (cycle152 R)) (cycle160 R)) (cycle168 R)) (cycle176 R)) (cycle184 R)) (cycle192 R)) (cycle200 R)) (cycle208 R)) (cycle216 R)) (cycle224 R)) (cycle232 R)) (cycle240 R)) (cycle248 R)) (cycle256 R)) (cycle264 R)) (cycle272 R)) (cycle280 R)) (cycle288 R)) (cycle296 R)) (cycle304 R)) (cycle312 R)) (cycle320 R)) (cycle328 R)) (cycle336 R)) (cycle344 R)) (cycle352 R))
def family (n : Nat) : Z0 := ⟨0,w "111111111",w "0000000" ++ (rep (w "0000000011111") n ++ w "0000000011111")⟩
theorem first : run0 table 348 ⟨0,[],[]⟩ = some (family 0) := seed
theorem growth (n : Nat) : run0 table 357 (family n) = some (family (n+1)) := by
  have H := cycle (rep (w "0000000011111") n ++ w "0000000011111")
  simpa only [family,rep,List.append_assoc] using H
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 348 (fun _ => 357) first (by intro; decide) growth m hm
#print axioms never
end R6
end BB6.Agent32Raw30OneREOneLEPumps
