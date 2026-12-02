import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent32Raw30ZeroREOneRFPump
open BB6Coverage BB6Coverage.Agent31Pump

-- Exact table: 1RB1LD1RC0LB0RD0RE1LB---1RF0LA1LA0RF
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,3⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 4,false => some (some ⟨true,true,5⟩)
  | 4,true => some (some ⟨false,false,0⟩)
  | 5,false => some (some ⟨true,false,0⟩)
  | 5,true => some (some ⟨false,true,5⟩)
  | _,_ => none
def w (s : String) : List Bool := s.toList.map (· == '1')

theorem seed0 : run0 table 80 ⟨0,w "",w ""⟩ = some ⟨3,w "001",w "001110000111"⟩ := rfl
theorem seed1 : run0 table 80 ⟨3,w "001",w "001110000111"⟩ = some ⟨2,w "111",w "0000011111100111"⟩ := rfl
theorem seed2 : run0 table 80 ⟨2,w "111",w "0000011111100111"⟩ = some ⟨1,w "1111110110000101111111",w "00111"⟩ := rfl
theorem seed3 : run0 table 80 ⟨1,w "1111110110000101111111",w "00111"⟩ = some ⟨0,w "01111101111111",w "0000011100111"⟩ := rfl
theorem seed4 : run0 table 80 ⟨0,w "01111101111111",w "0000011100111"⟩ = some ⟨5,w "01011",w "0001110111000011111100111"⟩ := rfl
theorem seed5 : run0 table 80 ⟨5,w "01011",w "0001110111000011111100111"⟩ = some ⟨1,w "10010111111111",w "00011111111100111"⟩ := rfl
theorem seed6 : run0 table 80 ⟨1,w "10010111111111",w "00011111111100111"⟩ = some ⟨1,w "",w "0000000000011100000000000111111"⟩ := rfl
theorem seed7 : run0 table 80 ⟨1,w "",w "0000000000011100000000000111111"⟩ = some ⟨0,w "10110101111111",w "111100000000000111111"⟩ := rfl
theorem seed8 : run0 table 80 ⟨0,w "10110101111111",w "111100000000000111111"⟩ = some ⟨5,w "0101111111",w "011100000111000000000111111"⟩ := rfl
theorem seed9 : run0 table 80 ⟨5,w "0101111111",w "011100000111000000000111111"⟩ = some ⟨3,w "011101111111",w "110001110111000000000111111"⟩ := rfl
theorem seed10 : run0 table 80 ⟨3,w "011101111111",w "110001110111000000000111111"⟩ = some ⟨4,w "001111111101111111110111111111",w "000111111"⟩ := rfl
theorem seed11 : run0 table 30 ⟨4,w "001111111101111111110111111111",w "000111111"⟩ = some ⟨1,w "110111111111",w "000000000111000011100111111"⟩ := rfl

theorem seed : run0 table 910 ⟨0,w "",w ""⟩ = some ⟨1,w "110111111111",w "000000000111000011100111111"⟩ := by
  exact join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 (seed0) seed1) seed2) seed3) seed4) seed5) seed6) seed7) seed8) seed9) seed10) seed11

theorem cycle0 (R : List Bool) : run0 table 80 ⟨1,w "110111111111",w "0000000001110000" ++ R⟩ = some ⟨4,w "101111",w "00011100011100000001110000" ++ R⟩ := rfl
theorem cycle1 (R : List Bool) : run0 table 80 ⟨4,w "101111",w "00011100011100000001110000" ++ R⟩ = some ⟨5,w "01011",w "0000011100000111000001110000" ++ R⟩ := rfl
theorem cycle2 (R : List Bool) : run0 table 80 ⟨5,w "01011",w "0000011100000111000001110000" ++ R⟩ = some ⟨3,w "001111110101111111",w "000111000001110000" ++ R⟩ := rfl
theorem cycle3 (R : List Bool) : run0 table 80 ⟨3,w "001111110101111111",w "000111000001110000" ++ R⟩ = some ⟨4,w "00110101111111110111111111",w "0001110000" ++ R⟩ := rfl
theorem cycle4 (R : List Bool) : run0 table 68 ⟨4,w "00110101111111110111111111",w "0001110000" ++ R⟩ = some ⟨1,w "110111111111",w "000000000111000000000111" ++ R⟩ := rfl

theorem cycle (R : List Bool) : run0 table 388 ⟨1,w "110111111111",w "0000000001110000" ++ R⟩ = some ⟨1,w "110111111111",w "000000000111000000000111" ++ R⟩ := by
  exact join0 (join0 (join0 (join0 ((cycle0 R)) (cycle1 R)) (cycle2 R)) (cycle3 R)) (cycle4 R)

def family (n : Nat) : Z0 := ⟨1,w "110111111111",w "0000000001110000" ++ (rep (w "00000111") n ++ w "11100111111")⟩
theorem first : run0 table 910 ⟨0,[],[]⟩ = some (family 0) := seed
theorem growth (n : Nat) : run0 table 388 (family n) = some (family (n+1)) := by
  have H := cycle (rep (w "00000111") n ++ w "11100111111")
  simpa only [family,rep,List.append_assoc,show w "000000000111000000000111" = w "0000000001110000" ++ w "00000111" by rfl] using H

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 910 (fun _ => 388) first (by intro; decide) growth m hm
#print axioms never
end BB6.Agent32Raw30ZeroREOneRFPump
