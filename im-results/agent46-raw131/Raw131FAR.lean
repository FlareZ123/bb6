import FastFAR
import WeightedTNF
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent46Raw131FAR
open BB6Coverage BB6Coverage.FAR BB6.Agent13BlankDelay
def f00 : PartialMachine := fromCodes [7, 2, 11, 7, 13, 24, 16, 24, 0, 24, 24, 24]
def f00Data : Data 2 := ⟨0,[0, 1, 0, 1],[128, 256, 8, 8, 256, 4096, 128, 256, 8, 4096, 256, 4096, 4096],[128, 128, 4096, 4096, 4096, 4096, 128, 128, 4096, 4096, 4096, 4096, 4096],6688⟩
theorem f00Checked : f00Data.fastValid f00 = true := by decide
theorem f00Never (m : Machine) (hm : compatible f00 m) : NeverHalts m := by
  exact f00Data.sound _ (f00Data.fastValid_sound _ f00Checked) m hm
theorem f00Bound (B : Nat) (m : Machine) (hm : compatible f00 m) : WeightedBound B m := weighted_never B m (f00Never m hm)
#print axioms f00Bound

def f01 : PartialMachine := fromCodes [7, 2, 11, 7, 13, 24, 16, 24, 2, 24, 24, 24]
def f01Data : Data 2 := ⟨0,[0, 1, 0, 1],[128, 256, 8, 256, 128, 4096, 128, 256, 8, 4096, 128, 4096, 4096],[128, 128, 4096, 4096, 4096, 4096, 128, 128, 4096, 4096, 4096, 4096, 4096],6688⟩
theorem f01Checked : f01Data.fastValid f01 = true := by decide
theorem f01Never (m : Machine) (hm : compatible f01 m) : NeverHalts m := by
  exact f01Data.sound _ (f01Data.fastValid_sound _ f01Checked) m hm
theorem f01Bound (B : Nat) (m : Machine) (hm : compatible f01 m) : WeightedBound B m := weighted_never B m (f01Never m hm)
#print axioms f01Bound

def f02 : PartialMachine := fromCodes [7, 24, 11, 6, 13, 9, 16, 24, 4, 24, 24, 24]
def f02Data : Data 2 := ⟨0,[0, 1, 0, 1],[128, 256, 8, 0, 8, 4096, 128, 256, 8, 4096, 8, 4096, 4096],[4096, 4, 4, 4096, 4096, 4096, 4096, 4, 4, 4096, 4096, 4096, 4096],6688⟩
theorem f02Checked : f02Data.fastValid f02 = true := by decide
theorem f02Never (m : Machine) (hm : compatible f02 m) : NeverHalts m := by
  exact f02Data.sound _ (f02Data.fastValid_sound _ f02Checked) m hm
theorem f02Bound (B : Nat) (m : Machine) (hm : compatible f02 m) : WeightedBound B m := weighted_never B m (f02Never m hm)
#print axioms f02Bound

def f03 : PartialMachine := fromCodes [7, 24, 11, 6, 13, 11, 16, 24, 4, 24, 24, 24]
def f03Data : Data 2 := ⟨0,[0, 1, 0, 1],[128, 256, 8, 0, 8, 4096, 128, 256, 8, 4096, 8, 4096, 4096],[4096, 256, 256, 4096, 4096, 4096, 4096, 256, 256, 4096, 4096, 4096, 4096],6688⟩
theorem f03Checked : f03Data.fastValid f03 = true := by decide
theorem f03Never (m : Machine) (hm : compatible f03 m) : NeverHalts m := by
  exact f03Data.sound _ (f03Data.fastValid_sound _ f03Checked) m hm
theorem f03Bound (B : Nat) (m : Machine) (hm : compatible f03 m) : WeightedBound B m := weighted_never B m (f03Never m hm)
#print axioms f03Bound

def f04 : PartialMachine := fromCodes [7, 24, 11, 6, 13, 11, 16, 24, 6, 24, 24, 24]
def f04Data : Data 2 := ⟨0,[0, 1, 0, 1],[128, 256, 8, 8, 256, 4096, 128, 256, 8, 4096, 256, 4096, 4096],[4096, 256, 256, 4096, 4096, 4096, 4096, 256, 256, 4096, 4096, 4096, 4096],6688⟩
theorem f04Checked : f04Data.fastValid f04 = true := by decide
theorem f04Never (m : Machine) (hm : compatible f04 m) : NeverHalts m := by
  exact f04Data.sound _ (f04Data.fastValid_sound _ f04Checked) m hm
theorem f04Bound (B : Nat) (m : Machine) (hm : compatible f04 m) : WeightedBound B m := weighted_never B m (f04Never m hm)
#print axioms f04Bound

def f05 : PartialMachine := fromCodes [7, 24, 11, 8, 13, 5, 16, 24, 6, 24, 24, 24]
def f05Data : Data 2 := ⟨0,[0, 1, 0, 1],[128, 256, 8, 256, 2, 4096, 128, 256, 8, 4096, 2, 4096, 4096],[4096, 256, 2, 4096, 4096, 4096, 4096, 256, 2, 4096, 4096, 4096, 4096],6688⟩
theorem f05Checked : f05Data.fastValid f05 = true := by decide
theorem f05Never (m : Machine) (hm : compatible f05 m) : NeverHalts m := by
  exact f05Data.sound _ (f05Data.fastValid_sound _ f05Checked) m hm
theorem f05Bound (B : Nat) (m : Machine) (hm : compatible f05 m) : WeightedBound B m := weighted_never B m (f05Never m hm)
#print axioms f05Bound

def f06 : PartialMachine := fromCodes [7, 24, 11, 24, 13, 8, 16, 7, 10, 24, 24, 24]
def f06Data : Data 2 := ⟨0,[0, 1, 0, 1],[128, 256, 8, 264, 128, 4096, 128, 256, 8, 4096, 392, 4096, 4096],[4096, 4096, 264, 128, 4096, 4096, 4096, 4096, 264, 128, 4096, 4096, 4096],6688⟩
theorem f06Checked : f06Data.fastValid f06 = true := by decide
theorem f06Never (m : Machine) (hm : compatible f06 m) : NeverHalts m := by
  exact f06Data.sound _ (f06Data.fastValid_sound _ f06Checked) m hm
theorem f06Bound (B : Nat) (m : Machine) (hm : compatible f06 m) : WeightedBound B m := weighted_never B m (f06Never m hm)
#print axioms f06Bound

def f07 : PartialMachine := fromCodes [7, 24, 11, 24, 13, 8, 16, 11, 10, 24, 24, 24]
def f07Data : Data 2 := ⟨0,[0, 1, 0, 1],[128, 256, 8, 8, 256, 4096, 128, 256, 8, 4096, 256, 4096, 4096],[4096, 4096, 8, 256, 4096, 4096, 4096, 4096, 8, 256, 4096, 4096, 4096],6688⟩
theorem f07Checked : f07Data.fastValid f07 = true := by decide
theorem f07Never (m : Machine) (hm : compatible f07 m) : NeverHalts m := by
  exact f07Data.sound _ (f07Data.fastValid_sound _ f07Checked) m hm
theorem f07Bound (B : Nat) (m : Machine) (hm : compatible f07 m) : WeightedBound B m := weighted_never B m (f07Never m hm)
#print axioms f07Bound

def f08 : PartialMachine := fromCodes [7, 24, 11, 24, 13, 10, 16, 4, 10, 24, 24, 24]
def f08Data : Data 2 := ⟨0,[0, 1, 0, 1],[128, 256, 8, 0, 8, 4096, 128, 256, 8, 4096, 8, 4096, 4096],[4096, 4096, 8, 8, 4096, 4096, 4096, 4096, 8, 4096, 4096, 4096, 4096],6688⟩
theorem f08Checked : f08Data.fastValid f08 = true := by decide
theorem f08Never (m : Machine) (hm : compatible f08 m) : NeverHalts m := by
  exact f08Data.sound _ (f08Data.fastValid_sound _ f08Checked) m hm
theorem f08Bound (B : Nat) (m : Machine) (hm : compatible f08 m) : WeightedBound B m := weighted_never B m (f08Never m hm)
#print axioms f08Bound

def f09 : PartialMachine := fromCodes [7, 24, 11, 24, 13, 12, 16, 5, 10, 24, 24, 24]
def f09Data : Data 4 := ⟨0,[0, 1, 2, 3, 0, 1, 3, 3],[256, 32768, 256, 16, 256, 16777216, 16777216, 16, 256, 65536, 1048576, 16777216, 16777216, 32768, 256, 16, 256, 16777216, 24150288, 24150288, 17826048, 4194304, 1048576, 16777216, 16777216],[16777216, 16777216, 8, 16, 16777216, 16777216, 16777216, 16777216, 32768, 16777216, 16777216, 16777216, 16777216, 16777216, 8, 256, 16777216, 16777216, 16777216, 16777216, 2097152, 22020368, 16777216, 16777216, 16777216],33430624⟩
theorem f09Checked : f09Data.fastValid (reflectPartial f09) = true := by decide
theorem f09Never (m : Machine) (hm : compatible f09 m) : NeverHalts m := by
  exact reflectNever m (f09Data.sound _ (f09Data.fastValid_sound _ f09Checked) (reflectTable m) (reflectCompatible _ m hm))
theorem f09Bound (B : Nat) (m : Machine) (hm : compatible f09 m) : WeightedBound B m := weighted_never B m (f09Never m hm)
#print axioms f09Bound

def f10 : PartialMachine := fromCodes [7, 24, 11, 19, 13, 24, 16, 4, 14, 24, 24, 24]
def f10Data : Data 3 := ⟨0,[0, 1, 2, 1, 0, 1],[128, 256, 8, 262144, 262144, 262144, 128, 256, 32768, 262144, 32768, 262144, 128, 256, 8, 0, 262144, 262144, 262144],[262144, 1024, 262144, 32768, 262144, 262144, 262144, 1024, 262144, 32768, 262144, 262144, 262144, 1024, 262144, 32768, 262144, 262144, 262144],477756⟩
theorem f10Checked : f10Data.fastValid f10 = true := by decide
theorem f10Never (m : Machine) (hm : compatible f10 m) : NeverHalts m := by
  exact f10Data.sound _ (f10Data.fastValid_sound _ f10Checked) m hm
theorem f10Bound (B : Nat) (m : Machine) (hm : compatible f10 m) : WeightedBound B m := weighted_never B m (f10Never m hm)
#print axioms f10Bound

def f11 : PartialMachine := fromCodes [7, 24, 11, 24, 13, 24, 16, 13, 15, 18, 24, 24]
def f11Data : Data 1 := ⟨0,[0, 0],[2, 4, 8, 0, 8, 64, 64],[64, 64, 64, 8, 8, 64, 64],96⟩
theorem f11Checked : f11Data.fastValid f11 = true := by decide
theorem f11Never (m : Machine) (hm : compatible f11 m) : NeverHalts m := by
  exact f11Data.sound _ (f11Data.fastValid_sound _ f11Checked) m hm
theorem f11Bound (B : Nat) (m : Machine) (hm : compatible f11 m) : WeightedBound B m := weighted_never B m (f11Never m hm)
#print axioms f11Bound

def f12 : PartialMachine := fromCodes [7, 24, 11, 24, 13, 24, 16, 15, 15, 18, 24, 24]
def f12Data : Data 1 := ⟨0,[0, 0],[2, 4, 8, 0, 8, 64, 64],[64, 64, 64, 8, 8, 64, 64],96⟩
theorem f12Checked : f12Data.fastValid f12 = true := by decide
theorem f12Never (m : Machine) (hm : compatible f12 m) : NeverHalts m := by
  exact f12Data.sound _ (f12Data.fastValid_sound _ f12Checked) m hm
theorem f12Bound (B : Nat) (m : Machine) (hm : compatible f12 m) : WeightedBound B m := weighted_never B m (f12Never m hm)
#print axioms f12Bound

def f13 : PartialMachine := fromCodes [7, 24, 11, 24, 13, 9, 16, 24, 18, 11, 24, 24]
def f13Data : Data 1 := ⟨0,[0, 0],[2, 4, 8, 8, 4, 64, 64],[64, 64, 4, 64, 4, 64, 64],96⟩
theorem f13Checked : f13Data.fastValid f13 = true := by decide
theorem f13Never (m : Machine) (hm : compatible f13 m) : NeverHalts m := by
  exact f13Data.sound _ (f13Data.fastValid_sound _ f13Checked) m hm
theorem f13Bound (B : Nat) (m : Machine) (hm : compatible f13 m) : WeightedBound B m := weighted_never B m (f13Never m hm)
#print axioms f13Bound

def f14 : PartialMachine := fromCodes [7, 24, 11, 24, 13, 8, 16, 3, 10, 24, 24, 24]
def f14Data : Data 6 := ⟨0,[0, 1, 2, 3, 2, 2, 4, 5, 2, 2, 0, 1],[128, 256, 8, 524288, 64, 68719476736, 524288, 1048576, 32768, 68719476736, 68719476736, 68719476736, 8192, 16384, 32768, 73015025672, 73015029832, 68719476736, 2147483648, 4294967296, 134217728, 68719476736, 524288, 68719476736, 8192, 16384, 32768, 4294967296, 4096, 68719476736, 128, 256, 8, 68719476736, 64, 68719476736, 68719476736],[68719476736, 68719476736, 524288, 64, 68719476736, 68719476736, 68719476736, 68719476736, 4294967296, 262144, 68719476736, 68719476736, 68719476736, 68719476736, 73015025672, 4096, 68719476736, 68719476736, 68719476736, 68719476736, 8, 1073741824, 68719476736, 68719476736, 68719476736, 68719476736, 4294967296, 4096, 68719476736, 68719476736, 68719476736, 68719476736, 524288, 64, 68719476736, 68719476736, 68719476736],114750390050⟩
theorem f14Checked : f14Data.fastValid f14 = true := by decide
theorem f14Never (m : Machine) (hm : compatible f14 m) : NeverHalts m := by
  exact f14Data.sound _ (f14Data.fastValid_sound _ f14Checked) m hm
theorem f14Bound (B : Nat) (m : Machine) (hm : compatible f14 m) : WeightedBound B m := weighted_never B m (f14Never m hm)
#print axioms f14Bound

end BB6.Agent46Raw131FAR
