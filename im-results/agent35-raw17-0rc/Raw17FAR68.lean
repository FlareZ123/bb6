import FastFAR
import WeightedTNF
import Raw17Hard45

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent35Raw17FAR
open BB6Coverage BB6Coverage.FAR BB6.Agent13BlankDelay

def f01 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 16, 13, 21, 7, 14, 24]
def f01Data : Data 1 := ⟨0,[0, 0],[2, 4, 12, 12, 32, 12, 64],[8, 4, 12, 8, 2, 64, 64],64⟩
theorem f01Checked : f01Data.fastValid f01 = true := by decide
theorem f01Never (m : Machine) (hm : compatible f01 m) : NeverHalts m := by
  exact f01Data.sound _ (f01Data.fastValid_sound _ f01Checked) m hm
theorem f01Bound (m : Machine) (hm : compatible f01 m) : WeightedBound 1000 m := weighted_never 1000 m (f01Never m hm)
#print axioms f01Bound

def f02 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 16, 13, 21, 10, 14, 24]
def f02Data : Data 1 := ⟨0,[0, 0],[2, 4, 12, 12, 32, 12, 64],[8, 4, 12, 8, 12, 64, 64],64⟩
theorem f02Checked : f02Data.fastValid f02 = true := by decide
theorem f02Never (m : Machine) (hm : compatible f02 m) : NeverHalts m := by
  exact f02Data.sound _ (f02Data.fastValid_sound _ f02Checked) m hm
theorem f02Bound (m : Machine) (hm : compatible f02 m) : WeightedBound 1000 m := weighted_never 1000 m (f02Never m hm)
#print axioms f02Bound

def f03 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 16, 13, 21, 14, 15, 24]
def f03Data : Data 1 := ⟨0,[0, 0],[2, 4, 12, 8, 32, 8, 64],[8, 4, 12, 8, 8, 64, 64],64⟩
theorem f03Checked : f03Data.fastValid f03 = true := by decide
theorem f03Never (m : Machine) (hm : compatible f03 m) : NeverHalts m := by
  exact f03Data.sound _ (f03Data.fastValid_sound _ f03Checked) m hm
theorem f03Bound (m : Machine) (hm : compatible f03 m) : WeightedBound 1000 m := weighted_never 1000 m (f03Never m hm)
#print axioms f03Bound

def f04 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 16, 13, 21, 24, 22, 3]
def f04Data : Data 2 := ⟨0,[0, 1, 0, 1],[128, 256, 8, 8, 32, 8, 128, 256, 4, 4096, 32, 8, 4096],[8, 4, 4, 8, 4096, 64, 8, 4, 8, 8, 4096, 64, 4096],4608⟩
theorem f04Checked : f04Data.fastValid f04 = true := by decide
theorem f04Never (m : Machine) (hm : compatible f04 m) : NeverHalts m := by
  exact f04Data.sound _ (f04Data.fastValid_sound _ f04Checked) m hm
theorem f04Bound (m : Machine) (hm : compatible f04 m) : WeightedBound 1000 m := weighted_never 1000 m (f04Never m hm)
#print axioms f04Bound

def f05 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 16, 13, 21, 24, 22, 15]
def f05Data : Data 2 := ⟨0,[0, 1, 0, 1],[128, 256, 8, 8, 32, 8, 128, 256, 4, 4096, 32, 8, 4096],[8, 4, 4, 8, 4096, 512, 8, 4, 8, 8, 4096, 512, 4096],4608⟩
theorem f05Checked : f05Data.fastValid f05 = true := by decide
theorem f05Never (m : Machine) (hm : compatible f05 m) : NeverHalts m := by
  exact f05Data.sound _ (f05Data.fastValid_sound _ f05Checked) m hm
theorem f05Bound (m : Machine) (hm : compatible f05 m) : WeightedBound 1000 m := weighted_never 1000 m (f05Never m hm)
#print axioms f05Bound

def f06 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 16, 13, 22, 24, 3, 22]
def f06Data : Data 2 := ⟨0,[0, 1, 0, 1],[128, 256, 8, 0, 8, 64, 128, 256, 4, 4096, 8, 64, 4096],[8, 4, 4, 8, 4096, 8, 8, 4, 8, 8, 4096, 8, 4096],4608⟩
theorem f06Checked : f06Data.fastValid f06 = true := by decide
theorem f06Never (m : Machine) (hm : compatible f06 m) : NeverHalts m := by
  exact f06Data.sound _ (f06Data.fastValid_sound _ f06Checked) m hm
theorem f06Bound (m : Machine) (hm : compatible f06 m) : WeightedBound 1000 m := weighted_never 1000 m (f06Never m hm)
#print axioms f06Bound

def f07 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 16, 13, 22, 24, 15, 22]
def f07Data : Data 2 := ⟨0,[0, 1, 0, 1],[128, 256, 8, 0, 8, 512, 128, 256, 4, 4096, 8, 512, 4096],[8, 4, 4, 8, 4096, 8, 8, 4, 8, 8, 4096, 8, 4096],6688⟩
theorem f07Checked : f07Data.fastValid f07 = true := by decide
theorem f07Never (m : Machine) (hm : compatible f07 m) : NeverHalts m := by
  exact f07Data.sound _ (f07Data.fastValid_sound _ f07Checked) m hm
theorem f07Bound (m : Machine) (hm : compatible f07 m) : WeightedBound 1000 m := weighted_never 1000 m (f07Never m hm)
#print axioms f07Bound

def f08 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 16, 13, 23, 8, 18, 24]
def f08Data : Data 2 := ⟨0,[0, 1, 0, 1],[128, 256, 8, 8, 2048, 4096, 128, 256, 4, 8, 2048, 8, 4096],[8, 4, 4, 8, 8, 4096, 8, 4, 8, 8, 8, 4096, 4096],4128⟩
theorem f08Checked : f08Data.fastValid f08 = true := by decide
theorem f08Never (m : Machine) (hm : compatible f08 m) : NeverHalts m := by
  exact f08Data.sound _ (f08Data.fastValid_sound _ f08Checked) m hm
theorem f08Bound (m : Machine) (hm : compatible f08 m) : WeightedBound 1000 m := weighted_never 1000 m (f08Never m hm)
#print axioms f08Bound

def f09 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 16, 13, 23, 24, 22, 8]
def f09Data : Data 2 := ⟨0,[0, 1, 0, 1],[128, 256, 8, 8, 2048, 8, 128, 256, 4, 4096, 2048, 8, 4096],[8, 4, 4, 8, 4096, 8, 8, 4, 8, 8, 4096, 8, 4096],4608⟩
theorem f09Checked : f09Data.fastValid f09 = true := by decide
theorem f09Never (m : Machine) (hm : compatible f09 m) : NeverHalts m := by
  exact f09Data.sound _ (f09Data.fastValid_sound _ f09Checked) m hm
theorem f09Bound (m : Machine) (hm : compatible f09 m) : WeightedBound 1000 m := weighted_never 1000 m (f09Never m hm)
#print axioms f09Bound

def f10 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 17, 13, 18, 21, 24, 0]
def f10Data : Data 2 := ⟨0,[0, 1, 0, 1],[128, 256, 8, 16, 8, 4096, 128, 256, 4, 16, 256, 4096, 4096],[8, 4, 4, 8, 32, 256, 8, 4, 8, 8, 32, 16, 4096],6176⟩
theorem f10Checked : f10Data.fastValid f10 = true := by decide
theorem f10Never (m : Machine) (hm : compatible f10 m) : NeverHalts m := by
  exact f10Data.sound _ (f10Data.fastValid_sound _ f10Checked) m hm
theorem f10Bound (m : Machine) (hm : compatible f10 m) : WeightedBound 1000 m := weighted_never 1000 m (f10Never m hm)
#print axioms f10Bound

def f11 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 17, 13, 18, 21, 24, 3]
def f11Data : Data 1 := ⟨0,[0, 0],[2, 4, 12, 16, 9, 64, 64],[8, 4, 12, 8, 32, 1, 64],96⟩
theorem f11Checked : f11Data.fastValid f11 = true := by decide
theorem f11Never (m : Machine) (hm : compatible f11 m) : NeverHalts m := by
  exact f11Data.sound _ (f11Data.fastValid_sound _ f11Checked) m hm
theorem f11Bound (m : Machine) (hm : compatible f11 m) : WeightedBound 1000 m := weighted_never 1000 m (f11Never m hm)
#print axioms f11Bound

def f12 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 17, 13, 18, 21, 24, 15]
def f12Data : Data 1 := ⟨0,[0, 0],[2, 4, 12, 16, 8, 64, 64],[8, 4, 12, 8, 32, 8, 64],96⟩
theorem f12Checked : f12Data.fastValid f12 = true := by decide
theorem f12Never (m : Machine) (hm : compatible f12 m) : NeverHalts m := by
  exact f12Data.sound _ (f12Data.fastValid_sound _ f12Checked) m hm
theorem f12Bound (m : Machine) (hm : compatible f12 m) : WeightedBound 1000 m := weighted_never 1000 m (f12Never m hm)
#print axioms f12Bound

def f13 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 17, 13, 18, 23, 24, 1]
def f13Data : Data 1 := ⟨0,[0, 0],[2, 4, 12, 16, 9, 64, 64],[8, 4, 12, 8, 32, 1, 64],96⟩
theorem f13Checked : f13Data.fastValid f13 = true := by decide
theorem f13Never (m : Machine) (hm : compatible f13 m) : NeverHalts m := by
  exact f13Data.sound _ (f13Data.fastValid_sound _ f13Checked) m hm
theorem f13Bound (m : Machine) (hm : compatible f13 m) : WeightedBound 1000 m := weighted_never 1000 m (f13Never m hm)
#print axioms f13Bound

def f14 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 17, 13, 18, 23, 24, 3]
def f14Data : Data 1 := ⟨0,[0, 0],[2, 4, 12, 16, 9, 64, 64],[8, 4, 12, 8, 32, 1, 64],96⟩
theorem f14Checked : f14Data.fastValid f14 = true := by decide
theorem f14Never (m : Machine) (hm : compatible f14 m) : NeverHalts m := by
  exact f14Data.sound _ (f14Data.fastValid_sound _ f14Checked) m hm
theorem f14Bound (m : Machine) (hm : compatible f14 m) : WeightedBound 1000 m := weighted_never 1000 m (f14Never m hm)
#print axioms f14Bound

def f15 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 17, 13, 18, 23, 24, 8]
def f15Data : Data 4 := ⟨0,[0, 1, 0, 2, 3, 2, 0, 1],[128, 256, 8, 16, 8, 16777216, 8192, 16384, 1048580, 16, 8, 16777216, 8192, 16384, 1048580, 4194304, 16, 16777216, 128, 256, 8, 16, 2048, 16777216, 16777216],[8, 4, 1048580, 8, 2048, 24, 8, 4, 8, 8, 131072, 8, 2097152, 1048576, 8, 2097152, 131072, 16, 8, 4, 1048576, 8, 2048, 8, 16777216],29526048⟩
theorem f15Checked : f15Data.fastValid f15 = true := by decide
theorem f15Never (m : Machine) (hm : compatible f15 m) : NeverHalts m := by
  exact f15Data.sound _ (f15Data.fastValid_sound _ f15Checked) m hm
theorem f15Bound (m : Machine) (hm : compatible f15 m) : WeightedBound 1000 m := weighted_never 1000 m (f15Never m hm)
#print axioms f15Bound

def f16 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 17, 13, 18, 23, 24, 11]
def f16Data : Data 1 := ⟨0,[0, 0],[2, 4, 12, 16, 12, 64, 64],[8, 4, 12, 8, 32, 4, 64],96⟩
theorem f16Checked : f16Data.fastValid f16 = true := by decide
theorem f16Never (m : Machine) (hm : compatible f16 m) : NeverHalts m := by
  exact f16Data.sound _ (f16Data.fastValid_sound _ f16Checked) m hm
theorem f16Bound (m : Machine) (hm : compatible f16 m) : WeightedBound 1000 m := weighted_never 1000 m (f16Never m hm)
#print axioms f16Bound

def f17 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 17, 13, 18, 23, 24, 13]
def f17Data : Data 1 := ⟨0,[0, 0],[2, 4, 12, 16, 8, 64, 64],[8, 4, 12, 8, 32, 8, 64],96⟩
theorem f17Checked : f17Data.fastValid f17 = true := by decide
theorem f17Never (m : Machine) (hm : compatible f17 m) : NeverHalts m := by
  exact f17Data.sound _ (f17Data.fastValid_sound _ f17Checked) m hm
theorem f17Bound (m : Machine) (hm : compatible f17 m) : WeightedBound 1000 m := weighted_never 1000 m (f17Never m hm)
#print axioms f17Bound

def f18 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 17, 13, 18, 23, 24, 15]
def f18Data : Data 1 := ⟨0,[0, 0],[2, 4, 12, 16, 8, 64, 64],[8, 4, 12, 8, 32, 8, 64],96⟩
theorem f18Checked : f18Data.fastValid f18 = true := by decide
theorem f18Never (m : Machine) (hm : compatible f18 m) : NeverHalts m := by
  exact f18Data.sound _ (f18Data.fastValid_sound _ f18Checked) m hm
theorem f18Bound (m : Machine) (hm : compatible f18 m) : WeightedBound 1000 m := weighted_never 1000 m (f18Never m hm)
#print axioms f18Bound

def f19 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 17, 13, 20, 24, 22, 3]
def f19Data : Data 1 := ⟨0,[0, 0],[2, 4, 12, 16, 18, 8, 64],[8, 4, 12, 8, 64, 1, 64],64⟩
theorem f19Checked : f19Data.fastValid f19 = true := by decide
theorem f19Never (m : Machine) (hm : compatible f19 m) : NeverHalts m := by
  exact f19Data.sound _ (f19Data.fastValid_sound _ f19Checked) m hm
theorem f19Bound (m : Machine) (hm : compatible f19 m) : WeightedBound 1000 m := weighted_never 1000 m (f19Never m hm)
#print axioms f19Bound

def f20 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 17, 13, 20, 24, 22, 15]
def f20Data : Data 1 := ⟨0,[0, 0],[2, 4, 12, 16, 16, 8, 64],[8, 4, 12, 8, 64, 8, 64],64⟩
theorem f20Checked : f20Data.fastValid f20 = true := by decide
theorem f20Never (m : Machine) (hm : compatible f20 m) : NeverHalts m := by
  exact f20Data.sound _ (f20Data.fastValid_sound _ f20Checked) m hm
theorem f20Bound (m : Machine) (hm : compatible f20 m) : WeightedBound 1000 m := weighted_never 1000 m (f20Never m hm)
#print axioms f20Bound

def f21 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 17, 13, 21, 24, 22, 3]
def f21Data : Data 1 := ⟨0,[0, 0],[2, 4, 12, 16, 32, 8, 64],[8, 4, 12, 8, 64, 1, 64],64⟩
theorem f21Checked : f21Data.fastValid f21 = true := by decide
theorem f21Never (m : Machine) (hm : compatible f21 m) : NeverHalts m := by
  exact f21Data.sound _ (f21Data.fastValid_sound _ f21Checked) m hm
theorem f21Bound (m : Machine) (hm : compatible f21 m) : WeightedBound 1000 m := weighted_never 1000 m (f21Never m hm)
#print axioms f21Bound

def f22 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 17, 13, 21, 24, 22, 15]
def f22Data : Data 1 := ⟨0,[0, 0],[2, 4, 12, 16, 32, 8, 64],[8, 4, 12, 8, 64, 8, 64],64⟩
theorem f22Checked : f22Data.fastValid f22 = true := by decide
theorem f22Never (m : Machine) (hm : compatible f22 m) : NeverHalts m := by
  exact f22Data.sound _ (f22Data.fastValid_sound _ f22Checked) m hm
theorem f22Bound (m : Machine) (hm : compatible f22 m) : WeightedBound 1000 m := weighted_never 1000 m (f22Never m hm)
#print axioms f22Bound

def f23 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 17, 13, 22, 18, 8, 24]
def f23Data : Data 3 := ⟨0,[0, 1, 2, 1, 0, 1],[128, 256, 8, 16, 8, 16, 128, 256, 16384, 65536, 262144, 24, 128, 256, 8, 16, 8, 8, 262144],[8, 4, 16384, 8, 8, 262144, 32768, 16384, 8, 32768, 262152, 262144, 8, 4, 16384, 8, 262144, 262144, 262144],263168⟩
theorem f23Checked : f23Data.fastValid f23 = true := by decide
theorem f23Never (m : Machine) (hm : compatible f23 m) : NeverHalts m := by
  exact f23Data.sound _ (f23Data.fastValid_sound _ f23Checked) m hm
theorem f23Bound (m : Machine) (hm : compatible f23 m) : WeightedBound 1000 m := weighted_never 1000 m (f23Never m hm)
#print axioms f23Bound

def f24 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 17, 13, 22, 0, 12, 24]
def f24Data : Data 2 := ⟨0,[0, 1, 0, 1],[128, 256, 8, 16, 264, 264, 128, 256, 4, 16, 4096, 16, 4096],[8, 4, 4, 8, 256, 4096, 8, 4, 8, 8, 16, 4096, 4096],5120⟩
theorem f24Checked : f24Data.fastValid f24 = true := by decide
theorem f24Never (m : Machine) (hm : compatible f24 m) : NeverHalts m := by
  exact f24Data.sound _ (f24Data.fastValid_sound _ f24Checked) m hm
theorem f24Bound (m : Machine) (hm : compatible f24 m) : WeightedBound 1000 m := weighted_never 1000 m (f24Never m hm)
#print axioms f24Bound

def f25 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 17, 13, 22, 3, 18, 24]
def f25Data : Data 4 := ⟨0,[0, 1, 2, 1, 3, 3, 2, 1],[128, 256, 2097160, 16, 0, 0, 128, 256, 16384, 65536, 16777216, 32768, 524288, 1048576, 2097160, 4194304, 2097152, 16777216, 128, 256, 49152, 65536, 16777216, 32768, 16777216],[8, 4, 16384, 8, 64, 16777216, 32768, 16384, 2097160, 32768, 64, 16777216, 2097152, 1048576, 16384, 2097152, 262144, 16777216, 32768, 16384, 49152, 32768, 64, 16777216, 16777216],30583808⟩
theorem f25Checked : f25Data.fastValid f25 = true := by decide
theorem f25Never (m : Machine) (hm : compatible f25 m) : NeverHalts m := by
  exact f25Data.sound _ (f25Data.fastValid_sound _ f25Checked) m hm
theorem f25Bound (m : Machine) (hm : compatible f25 m) : WeightedBound 1000 m := weighted_never 1000 m (f25Never m hm)
#print axioms f25Bound

def f26 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 17, 13, 22, 15, 18, 24]
def f26Data : Data 4 := ⟨0,[0, 1, 2, 1, 3, 3, 2, 1],[128, 256, 2097160, 16, 0, 0, 128, 256, 16384, 65536, 16777216, 32768, 524288, 1048576, 2097160, 4194304, 2097152, 16777216, 128, 256, 49152, 65536, 16777216, 32768, 16777216],[8, 4, 16384, 8, 512, 16777216, 32768, 16384, 2097160, 32768, 512, 16777216, 2097152, 1048576, 16384, 2097152, 2097152, 16777216, 32768, 16384, 49152, 32768, 512, 16777216, 16777216],30583808⟩
theorem f26Checked : f26Data.fastValid f26 = true := by decide
theorem f26Never (m : Machine) (hm : compatible f26 m) : NeverHalts m := by
  exact f26Data.sound _ (f26Data.fastValid_sound _ f26Checked) m hm
theorem f26Bound (m : Machine) (hm : compatible f26 m) : WeightedBound 1000 m := weighted_never 1000 m (f26Never m hm)
#print axioms f26Bound

def f27 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 17, 13, 22, 24, 22, 3]
def f27Data : Data 1 := ⟨0,[0, 0],[2, 4, 12, 16, 8, 8, 64],[8, 4, 12, 8, 64, 1, 64],64⟩
theorem f27Checked : f27Data.fastValid f27 = true := by decide
theorem f27Never (m : Machine) (hm : compatible f27 m) : NeverHalts m := by
  exact f27Data.sound _ (f27Data.fastValid_sound _ f27Checked) m hm
theorem f27Bound (m : Machine) (hm : compatible f27 m) : WeightedBound 1000 m := weighted_never 1000 m (f27Never m hm)
#print axioms f27Bound

def f28 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 17, 13, 22, 24, 22, 15]
def f28Data : Data 1 := ⟨0,[0, 0],[2, 4, 12, 16, 8, 8, 64],[8, 4, 12, 8, 64, 8, 64],64⟩
theorem f28Checked : f28Data.fastValid f28 = true := by decide
theorem f28Never (m : Machine) (hm : compatible f28 m) : NeverHalts m := by
  exact f28Data.sound _ (f28Data.fastValid_sound _ f28Checked) m hm
theorem f28Bound (m : Machine) (hm : compatible f28 m) : WeightedBound 1000 m := weighted_never 1000 m (f28Never m hm)
#print axioms f28Bound

def f29 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 18, 13, 8, 24, 24, 24]
def f29Data : Data 2 := ⟨0,[0, 1, 0, 1],[128, 256, 8, 8, 8, 4096, 128, 256, 4, 4096, 8, 4096, 4096],[8, 4, 4, 8, 4096, 4096, 8, 4, 8, 8, 4096, 4096, 4096],6688⟩
theorem f29Checked : f29Data.fastValid f29 = true := by decide
theorem f29Never (m : Machine) (hm : compatible f29 m) : NeverHalts m := by
  exact f29Data.sound _ (f29Data.fastValid_sound _ f29Checked) m hm
theorem f29Bound (m : Machine) (hm : compatible f29 m) : WeightedBound 1000 m := weighted_never 1000 m (f29Never m hm)
#print axioms f29Bound

def f30 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 18, 13, 16, 20, 24, 7]
def f30Data : Data 3 := ⟨0,[0, 1, 2, 1, 0, 1],[0, 32, 128, 1024, 16, 262144, 32, 16, 128, 1024, 65536, 262144, 32, 32, 128, 1024, 16, 262144, 262144],[65536, 16, 64, 65536, 32, 0, 16, 32, 64, 16, 131072, 32, 65536, 16, 64, 65536, 32, 32, 262144],407650⟩
theorem f30Checked : f30Data.fastValid (reflectPartial f30) = true := by decide
theorem f30Never (m : Machine) (hm : compatible f30 m) : NeverHalts m := by
  exact reflectNever m (f30Data.sound _ (f30Data.fastValid_sound _ f30Checked) (reflectTable m) (reflectCompatible _ m hm))
theorem f30Bound (m : Machine) (hm : compatible f30 m) : WeightedBound 1000 m := weighted_never 1000 m (f30Never m hm)
#print axioms f30Bound

def f31 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 18, 13, 16, 21, 2, 24]
def f31Data : Data 2 := ⟨0,[0, 1, 0, 1],[128, 256, 8, 12, 12, 4, 128, 256, 4, 4096, 4, 8, 4096],[8, 4, 4, 8, 32, 4096, 8, 4, 8, 8, 32, 4096, 4096],4608⟩
theorem f31Checked : f31Data.fastValid f31 = true := by decide
theorem f31Never (m : Machine) (hm : compatible f31 m) : NeverHalts m := by
  exact f31Data.sound _ (f31Data.fastValid_sound _ f31Checked) m hm
theorem f31Bound (m : Machine) (hm : compatible f31 m) : WeightedBound 1000 m := weighted_never 1000 m (f31Never m hm)
#print axioms f31Bound

def f32 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 18, 13, 16, 21, 4, 24]
def f32Data : Data 2 := ⟨0,[0, 1, 0, 1],[128, 256, 8, 12, 12, 4, 128, 256, 4, 4096, 4, 8, 4096],[8, 4, 4, 8, 32, 4096, 8, 4, 8, 8, 32, 4096, 4096],4608⟩
theorem f32Checked : f32Data.fastValid f32 = true := by decide
theorem f32Never (m : Machine) (hm : compatible f32 m) : NeverHalts m := by
  exact f32Data.sound _ (f32Data.fastValid_sound _ f32Checked) m hm
theorem f32Bound (m : Machine) (hm : compatible f32 m) : WeightedBound 1000 m := weighted_never 1000 m (f32Never m hm)
#print axioms f32Bound

def f33 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 18, 13, 16, 21, 10, 24]
def f33Data : Data 2 := ⟨0,[0, 1, 0, 1],[128, 256, 8, 12, 12, 12, 128, 256, 4, 4096, 12, 12, 4096],[8, 4, 4, 8, 32, 4096, 8, 4, 8, 8, 32, 4096, 4096],4608⟩
theorem f33Checked : f33Data.fastValid f33 = true := by decide
theorem f33Never (m : Machine) (hm : compatible f33 m) : NeverHalts m := by
  exact f33Data.sound _ (f33Data.fastValid_sound _ f33Checked) m hm
theorem f33Bound (m : Machine) (hm : compatible f33 m) : WeightedBound 1000 m := weighted_never 1000 m (f33Never m hm)
#print axioms f33Bound

def f34 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 18, 13, 16, 23, 6, 24]
def f34Data : Data 2 := ⟨0,[0, 1, 0, 1],[128, 256, 8, 12, 12, 8, 128, 256, 4, 4096, 4, 4, 4096],[8, 4, 4, 8, 2048, 4096, 8, 4, 8, 8, 2048, 4096, 4096],4608⟩
theorem f34Checked : f34Data.fastValid f34 = true := by decide
theorem f34Never (m : Machine) (hm : compatible f34 m) : NeverHalts m := by
  exact f34Data.sound _ (f34Data.fastValid_sound _ f34Checked) m hm
theorem f34Bound (m : Machine) (hm : compatible f34 m) : WeightedBound 1000 m := weighted_never 1000 m (f34Never m hm)
#print axioms f34Bound

def f35 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 18, 13, 16, 23, 9, 24]
def f35Data : Data 2 := ⟨0,[0, 1, 0, 1],[128, 256, 8, 12, 12, 4, 128, 256, 4, 4096, 4, 4, 4096],[8, 4, 4, 8, 2048, 4096, 8, 4, 8, 8, 2048, 4096, 4096],4608⟩
theorem f35Checked : f35Data.fastValid f35 = true := by decide
theorem f35Never (m : Machine) (hm : compatible f35 m) : NeverHalts m := by
  exact f35Data.sound _ (f35Data.fastValid_sound _ f35Checked) m hm
theorem f35Bound (m : Machine) (hm : compatible f35 m) : WeightedBound 1000 m := weighted_never 1000 m (f35Never m hm)
#print axioms f35Bound

def f36 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 18, 13, 16, 23, 13, 24]
def f36Data : Data 2 := ⟨0,[0, 1, 0, 1],[128, 256, 8, 8, 8, 8, 128, 256, 4, 4096, 8, 8, 4096],[8, 4, 4, 8, 2048, 4096, 8, 4, 8, 8, 2048, 4096, 4096],4608⟩
theorem f36Checked : f36Data.fastValid f36 = true := by decide
theorem f36Never (m : Machine) (hm : compatible f36 m) : NeverHalts m := by
  exact f36Data.sound _ (f36Data.fastValid_sound _ f36Checked) m hm
theorem f36Bound (m : Machine) (hm : compatible f36 m) : WeightedBound 1000 m := weighted_never 1000 m (f36Never m hm)
#print axioms f36Bound

def f37 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 18, 13, 17, 22, 8, 24]
def f37Data : Data 2 := ⟨0,[0, 1, 0, 1],[128, 256, 8, 8, 16, 8, 128, 256, 4, 4104, 16, 8, 4096],[8, 4, 4, 8, 8, 4096, 8, 4, 8, 8, 4096, 4096, 4096],4608⟩
theorem f37Checked : f37Data.fastValid f37 = true := by decide
theorem f37Never (m : Machine) (hm : compatible f37 m) : NeverHalts m := by
  exact f37Data.sound _ (f37Data.fastValid_sound _ f37Checked) m hm
theorem f37Bound (m : Machine) (hm : compatible f37 m) : WeightedBound 1000 m := weighted_never 1000 m (f37Never m hm)
#print axioms f37Bound

def f38 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 18, 13, 18, 21, 24, 0]
def f38Data : Data 1 := ⟨0,[0, 0],[2, 4, 12, 12, 12, 64, 64],[8, 4, 12, 8, 32, 12, 64],96⟩
theorem f38Checked : f38Data.fastValid f38 = true := by decide
theorem f38Never (m : Machine) (hm : compatible f38 m) : NeverHalts m := by
  exact f38Data.sound _ (f38Data.fastValid_sound _ f38Checked) m hm
theorem f38Bound (m : Machine) (hm : compatible f38 m) : WeightedBound 1000 m := weighted_never 1000 m (f38Never m hm)
#print axioms f38Bound

def f39 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 18, 13, 18, 23, 24, 1]
def f39Data : Data 1 := ⟨0,[0, 0],[2, 4, 12, 9, 9, 64, 64],[8, 4, 12, 8, 32, 1, 64],96⟩
theorem f39Checked : f39Data.fastValid f39 = true := by decide
theorem f39Never (m : Machine) (hm : compatible f39 m) : NeverHalts m := by
  exact f39Data.sound _ (f39Data.fastValid_sound _ f39Checked) m hm
theorem f39Bound (m : Machine) (hm : compatible f39 m) : WeightedBound 1000 m := weighted_never 1000 m (f39Never m hm)
#print axioms f39Bound

def f40 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 18, 13, 18, 23, 24, 11]
def f40Data : Data 1 := ⟨0,[0, 0],[2, 4, 12, 12, 12, 64, 64],[8, 4, 12, 8, 32, 4, 64],96⟩
theorem f40Checked : f40Data.fastValid f40 = true := by decide
theorem f40Never (m : Machine) (hm : compatible f40 m) : NeverHalts m := by
  exact f40Data.sound _ (f40Data.fastValid_sound _ f40Checked) m hm
theorem f40Bound (m : Machine) (hm : compatible f40 m) : WeightedBound 1000 m := weighted_never 1000 m (f40Never m hm)
#print axioms f40Bound

def f41 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 18, 13, 18, 23, 24, 13]
def f41Data : Data 1 := ⟨0,[0, 0],[2, 4, 12, 8, 8, 64, 64],[8, 4, 12, 8, 32, 8, 64],96⟩
theorem f41Checked : f41Data.fastValid f41 = true := by decide
theorem f41Never (m : Machine) (hm : compatible f41 m) : NeverHalts m := by
  exact f41Data.sound _ (f41Data.fastValid_sound _ f41Checked) m hm
theorem f41Bound (m : Machine) (hm : compatible f41 m) : WeightedBound 1000 m := weighted_never 1000 m (f41Never m hm)
#print axioms f41Bound

def f42 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 18, 13, 19, 22, 24, 8]
def f42Data : Data 2 := ⟨0,[0, 1, 0, 1],[128, 256, 8, 8, 1024, 4096, 128, 256, 4, 4104, 1024, 4096, 4096],[8, 4, 4, 8, 4096, 8, 8, 4, 8, 8, 8, 8, 4096],6688⟩
theorem f42Checked : f42Data.fastValid f42 = true := by decide
theorem f42Never (m : Machine) (hm : compatible f42 m) : NeverHalts m := by
  exact f42Data.sound _ (f42Data.fastValid_sound _ f42Checked) m hm
theorem f42Bound (m : Machine) (hm : compatible f42 m) : WeightedBound 1000 m := weighted_never 1000 m (f42Never m hm)
#print axioms f42Bound

def f43 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 18, 13, 20, 24, 0, 0]
def f43Data : Data 2 := ⟨0,[0, 1, 0, 1],[128, 256, 8, 12, 12, 256, 128, 256, 4, 4096, 12, 12, 4096],[8, 4, 4, 8, 4096, 256, 8, 4, 8, 8, 4096, 12, 4096],4608⟩
theorem f43Checked : f43Data.fastValid f43 = true := by decide
theorem f43Never (m : Machine) (hm : compatible f43 m) : NeverHalts m := by
  exact f43Data.sound _ (f43Data.fastValid_sound _ f43Checked) m hm
theorem f43Bound (m : Machine) (hm : compatible f43 m) : WeightedBound 1000 m := weighted_never 1000 m (f43Never m hm)
#print axioms f43Bound

def f44 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 18, 13, 20, 24, 0, 8]
def f44Data : Data 2 := ⟨0,[0, 1, 0, 1],[128, 256, 8, 12, 12, 256, 128, 256, 4, 4096, 12, 12, 4096],[8, 4, 4, 8, 4096, 12, 8, 4, 8, 8, 4096, 12, 4096],4608⟩
theorem f44Checked : f44Data.fastValid f44 = true := by decide
theorem f44Never (m : Machine) (hm : compatible f44 m) : NeverHalts m := by
  exact f44Data.sound _ (f44Data.fastValid_sound _ f44Checked) m hm
theorem f44Bound (m : Machine) (hm : compatible f44 m) : WeightedBound 1000 m := weighted_never 1000 m (f44Never m hm)
#print axioms f44Bound

def f46 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 18, 13, 20, 24, 0, 13]
def f46Data : Data 2 := ⟨0,[0, 1, 0, 1],[128, 256, 8, 12, 12, 256, 128, 256, 4, 4096, 12, 12, 4096],[8, 4, 4, 8, 4096, 8, 8, 4, 8, 8, 4096, 8, 4096],4608⟩
theorem f46Checked : f46Data.fastValid f46 = true := by decide
theorem f46Never (m : Machine) (hm : compatible f46 m) : NeverHalts m := by
  exact f46Data.sound _ (f46Data.fastValid_sound _ f46Checked) m hm
theorem f46Bound (m : Machine) (hm : compatible f46 m) : WeightedBound 1000 m := weighted_never 1000 m (f46Never m hm)
#print axioms f46Bound

def f47 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 18, 13, 20, 24, 0, 17]
def f47Data : Data 2 := ⟨0,[0, 1, 0, 1],[128, 256, 8, 12, 12, 256, 128, 256, 4, 4096, 12, 12, 4096],[8, 4, 4, 8, 4096, 16, 8, 4, 8, 8, 4096, 16, 4096],4608⟩
theorem f47Checked : f47Data.fastValid f47 = true := by decide
theorem f47Never (m : Machine) (hm : compatible f47 m) : NeverHalts m := by
  exact f47Data.sound _ (f47Data.fastValid_sound _ f47Checked) m hm
theorem f47Bound (m : Machine) (hm : compatible f47 m) : WeightedBound 1000 m := weighted_never 1000 m (f47Never m hm)
#print axioms f47Bound

def f48 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 18, 13, 20, 24, 0, 23]
def f48Data : Data 2 := ⟨0,[0, 1, 0, 1],[128, 256, 8, 12, 12, 256, 128, 256, 4, 4096, 12, 12, 4096],[8, 4, 4, 8, 4096, 2048, 8, 4, 8, 8, 4096, 2048, 4096],4608⟩
theorem f48Checked : f48Data.fastValid f48 = true := by decide
theorem f48Never (m : Machine) (hm : compatible f48 m) : NeverHalts m := by
  exact f48Data.sound _ (f48Data.fastValid_sound _ f48Checked) m hm
theorem f48Bound (m : Machine) (hm : compatible f48 m) : WeightedBound 1000 m := weighted_never 1000 m (f48Never m hm)
#print axioms f48Bound

def f49 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 18, 13, 20, 24, 6, 24]
def f49Data : Data 3 := ⟨0,[0, 1, 2, 1, 0, 1],[128, 256, 8, 8, 8, 8, 128, 256, 16384, 262144, 262144, 16384, 128, 256, 8, 262144, 8, 8, 262144],[8, 4, 16384, 8, 262144, 262144, 32768, 16384, 8, 32768, 262144, 262144, 8, 4, 16384, 8, 262144, 262144, 262144],296448⟩
theorem f49Checked : f49Data.fastValid f49 = true := by decide
theorem f49Never (m : Machine) (hm : compatible f49 m) : NeverHalts m := by
  exact f49Data.sound _ (f49Data.fastValid_sound _ f49Checked) m hm
theorem f49Bound (m : Machine) (hm : compatible f49 m) : WeightedBound 1000 m := weighted_never 1000 m (f49Never m hm)
#print axioms f49Bound

def f50 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 18, 13, 20, 24, 13, 7]
def f50Data : Data 2 := ⟨0,[0, 1, 0, 1],[128, 256, 8, 8, 8, 8, 128, 256, 4, 4096, 256, 8, 4096],[8, 4, 4, 8, 4096, 128, 8, 4, 8, 8, 4096, 128, 4096],4608⟩
theorem f50Checked : f50Data.fastValid f50 = true := by decide
theorem f50Never (m : Machine) (hm : compatible f50 m) : NeverHalts m := by
  exact f50Data.sound _ (f50Data.fastValid_sound _ f50Checked) m hm
theorem f50Bound (m : Machine) (hm : compatible f50 m) : WeightedBound 1000 m := weighted_never 1000 m (f50Never m hm)
#print axioms f50Bound

def f51 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 18, 13, 20, 24, 13, 10]
def f51Data : Data 2 := ⟨0,[0, 1, 0, 1],[128, 256, 8, 8, 8, 8, 128, 256, 4, 4096, 8, 8, 4096],[8, 4, 4, 8, 4096, 12, 8, 4, 8, 8, 4096, 12, 4096],4608⟩
theorem f51Checked : f51Data.fastValid f51 = true := by decide
theorem f51Never (m : Machine) (hm : compatible f51 m) : NeverHalts m := by
  exact f51Data.sound _ (f51Data.fastValid_sound _ f51Checked) m hm
theorem f51Bound (m : Machine) (hm : compatible f51 m) : WeightedBound 1000 m := weighted_never 1000 m (f51Never m hm)
#print axioms f51Bound

def f52 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 18, 13, 20, 24, 13, 23]
def f52Data : Data 2 := ⟨0,[0, 1, 0, 1],[128, 256, 8, 8, 8, 8, 128, 256, 4, 4096, 8, 8, 4096],[8, 4, 4, 8, 4096, 2048, 8, 4, 8, 8, 4096, 2048, 4096],4608⟩
theorem f52Checked : f52Data.fastValid f52 = true := by decide
theorem f52Never (m : Machine) (hm : compatible f52 m) : NeverHalts m := by
  exact f52Data.sound _ (f52Data.fastValid_sound _ f52Checked) m hm
theorem f52Bound (m : Machine) (hm : compatible f52 m) : WeightedBound 1000 m := weighted_never 1000 m (f52Never m hm)
#print axioms f52Bound

def f53 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 18, 13, 20, 24, 19, 0]
def f53Data : Data 2 := ⟨0,[0, 1, 0, 1],[128, 256, 8, 12, 12, 1024, 128, 256, 4, 4096, 12, 1024, 4096],[8, 4, 4, 8, 4096, 256, 8, 4, 8, 8, 4096, 12, 4096],4608⟩
theorem f53Checked : f53Data.fastValid f53 = true := by decide
theorem f53Never (m : Machine) (hm : compatible f53 m) : NeverHalts m := by
  exact f53Data.sound _ (f53Data.fastValid_sound _ f53Checked) m hm
theorem f53Bound (m : Machine) (hm : compatible f53 m) : WeightedBound 1000 m := weighted_never 1000 m (f53Never m hm)
#print axioms f53Bound

def f54 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 18, 13, 20, 24, 19, 6]
def f54Data : Data 2 := ⟨0,[0, 1, 0, 1],[128, 256, 8, 8, 8, 1024, 128, 256, 4, 4096, 8, 1024, 4096],[8, 4, 4, 8, 4096, 8, 8, 4, 8, 8, 4096, 4, 4096],4608⟩
theorem f54Checked : f54Data.fastValid f54 = true := by decide
theorem f54Never (m : Machine) (hm : compatible f54 m) : NeverHalts m := by
  exact f54Data.sound _ (f54Data.fastValid_sound _ f54Checked) m hm
theorem f54Bound (m : Machine) (hm : compatible f54 m) : WeightedBound 1000 m := weighted_never 1000 m (f54Never m hm)
#print axioms f54Bound

def f55 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 18, 13, 20, 24, 20, 11]
def f55Data : Data 2 := ⟨0,[0, 1, 0, 1],[128, 256, 8, 12, 12, 12, 128, 256, 4, 4096, 4, 4, 4096],[8, 4, 4, 8, 4096, 256, 8, 4, 8, 8, 4096, 256, 4096],4608⟩
theorem f55Checked : f55Data.fastValid f55 = true := by decide
theorem f55Never (m : Machine) (hm : compatible f55 m) : NeverHalts m := by
  exact f55Data.sound _ (f55Data.fastValid_sound _ f55Checked) m hm
theorem f55Bound (m : Machine) (hm : compatible f55 m) : WeightedBound 1000 m := weighted_never 1000 m (f55Never m hm)
#print axioms f55Bound

def f56 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 18, 13, 20, 24, 23, 0]
def f56Data : Data 2 := ⟨0,[0, 1, 0, 1],[128, 256, 8, 12, 2048, 2048, 128, 256, 4, 4096, 12, 2048, 4096],[8, 4, 4, 8, 4096, 256, 8, 4, 8, 8, 4096, 12, 4096],4608⟩
theorem f56Checked : f56Data.fastValid f56 = true := by decide
theorem f56Never (m : Machine) (hm : compatible f56 m) : NeverHalts m := by
  exact f56Data.sound _ (f56Data.fastValid_sound _ f56Checked) m hm
theorem f56Bound (m : Machine) (hm : compatible f56 m) : WeightedBound 1000 m := weighted_never 1000 m (f56Never m hm)
#print axioms f56Bound

def f57 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 18, 13, 21, 3, 24, 14]
def f57Data : Data 1 := ⟨0,[0, 0],[2, 4, 12, 8, 32, 64, 64],[8, 4, 12, 8, 1, 8, 64],112⟩
theorem f57Checked : f57Data.fastValid f57 = true := by decide
theorem f57Never (m : Machine) (hm : compatible f57 m) : NeverHalts m := by
  exact f57Data.sound _ (f57Data.fastValid_sound _ f57Checked) m hm
theorem f57Bound (m : Machine) (hm : compatible f57 m) : WeightedBound 1000 m := weighted_never 1000 m (f57Never m hm)
#print axioms f57Bound

def f58 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 18, 13, 21, 15, 24, 14]
def f58Data : Data 1 := ⟨0,[0, 0],[2, 4, 12, 8, 32, 64, 64],[8, 4, 12, 8, 8, 8, 64],112⟩
theorem f58Checked : f58Data.fastValid f58 = true := by decide
theorem f58Never (m : Machine) (hm : compatible f58 m) : NeverHalts m := by
  exact f58Data.sound _ (f58Data.fastValid_sound _ f58Checked) m hm
theorem f58Bound (m : Machine) (hm : compatible f58 m) : WeightedBound 1000 m := weighted_never 1000 m (f58Never m hm)
#print axioms f58Bound

def f59 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 18, 13, 21, 24, 8, 22]
def f59Data : Data 2 := ⟨0,[0, 1, 0, 1],[128, 256, 8, 8, 32, 8, 128, 256, 4, 4096, 32, 8, 4096],[8, 4, 4, 8, 4096, 8, 8, 4, 8, 8, 4096, 8, 4096],4608⟩
theorem f59Checked : f59Data.fastValid f59 = true := by decide
theorem f59Never (m : Machine) (hm : compatible f59 m) : NeverHalts m := by
  exact f59Data.sound _ (f59Data.fastValid_sound _ f59Checked) m hm
theorem f59Bound (m : Machine) (hm : compatible f59 m) : WeightedBound 1000 m := weighted_never 1000 m (f59Never m hm)
#print axioms f59Bound

def f60 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 18, 13, 22, 8, 17, 24]
def f60Data : Data 3 := ⟨0,[0, 1, 2, 1, 0, 1],[128, 256, 8, 8, 8, 16, 128, 256, 16384, 8, 262144, 65536, 128, 256, 8, 262144, 8, 16, 262144],[8, 4, 16384, 8, 8, 262144, 32768, 16384, 8, 32768, 8, 262144, 8, 4, 16384, 8, 8, 262144, 262144],295936⟩
theorem f60Checked : f60Data.fastValid f60 = true := by decide
theorem f60Never (m : Machine) (hm : compatible f60 m) : NeverHalts m := by
  exact f60Data.sound _ (f60Data.fastValid_sound _ f60Checked) m hm
theorem f60Bound (m : Machine) (hm : compatible f60 m) : WeightedBound 1000 m := weighted_never 1000 m (f60Never m hm)
#print axioms f60Bound

def f61 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 18, 13, 22, 24, 21, 8]
def f61Data : Data 2 := ⟨0,[0, 1, 0, 1],[128, 256, 8, 8, 8, 32, 128, 256, 4, 4096, 8, 32, 4096],[8, 4, 4, 8, 4096, 8, 8, 4, 8, 8, 4096, 8, 4096],4608⟩
theorem f61Checked : f61Data.fastValid f61 = true := by decide
theorem f61Never (m : Machine) (hm : compatible f61 m) : NeverHalts m := by
  exact f61Data.sound _ (f61Data.fastValid_sound _ f61Checked) m hm
theorem f61Bound (m : Machine) (hm : compatible f61 m) : WeightedBound 1000 m := weighted_never 1000 m (f61Never m hm)
#print axioms f61Bound

def f62 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 18, 13, 22, 24, 22, 3]
def f62Data : Data 2 := ⟨0,[0, 1, 0, 1],[128, 256, 8, 8, 8, 8, 128, 256, 4, 4096, 8, 8, 4096],[8, 4, 4, 8, 4096, 64, 8, 4, 8, 8, 4096, 64, 4096],4608⟩
theorem f62Checked : f62Data.fastValid f62 = true := by decide
theorem f62Never (m : Machine) (hm : compatible f62 m) : NeverHalts m := by
  exact f62Data.sound _ (f62Data.fastValid_sound _ f62Checked) m hm
theorem f62Bound (m : Machine) (hm : compatible f62 m) : WeightedBound 1000 m := weighted_never 1000 m (f62Never m hm)
#print axioms f62Bound

def f63 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 18, 13, 22, 24, 22, 15]
def f63Data : Data 2 := ⟨0,[0, 1, 0, 1],[128, 256, 8, 8, 8, 8, 128, 256, 4, 4096, 8, 8, 4096],[8, 4, 4, 8, 4096, 512, 8, 4, 8, 8, 4096, 512, 4096],4608⟩
theorem f63Checked : f63Data.fastValid f63 = true := by decide
theorem f63Never (m : Machine) (hm : compatible f63 m) : NeverHalts m := by
  exact f63Data.sound _ (f63Data.fastValid_sound _ f63Checked) m hm
theorem f63Bound (m : Machine) (hm : compatible f63 m) : WeightedBound 1000 m := weighted_never 1000 m (f63Never m hm)
#print axioms f63Bound

def f64 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 18, 13, 23, 8, 24, 18]
def f64Data : Data 1 := ⟨0,[0, 0],[2, 4, 12, 12, 32, 64, 64],[8, 4, 12, 8, 12, 12, 64],112⟩
theorem f64Checked : f64Data.fastValid f64 = true := by decide
theorem f64Never (m : Machine) (hm : compatible f64 m) : NeverHalts m := by
  exact f64Data.sound _ (f64Data.fastValid_sound _ f64Checked) m hm
theorem f64Bound (m : Machine) (hm : compatible f64 m) : WeightedBound 1000 m := weighted_never 1000 m (f64Never m hm)
#print axioms f64Bound

def f65 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 19, 13, 22, 1, 24, 12]
def f65Data : Data 2 := ⟨0,[0, 1, 0, 1],[128, 256, 8, 1024, 4096, 4096, 128, 256, 4, 1024, 9, 4096, 4096],[8, 4, 4, 8, 1, 9, 8, 4, 8, 8, 1, 1024, 4096],6192⟩
theorem f65Checked : f65Data.fastValid f65 = true := by decide
theorem f65Never (m : Machine) (hm : compatible f65 m) : NeverHalts m := by
  exact f65Data.sound _ (f65Data.fastValid_sound _ f65Checked) m hm
theorem f65Bound (m : Machine) (hm : compatible f65 m) : WeightedBound 1000 m := weighted_never 1000 m (f65Never m hm)
#print axioms f65Bound

def f66 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 19, 13, 22, 8, 24, 12]
def f66Data : Data 2 := ⟨0,[0, 1, 0, 1],[128, 256, 8, 1024, 4096, 4096, 128, 256, 4, 1024, 1032, 4096, 4096],[8, 4, 4, 8, 1032, 1032, 8, 4, 8, 8, 1032, 1024, 4096],6192⟩
theorem f66Checked : f66Data.fastValid f66 = true := by decide
theorem f66Never (m : Machine) (hm : compatible f66 m) : NeverHalts m := by
  exact f66Data.sound _ (f66Data.fastValid_sound _ f66Checked) m hm
theorem f66Bound (m : Machine) (hm : compatible f66 m) : WeightedBound 1000 m := weighted_never 1000 m (f66Never m hm)
#print axioms f66Bound

def f67 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 19, 13, 22, 11, 24, 12]
def f67Data : Data 2 := ⟨0,[0, 1, 0, 1],[128, 256, 8, 1024, 4096, 4096, 128, 256, 4, 1024, 264, 4096, 4096],[8, 4, 4, 8, 256, 264, 8, 4, 8, 8, 256, 1024, 4096],6192⟩
theorem f67Checked : f67Data.fastValid f67 = true := by decide
theorem f67Never (m : Machine) (hm : compatible f67 m) : NeverHalts m := by
  exact f67Data.sound _ (f67Data.fastValid_sound _ f67Checked) m hm
theorem f67Bound (m : Machine) (hm : compatible f67 m) : WeightedBound 1000 m := weighted_never 1000 m (f67Never m hm)
#print axioms f67Bound

def f68 : PartialMachine := fromCodes [7, 13, 11, 9, 6, 2, 19, 13, 22, 13, 24, 12]
def f68Data : Data 2 := ⟨0,[0, 1, 0, 1],[128, 256, 8, 1024, 4096, 4096, 128, 256, 4, 1024, 8, 4096, 4096],[8, 4, 4, 8, 8, 8, 8, 4, 8, 8, 8, 1024, 4096],6192⟩
theorem f68Checked : f68Data.fastValid f68 = true := by decide
theorem f68Never (m : Machine) (hm : compatible f68 m) : NeverHalts m := by
  exact f68Data.sound _ (f68Data.fastValid_sound _ f68Checked) m hm
theorem f68Bound (m : Machine) (hm : compatible f68 m) : WeightedBound 1000 m := weighted_never 1000 m (f68Never m hm)
#print axioms f68Bound

abbrev f45 := BB6.Agent35Raw17Hard45.table
theorem f45Bound (m : Machine) (hm : compatible f45 m) : WeightedBound 1000 m :=
  weighted_never 1000 m (BB6.Agent35Raw17Hard45.never m hm)
#print axioms f45Bound
end BB6.Agent35Raw17FAR
