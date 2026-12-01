import FastFAR
import Agent46CanonicalCut
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent32Raw30OneLCOneRAFAR
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
open BB6Coverage.FAR
namespace F0
def table : PartialMachine := FAR.fromCodes [7,19,11,8,13,10,6,3,15,21,24,12]
def cert : Data 5 := ⟨0,[0,1,0,2,3,4,0,1,4,1],[128,256,8,8454144,512,1073741824,8192,16384,8,1082196032,32768,1073741824,33554432,67108864,2097152,134217728,134217728,1073741824,128,256,8,64,512,1073741824,128,256,134217728,65600,512,1073741824,1073741824],[1024,8454144,64,64,32,1082196032,65536,8192,65536,4096,32,65536,268435456,134217728,8388608,16777216,8388608,268435456,1024,64,64,64,32,64,1024,1073807424,64,64,536870912,8455168,1073741824],1926896446⟩
theorem checked : cert.fastValid table = true := by decide
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  cert.sound table (cert.fastValid_sound table checked) m hm
#print axioms never
end F0

namespace F1
def table : PartialMachine := FAR.fromCodes [7,19,11,24,13,10,6,3,3,23,22,8]
def cert : Data 4 := ⟨0,[0,1,0,2,0,3,0,2],[128,256,8,8454144,64,25231360,8192,16384,8,16777216,4096,8454144,524288,1048576,8,16777216,262144,25165824,8192,16384,8,16777216,4096,65536,16777216],[1024,16777216,64,64,2048,8454144,65536,16777216,65536,4096,131072,8192,4194304,16777216,8388608,262144,8388608,262144,65536,16777216,65536,4096,131072,65536,16777216],19038752⟩
theorem checked : cert.fastValid table = true := by decide
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  cert.sound table (cert.fastValid_sound table checked) m hm
#print axioms never
end F1
end BB6.Agent32Raw30OneLCOneRAFAR
