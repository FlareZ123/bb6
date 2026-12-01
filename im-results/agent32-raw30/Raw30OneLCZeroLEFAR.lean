import FastFAR
import Agent46CanonicalCut
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent32Raw30OneLCZeroLEFAR
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
open BB6Coverage.FAR
def table : PartialMachine := FAR.fromCodes [7,15,11,23,13,10,6,16,1,18,24,3]
def cert : Data 5 := ⟨0,[0,1,0,2,3,4,0,1,3,3],[128,256,8,16908288,1,1073741824,8192,16384,8,4096,1,1073741824,33554432,67108864,2097152,16777216,262144,1073741824,128,256,8,2097344,1,1073741824,524288,1048576,2097152,262144,262144,1073741824,1073741824],[512,2048,128,128,512,64,32768,131072,131072,4096,4096,4096,134217728,536870912,16777216,33554432,134217728,16777216,512,2048,128,128,512,64,2097152,8388608,2097152,262144,262144,262144,1073741824],1671076654⟩
theorem checked : cert.fastValid table = true := by decide
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  cert.sound table (cert.fastValid_sound table checked) m hm
#print axioms never
end BB6.Agent32Raw30OneLCZeroLEFAR
