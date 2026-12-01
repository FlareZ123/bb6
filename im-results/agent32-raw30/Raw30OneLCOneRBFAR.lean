import FastFAR
import Agent46CanonicalCut
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent32Raw30OneLCOneRBFAR
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
open BB6Coverage.FAR
def table : PartialMachine := FAR.fromCodes [7,22,11,19,13,10,6,7,23,3,24,8]
def cert : Data 5 := ⟨0,[0,1,0,2,3,4,0,1,0,1],[128,256,8,16842752,2048,1073741824,8192,16384,8,4096,131072,1073741824,33554432,67108864,2097152,16777216,536870912,1073741824,128,256,8,128,2048,1073741824,128,256,8,64,2048,1073741824,1073741824],[1073741824,1024,128,128,64,16842752,16842880,65536,65536,8192,4096,16384,16777216,268435456,16777216,33554432,16777216,536870912,1073741824,1024,128,128,64,128,128,1024,128,128,64,128,1073741824],2128297854⟩
theorem checked : cert.fastValid table = true := by decide
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  cert.sound table (cert.fastValid_sound table checked) m hm
#print axioms never
end BB6.Agent32Raw30OneLCOneRBFAR
