import FastFAR
import Agent46CanonicalCut
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent32Raw30OneLCZeroRAFAR
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
open BB6Coverage.FAR
-- Exact original literal: 1RB1RD1RC0LE0RD1LC1LB0RA0LB1LF1LE---
def table : PartialMachine := FAR.fromCodes [7,15,11,16,13,10,6,1,4,22,18,24]
def cert : Data 3 := ⟨0,[0,1,2,0,0,1],[2308,260,260,128,2,1024,2048,4,262,2,8192,16,256,276,260,128,2,1024,262144],[65552,16,256,278,2048,262144,2324,65536,4,2,32,262144,16,16,256,16,2048,262144,262144],262144⟩
theorem checked : cert.fastValid (reflectPartial table) = true := by decide
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  reflectNever m (cert.sound (reflectPartial table) (cert.fastValid_sound (reflectPartial table) checked) (reflectTable m) (reflectCompatible table m hm))
#print axioms never
end BB6.Agent32Raw30OneLCZeroRAFAR
