import Raw44Multi601PackedZeroBase
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Multi601Packed
open BB6Coverage Agent31Pump Auto Multi

def zeroOp272 : MAction := .steps 61
theorem zeroH272 : zeroOp272.exec table zeroZ272 = some zeroZ273 := by decide +kernel
theorem zeroR272 (e : Nat → Nat) : run0 table (clock 0 0 0 0 61 e) (zeroZ272.eval e) = some (zeroZ273.eval e) := by
  simpa only [zeroOp272,MAction.cost,clock,Nat.zero_mul,Nat.zero_add,Nat.add_zero] using MAction.sound table zeroOp272 zeroH272 e

theorem zeroPart272 (e : Nat → Nat) : run0 table (clock 0 0 0 0 61 e) (zeroZ272.eval e) = some (zeroZ273.eval e) :=
  (zeroR272 e)

end BB6Coverage.Agent16.Raw44Multi601Packed
