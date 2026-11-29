import I5D3Thirteen
import DRegularFast

set_option maxRecDepth 180000
set_option maxHeartbeats 0

namespace BB6.Agent35I5FourteenProbe

open DRegular

/-- Find the first failed DRegular step inside a block already known to fail.
    This is an executable locator only; the eventual source proof must use
    DRegularFast.fastRun_correct and DRegularSourceShift. -/
def locateExit : Nat → Nat → Nat → DRegular.L → Nat
  | 0, lo, _hi, _s => lo
  | fuel+1, lo, hi, s =>
      if lo < hi then
        let mid := (lo+hi)/2
        if (BB6.DRegularFast.fastRun mid s).isSome then
          locateExit fuel (mid+1) hi s
        else
          locateExit fuel lo mid s
      else lo

/-- Scan 512-step source-model blocks from the q=7 re-entry. The first
    non-regular block is refined to its exact first failed step. This probe
    emits model data only and makes no halting/nonhalting claim. -/
def scanBlocks : Nat → Nat → DRegular.L → Option (Nat × DRegular.L)
  | 0, _offset, _s => none
  | fuel+1, offset, s =>
      match BB6.DRegularFast.fastRun 512 s with
      | some t => scanBlocks fuel (offset+512) t
      | none =>
          let stop := locateExit 10 1 512 s
          match BB6.DRegularFast.fastRun (stop-1) s with
          | some last => some (offset+stop,last)
          | none => some (offset,s)

/-- Search at most 119296 further DRegular transitions after the thirteenth
    source re-entry. The reported state is the last regular section before
    the next exceptional packet. -/
def report : Option (Nat × Nat × Nat × Nat × Nat) :=
  match scanBlocks 233 0 BB6.Agent35I5Thirteen.s13 with
  | none => none
  | some (n,s) => some (n,s.a,s.q,s.b,s.a%243)

#eval report

end BB6.Agent35I5FourteenProbe
