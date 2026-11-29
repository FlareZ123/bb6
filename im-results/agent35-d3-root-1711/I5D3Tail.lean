import I5D3Thirteen
import Lean.Elab.Tactic.Omega

set_option maxRecDepth 180000
set_option maxHeartbeats 0

namespace BB6.Agent35I5Tail
open CryptidBoundary BB6.BoundaryPadding BB6.Agent19.Physical
open BB6.Agent35I5Continuation BB6.Agent35I5Thirteen

/-- Reusable composition of a regular run and an authenticated exceptional return. -/
theorem extend (s e t : DRegular.L) (n : Nat)
    (hc : DRegular.Canon s) (hr : BB6.DRegularFast.fastRun n s = some e)
    (hE : ∃ cost, ObsEq (run cost (DRegularSource.sourceSection e))
      (DRegularSource.sourceSection t))
    (hS : ∃ elapsed, BB6.Agent35I5Eleven.sourceElapsedEleven ≤ elapsed ∧
      ObsEq (run elapsed (sourceUnary 5)) (DRegularSource.sourceSection s)) :
    ∃ elapsed, BB6.Agent35I5Eleven.sourceElapsedEleven ≤ elapsed ∧
      ObsEq (run elapsed (sourceUnary 5)) (DRegularSource.sourceSection t) := by
  obtain ⟨elapsed,hbound,hroot⟩ := hS
  obtain ⟨cost,he⟩ := hE
  have hR := regular_source n s e hc hr
  have h1 := source_chain elapsed (DRegular.accumulated n s)
    (sourceUnary 5) (DRegularSource.sourceSection s)
    (DRegularSource.sourceSection e) hroot hR
  have h2 := source_chain (elapsed+DRegular.accumulated n s) cost
    (sourceUnary 5) (DRegularSource.sourceSection e)
    (DRegularSource.sourceSection t) h1 he
  exact ⟨elapsed+DRegular.accumulated n s+cost,by omega,h2⟩

/-- Corrected next stretch: 8849 regular events, not 118794. -/
def raw14 := BB6.DRegularFast.fastRun 8849 s13
def t14 := ((raw14.getD (⟨0,0,0⟩ : DRegular.L)).a-4)/9
def e14 : DRegular.L := ⟨9*t14+4,6,1⟩
def s14 : DRegular.L := ⟨64*t14+29,1,5⟩
theorem raw14_data : raw14 = some e14 := by decide
theorem root_fourteen_source :
    ∃ elapsed, BB6.Agent35I5Eleven.sourceElapsedEleven ≤ elapsed ∧
      ObsEq (run elapsed (sourceUnary 5)) (DRegularSource.sourceSection s14) := by
  have hc : DRegular.Canon s13 := by
    constructor
    · simp [s13,BB6.Agent35DAllQK208.outTwo] <;> omega
    · simp [s13,BB6.Agent35DAllQK208.outTwo]
  have he := BB6.Agent25BGeneral.exceptional_EB_general t14 4
  exact extend s13 e14 s14 8849 hc raw14_data
    ⟨_,by simpa only [e14,s14] using he⟩ root_thirteen_source

def raw15 := BB6.DRegularFast.fastRun 2014 s14
def t15 := ((raw15.getD (⟨0,0,0⟩ : DRegular.L)).a-10)/9
def e15 : DRegular.L := ⟨9*t15+10,5,1⟩
def s15 := q5EAOut t15
theorem raw15_data : raw15 = some e15 := by decide
theorem root_fifteen_source :
    ∃ elapsed, BB6.Agent35I5Eleven.sourceElapsedEleven ≤ elapsed ∧
      ObsEq (run elapsed (sourceUnary 5)) (DRegularSource.sourceSection s15) := by
  have hc : DRegular.Canon s14 := by
    constructor
    · simp [s14] <;> omega
    · simp [s14]
  exact extend s14 e15 s15 2014 hc raw15_data
    ⟨q5EACost t15,q5EA_rejoin t15⟩ root_fourteen_source

#print axioms raw14_data
#print axioms root_fourteen_source
#print axioms raw15_data
#print axioms root_fifteen_source
end BB6.Agent35I5Tail
