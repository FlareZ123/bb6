import Run0LastHole
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6Generated.Raw133E0RE1RFFinite1
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay
def sourceTable : PartialMachine
  | (0,false) => some (some ⟨true,true,1⟩)
  | (1,false) => some (some ⟨true,true,2⟩)
  | (1,true) => some (some ⟨false,false,5⟩)
  | (2,false) => some (some ⟨false,true,3⟩)
  | (2,true) => some (some ⟨false,false,3⟩)
  | (3,false) => some (some ⟨true,false,4⟩)
  | (3,true) => some (some ⟨false,true,0⟩)
  | (4,false) => some (some ⟨false,true,4⟩)
  | (4,true) => some (some ⟨true,true,5⟩)
  | (5,false) => some (some ⟨true,false,1⟩)
  | (5,true) => some (some ⟨false,false,5⟩)
  | _ => none
private def c0 : Z0 := ⟨0,[],[]⟩
private def c1 : Z0 := ⟨5,[false,true,true,false,true,true,false,true,false,true,true,false],[false,true,false,true,false,false,true,false,false,true,false,true]⟩
private def c2 : Z0 := ⟨2,[true,true,true,false,true,false,false,true,true,false],[true,false,false,true,false,false,true,false,false,true,false,false,false,false,true,false,false,true,false,true]⟩
private def c3 : Z0 := ⟨5,[true,false,true,false,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false,false,true,true,false,true,true,false,true,true,false,true,false,true,true,false],[false,true,false,false,true,false,true]⟩
private def c4 : Z0 := ⟨3,[true,true,true,false,true,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,false,true,false,true,true,false,true,false,false,true,true,false,true,false,true,true,false,true,true,false,true,true,false,true,false,true,true,false],[false,false,false]⟩
private def c5 : Z0 := ⟨1,[false,true,true,false,true,true,false,true,false,true,true,false],[true,false,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,false,true,false,false,false,false,true,false,true,false,false,true,false,false,true,false,true,false,true,false,false,true,false,false,true,false,true]⟩
private def c6 : Z0 := ⟨5,[true,false,true,false,false,true,true,false],[false,true,false,true,true,false,true,true,false,false,true,false,true,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,false,false,true,false,true,false,false,true,false,false,true,false,true,false,true,false,false,true,false,false,true,false,true]⟩
private def c7 : Z0 := ⟨3,[true,false,true,true,false,true,true,false,true,false,true,true,false,true,false,true,true,false,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false,true,true,false,true,false,true,false,true,false,true,true,false,true,true,false,true,true,false,true,false,true,true,false],[false,false,true,false,true]⟩
private def c8 : Z0 := ⟨1,[true,true,false],[true,false,false,true,false,false,false,false,true,false,true,true,false,false,true,false,true,false,true,false,true,false,false,true,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,true,true,false,true,false,false,true,false,false,true,false,true,false,true,false,false,true,false,false,true,false,true]⟩
private def c9 : Z0 := ⟨3,[true,true,true,false],[false,false,true,false,true,false,false,false,false,true,false,false,true,false,true,false,true,false,true,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false,true,true,false,true,false,false,true,false,false,true,false,true,false,true,false,false,true,false,false,true,false,true]⟩
private def c10 : Z0 := ⟨3,[true,false,true,true,false,true,false,false,true,true,false,true,true,false,true,true,false,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,true,false,true,true,false,true,true,false,true,false,true,true,false],[false,false,true,false,false,true,false,true,true,false,true,false,false,true,false,false,true,false,true,false,true,false,false,true,false,false,true,false,true]⟩
private def c11 : Z0 := ⟨3,[true,true,false,false,true,true,false,true,false,true,false,true,false,true,false,false,true,true,false,true,false,true,true,false,true,false,true,true,false,true,false,false,true,true,false,true,true,false,true,true,false,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,true,false,true,true,false,true,true,false,true,false,true,true,false],[false,false,false,false,false,true,false,false,true,false,true]⟩
private def c12 : Z0 := ⟨5,[false,true,false,true,true,false],[false,false,true,false,false,true,false,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,false,true,false,false,true,false,false,true,false,false,true,false,true,false,false,true,false,false,true,false,true,true,false,true,false,false,true,false,true,false,true,false,true,false,true,false,false,true,false,false,true,false,true,true,false,false,true,false,true,false,true,false,false,true,false,false,true,false,true]⟩
private def c13 : Z0 := ⟨0,[false,false,true,false,true,false,true,false,true,false,true,true,false,true,true,false,true,true,false,true,false,true,true,false],[false,true,false,true,false,false,true,false,false,true,false,true,true,false,false,true,false,false,true,false,true,false,false,true,false,false,true,false,true,true,false,true,false,false,true,false,true,false,true,false,true,false,true,false,false,true,false,false,true,false,true,true,false,false,true,false,true,false,true,false,false,true,false,false,true,false,true]⟩
private def c14 : Z0 := ⟨3,[true,true,false,false,true,true,false,true,true,false,true,true,false,true,false,true,true,false],[false,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,false,true,false,false,true,false,false,true,false,true,true,false,true,false,false,true,false,true,false,true,false,true,false,true,false,false,true,false,false,true,false,true,true,false,false,true,false,true,false,true,false,false,true,false,false,true,false,true]⟩
private def c15 : Z0 := ⟨5,[false,true,true,false,true,true,false,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,true,false,true,true,false,true,true,false,true,false,true,true,false],[false,false,true,false,true,false,true,false,false,true,false,false,true,false,false,false,false,true,false,false,false,false,true,false,true,false,true,false,true,false,true,false,false,true,false,false,true,false,true,true,false,false,true,false,true,false,true,false,false,true,false,false,true,false,true]⟩
private def c16 : Z0 := ⟨4,[false,true,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,true,false,true,true,false,true,true,false,true,false,true,true,false],[true,false,true,false,false,true,false,false,true,false,true,false,true,false,false,true,false,false,true,false,false,false,false,true,false,false,false,false,true,false,true,false,true,false,true,false,true,false,false,true,false,false,true,false,true,true,false,false,true,false,true,false,true,false,false,true,false,false,true,false,true]⟩
private def c17 : Z0 := ⟨0,[false,false],[false,false,true,false,false,true,false,false,false,false,true,false,true,true,false,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,false,true,false,true,false,false,true,false,false,true,false,false,false,false,true,false,false,false,false,true,false,true,false,true,false,true,false,true,false,false,true,false,false,true,false,true,true,false,false,true,false,true,false,true,false,false,true,false,false,true,false,true]⟩
private def c18 : Z0 := ⟨1,[true,false,true,true,false,true,false,false,true,true,false,true,false,true,false,true,false,false,true,true,false,true,true,false,true,true,false,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,true,false,true,true,false,true,true,false,true,false,true,true,false],[true,true,false,false,false,false,true,false,true,false,true,false,true,false,true,false,false,true,false,false,true,false,true,true,false,false,true,false,true,false,true,false,false,true,false,false,true,false,true]⟩
private def c19 : Z0 := ⟨0,[true,false,false,true,true,false,false,true,true,false,true,true,false,true,true,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false,true,true,false,true,false,true,false,true,false,false,true,true,false,true,true,false,true,true,false,true,false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,true,false,true,true,false,true,true,false,true,false,true,true,false],[false,false,true,false,true,false,true,false,false,true,false,false,true,false,true]⟩
private theorem step1 : run0 sourceTable 256 c0 = some c1 := rfl
private theorem step2 : run0 sourceTable 256 c1 = some c2 := rfl
private theorem reach2 : run0 sourceTable 512 ⟨0,[],[]⟩ = some c2 := join0 step1 step2
private theorem step3 : run0 sourceTable 256 c2 = some c3 := rfl
private theorem reach3 : run0 sourceTable 768 ⟨0,[],[]⟩ = some c3 := join0 reach2 step3
private theorem step4 : run0 sourceTable 256 c3 = some c4 := rfl
private theorem reach4 : run0 sourceTable 1024 ⟨0,[],[]⟩ = some c4 := join0 reach3 step4
private theorem step5 : run0 sourceTable 256 c4 = some c5 := rfl
private theorem reach5 : run0 sourceTable 1280 ⟨0,[],[]⟩ = some c5 := join0 reach4 step5
private theorem step6 : run0 sourceTable 256 c5 = some c6 := rfl
private theorem reach6 : run0 sourceTable 1536 ⟨0,[],[]⟩ = some c6 := join0 reach5 step6
private theorem step7 : run0 sourceTable 256 c6 = some c7 := rfl
private theorem reach7 : run0 sourceTable 1792 ⟨0,[],[]⟩ = some c7 := join0 reach6 step7
private theorem step8 : run0 sourceTable 256 c7 = some c8 := rfl
private theorem reach8 : run0 sourceTable 2048 ⟨0,[],[]⟩ = some c8 := join0 reach7 step8
private theorem step9 : run0 sourceTable 256 c8 = some c9 := rfl
private theorem reach9 : run0 sourceTable 2304 ⟨0,[],[]⟩ = some c9 := join0 reach8 step9
private theorem step10 : run0 sourceTable 256 c9 = some c10 := rfl
private theorem reach10 : run0 sourceTable 2560 ⟨0,[],[]⟩ = some c10 := join0 reach9 step10
private theorem step11 : run0 sourceTable 256 c10 = some c11 := rfl
private theorem reach11 : run0 sourceTable 2816 ⟨0,[],[]⟩ = some c11 := join0 reach10 step11
private theorem step12 : run0 sourceTable 256 c11 = some c12 := rfl
private theorem reach12 : run0 sourceTable 3072 ⟨0,[],[]⟩ = some c12 := join0 reach11 step12
private theorem step13 : run0 sourceTable 256 c12 = some c13 := rfl
private theorem reach13 : run0 sourceTable 3328 ⟨0,[],[]⟩ = some c13 := join0 reach12 step13
private theorem step14 : run0 sourceTable 256 c13 = some c14 := rfl
private theorem reach14 : run0 sourceTable 3584 ⟨0,[],[]⟩ = some c14 := join0 reach13 step14
private theorem step15 : run0 sourceTable 256 c14 = some c15 := rfl
private theorem reach15 : run0 sourceTable 3840 ⟨0,[],[]⟩ = some c15 := join0 reach14 step15
private theorem step16 : run0 sourceTable 256 c15 = some c16 := rfl
private theorem reach16 : run0 sourceTable 4096 ⟨0,[],[]⟩ = some c16 := join0 reach15 step16
private theorem step17 : run0 sourceTable 256 c16 = some c17 := rfl
private theorem reach17 : run0 sourceTable 4352 ⟨0,[],[]⟩ = some c17 := join0 reach16 step17
private theorem step18 : run0 sourceTable 256 c17 = some c18 := rfl
private theorem reach18 : run0 sourceTable 4608 ⟨0,[],[]⟩ = some c18 := join0 reach17 step18
private theorem step19 : run0 sourceTable 152 c18 = some c19 := rfl
private theorem reach19 : run0 sourceTable 4760 ⟨0,[],[]⟩ = some c19 := join0 reach18 step19
theorem reached : run0 sourceTable 4760 ⟨0,[],[]⟩ = some c19 := reach19
private theorem rest (s : Slot) (hs : s ≠ (c19.q,c19.l.headD false)) : ∃ mv, sourceTable s = some (some mv) := by
  rcases s with ⟨q,b⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases b
  all_goals first | exact False.elim (hs rfl) | exact ⟨_,rfl⟩
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 5000 m :=
  BB6.Agent7Run0LastHole.bound sourceTable 4760 5000 c19 reached (by decide) rest (by decide) m hm
#print axioms reached
#print axioms safe
end BB6Generated.Raw133E0RE1RFFinite1
