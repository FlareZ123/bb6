import HierBlock
import PumpWitness

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent50F344Finite
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent7F344Controller BB6.Agent50HierBlock

def pumpA : Local := ⟨1,153,838501479656780302659670975344010532633151001⟩
def pumpB : Local := ⟨1,1693,32336808582534575471827010358039665804298896096152043900324851520946877095931543394056714698918814209226536575473486875184813368804762451749155880213198912200542363629797272272805628478188071824513771380387803831177765670684677313196165043388547736686402884911109917021832190376931280385729250443896166578537728674071487063424688385400541622105712710071688156393705363652146791343077345474661878174353276542216197497574541315525509135565066406747989754024021402874995718920343874137933354482338732314921932901⟩
def pumpSummary : Summary := ⟨pumpA,pumpB,pumpPeriod⟩

theorem pumpA_left : ((word 2048 pumpA.w).take 153).reverse = pumpWindow := by decide
theorem pumpA_right : (word 2048 pumpA.w).drop 153 = List.replicate 1895 false := by decide
theorem pumpB_left : ((word 2048 pumpB.w).take 1693).reverse = pumpWindow++pumpWord := by decide
theorem pumpB_right : (word 2048 pumpB.w).drop 1693 = List.replicate 355 false := by decide

theorem pumpA_cfg (L : List Bool) : cfg 2048 pumpA L [] = ⟨1,pumpWindow++L,List.replicate 1895 false⟩ := by
  unfold cfg loc
  rw [BB6.Agent50HierBlock.word_length 2048 pumpA.w]
  rw [if_pos (by decide : pumpA.h≤2048)]
  change (⟨1,((word 2048 pumpA.w).take 153).reverse++L,(word 2048 pumpA.w).drop 153++[]⟩ : Z0) = _
  rw [pumpA_left,pumpA_right,List.append_nil]

theorem pumpB_cfg (L : List Bool) : cfg 2048 pumpB L [] = ⟨1,(pumpWindow++pumpWord)++L,List.replicate 355 false⟩ := by
  unfold cfg loc
  rw [BB6.Agent50HierBlock.word_length 2048 pumpB.w]
  rw [if_pos (by decide : pumpB.h≤2048)]
  change (⟨1,((word 2048 pumpB.w).take 1693).reverse++L,(word 2048 pumpB.w).drop 1693++[]⟩ : Z0) = _
  rw [pumpB_left,pumpB_right,List.append_nil]

theorem padded_period_of_summary (h : Good table 2048 pumpSummary) (L : List Bool) :
    run0 table pumpPeriod ⟨1,pumpWindow++L,List.replicate 1895 false⟩ =
      some ⟨1,(pumpWindow++pumpWord)++L,List.replicate 355 false⟩ := by
  have g := h L []
  change run0 table pumpPeriod (cfg 2048 pumpA L []) = some (cfg 2048 pumpB L []) at g
  rwa [pumpA_cfg,pumpB_cfg] at g

#print axioms padded_period_of_summary
end BB6.Agent50F344Finite
