import Scan462463
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent35.Scan462463
open BB6Coverage Agent31Pump ScanInvariant

def d : DFA := ⟨#[(0,0),(0,57),(0,0),(0,11),(13,14),(15,16),(17,14),(0,18),(19,0),(0,2),(20,0),(0,7),(21,22),(8,0),(0,9),(23,0),(0,24),(25,26),(0,14),(27,28),(29,0),(30,9),(0,31),(32,0),(0,33),(34,0),(0,35),(36,11),(0,37),(3,0),(38,0),(0,39),(20,26),(40,41),(42,0),(0,4),(43,0),(0,44),(15,45),(32,0),(46,9),(0,47),(0,48),(49,14),(50,11),(0,51),(5,0),(0,52),(0,53),(54,55),(56,0),(0,73),(17,14),(0,96),(59,0),(0,60),(5,14),(0,61),(0,6),(10,0),(0,12),(0,64),(46,0),(0,58),(65,18),(66,0),(67,0),(68,74),(69,0),(70,0),(71,0),(72,0),(18,0),(62,63),(0,75),(0,76),(77,92),(78,0),(79,0),(80,86),(81,0),(82,0),(0,83),(0,84),(0,85),(13,0),(0,87),(0,88),(62,89),(0,90),(0,91),(17,0),(0,93),(0,94),(95,0),(25,0),(0,14)], #[false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true]⟩
def rows : List Row := [⟨1,0,⟨3,67⟩⟩,⟨57,2,⟨3,67⟩⟩,⟨61,5,⟨3,67⟩⟩,⟨64,6,⟨3,67⟩⟩,⟨65,7,⟨3,67⟩⟩,⟨18,2,⟨0,67⟩⟩,⟨66,8,⟨3,67⟩⟩,⟨14,5,⟨0,67⟩⟩,⟨67,0,⟨0,76⟩⟩,⟨9,6,⟨0,67⟩⟩,⟨68,1,⟨0,76⟩⟩,⟨74,2,⟨0,76⟩⟩,⟨2,2,⟨0,70⟩⟩,⟨69,3,⟨0,94⟩⟩,⟨75,5,⟨0,76⟩⟩,⟨70,3,⟨0,95⟩⟩,⟨76,6,⟨0,76⟩⟩,⟨71,3,⟨0,25⟩⟩,⟨77,7,⟨0,76⟩⟩,⟨92,2,⟨0,79⟩⟩,⟨72,3,⟨0,34⟩⟩,⟨78,8,⟨0,76⟩⟩,⟨93,5,⟨0,79⟩⟩,⟨18,3,⟨0,42⟩⟩,⟨79,0,⟨0,88⟩⟩,⟨94,6,⟨0,79⟩⟩,⟨14,3,⟨0,48⟩⟩,⟨80,1,⟨0,88⟩⟩,⟨86,2,⟨0,88⟩⟩,⟨95,7,⟨0,79⟩⟩,⟨9,3,⟨0,53⟩⟩,⟨81,3,⟨0,91⟩⟩,⟨87,5,⟨0,88⟩⟩,⟨25,8,⟨0,79⟩⟩,⟨2,3,⟨0,96⟩⟩,⟨82,3,⟨0,17⟩⟩,⟨88,6,⟨0,88⟩⟩,⟨34,0,⟨0,85⟩⟩,⟨83,3,⟨0,26⟩⟩,⟨62,7,⟨0,88⟩⟩,⟨89,2,⟨0,5⟩⟩,⟨42,1,⟨0,85⟩⟩,⟨84,3,⟨0,35⟩⟩,⟨46,8,⟨0,88⟩⟩,⟨90,5,⟨0,5⟩⟩,⟨48,2,⟨0,13⟩⟩,⟨85,3,⟨0,4⟩⟩,⟨5,0,⟨0,33⟩⟩,⟨91,6,⟨0,5⟩⟩,⟨53,5,⟨0,13⟩⟩,⟨13,3,⟨0,13⟩⟩,⟨15,1,⟨0,33⟩⟩,⟨16,2,⟨0,33⟩⟩,⟨17,7,⟨0,5⟩⟩,⟨96,6,⟨0,13⟩⟩,⟨8,3,⟨0,8⟩⟩,⟨23,3,⟨0,52⟩⟩,⟨24,5,⟨0,33⟩⟩,⟨25,8,⟨0,5⟩⟩,⟨26,9,⟨0,5⟩⟩,⟨14,2,⟨0,27⟩⟩,⟨19,3,⟨0,19⟩⟩,⟨32,3,⟨0,17⟩⟩,⟨33,6,⟨0,33⟩⟩,⟨34,0,⟨0,4⟩⟩,⟨35,10,⟨0,5⟩⟩,⟨9,5,⟨0,27⟩⟩,⟨27,3,⟨0,27⟩⟩,⟨28,3,⟨0,28⟩⟩,⟨20,3,⟨0,25⟩⟩,⟨26,3,⟨0,26⟩⟩,⟨40,7,⟨0,33⟩⟩,⟨41,2,⟨0,5⟩⟩,⟨42,1,⟨0,4⟩⟩,⟨4,2,⟨0,4⟩⟩,⟨2,6,⟨0,27⟩⟩,⟨36,3,⟨0,36⟩⟩,⟨11,3,⟨0,11⟩⟩,⟨37,3,⟨0,37⟩⟩,⟨29,3,⟨0,34⟩⟩,⟨35,3,⟨0,35⟩⟩,⟨46,8,⟨0,33⟩⟩,⟨9,9,⟨0,33⟩⟩,⟨47,5,⟨0,5⟩⟩,⟨13,4,⟨0,4⟩⟩,⟨14,5,⟨0,4⟩⟩,⟨43,3,⟨0,43⟩⟩,⟨7,3,⟨0,7⟩⟩,⟨44,3,⟨0,44⟩⟩,⟨3,3,⟨0,42⟩⟩,⟨4,3,⟨0,4⟩⟩,⟨2,10,⟨0,33⟩⟩,⟨52,6,⟨0,5⟩⟩,⟨8,0,⟨0,19⟩⟩,⟨9,6,⟨0,4⟩⟩,⟨49,3,⟨0,49⟩⟩,⟨14,3,⟨0,14⟩⟩,⟨18,3,⟨0,18⟩⟩,⟨50,3,⟨0,50⟩⟩,⟨11,3,⟨0,48⟩⟩,⟨14,2,⟨0,32⟩⟩,⟨19,1,⟨0,19⟩⟩,⟨2,2,⟨0,19⟩⟩,⟨54,3,⟨0,54⟩⟩,⟨55,3,⟨0,55⟩⟩,⟨9,3,⟨0,9⟩⟩,⟨56,3,⟨0,56⟩⟩,⟨7,3,⟨0,53⟩⟩,⟨9,5,⟨0,32⟩⟩,⟨27,3,⟨0,44⟩⟩,⟨28,2,⟨0,27⟩⟩,⟨59,3,⟨0,59⟩⟩,⟨60,3,⟨0,60⟩⟩,⟨2,3,⟨0,2⟩⟩,⟨5,3,⟨0,5⟩⟩,⟨18,3,⟨0,96⟩⟩,⟨2,6,⟨0,32⟩⟩,⟨36,3,⟨0,50⟩⟩,⟨37,5,⟨0,27⟩⟩,⟨10,3,⟨0,10⟩⟩,⟨12,3,⟨0,12⟩⟩,⟨15,3,⟨0,15⟩⟩,⟨16,3,⟨0,16⟩⟩,⟨43,3,⟨0,56⟩⟩,⟨44,6,⟨0,27⟩⟩,⟨20,3,⟨0,20⟩⟩,⟨21,3,⟨0,21⟩⟩,⟨22,3,⟨0,22⟩⟩,⟨23,3,⟨0,23⟩⟩,⟨24,3,⟨0,24⟩⟩,⟨49,3,⟨0,5⟩⟩,⟨50,7,⟨0,27⟩⟩,⟨11,2,⟨0,49⟩⟩,⟨29,3,⟨0,29⟩⟩,⟨30,3,⟨0,30⟩⟩,⟨31,3,⟨0,31⟩⟩,⟨32,3,⟨0,32⟩⟩,⟨33,3,⟨0,33⟩⟩,⟨54,3,⟨0,15⟩⟩,⟨55,3,⟨0,16⟩⟩,⟨56,8,⟨0,27⟩⟩,⟨7,5,⟨0,49⟩⟩,⟨3,3,⟨0,3⟩⟩,⟨38,3,⟨0,38⟩⟩,⟨39,3,⟨0,39⟩⟩,⟨40,3,⟨0,40⟩⟩,⟨41,3,⟨0,41⟩⟩,⟨59,3,⟨0,23⟩⟩,⟨60,3,⟨0,24⟩⟩,⟨5,0,⟨0,12⟩⟩,⟨14,3,⟨0,21⟩⟩,⟨18,6,⟨0,49⟩⟩,⟨45,3,⟨0,45⟩⟩,⟨46,3,⟨0,46⟩⟩,⟨47,3,⟨0,47⟩⟩,⟨10,3,⟨0,32⟩⟩,⟨12,3,⟨0,33⟩⟩,⟨15,1,⟨0,12⟩⟩,⟨16,2,⟨0,12⟩⟩,⟨14,2,⟨0,10⟩⟩,⟨51,3,⟨0,51⟩⟩,⟨52,3,⟨0,52⟩⟩,⟨21,3,⟨0,40⟩⟩,⟨22,3,⟨0,41⟩⟩,⟨23,3,⟨0,39⟩⟩,⟨24,5,⟨0,12⟩⟩,⟨9,5,⟨0,10⟩⟩,⟨73,3,⟨0,73⟩⟩,⟨17,3,⟨0,17⟩⟩,⟨30,3,⟨0,46⟩⟩,⟨31,3,⟨0,47⟩⟩,⟨33,6,⟨0,12⟩⟩,⟨2,6,⟨0,10⟩⟩,⟨62,3,⟨0,62⟩⟩,⟨63,3,⟨0,63⟩⟩,⟨25,3,⟨0,25⟩⟩,⟨38,3,⟨0,5⟩⟩,⟨39,3,⟨0,52⟩⟩,⟨40,7,⟨0,12⟩⟩,⟨41,2,⟨0,38⟩⟩,⟨58,3,⟨0,58⟩⟩,⟨34,3,⟨0,34⟩⟩,⟨45,3,⟨0,16⟩⟩,⟨46,8,⟨0,12⟩⟩,⟨9,9,⟨0,12⟩⟩,⟨47,5,⟨0,38⟩⟩,⟨6,3,⟨0,6⟩⟩,⟨42,3,⟨0,42⟩⟩,⟨51,3,⟨0,24⟩⟩,⟨5,0,⟨0,73⟩⟩,⟨2,10,⟨0,12⟩⟩,⟨52,6,⟨0,38⟩⟩,⟨48,3,⟨0,48⟩⟩,⟨73,3,⟨0,33⟩⟩,⟨15,1,⟨0,73⟩⟩,⟨16,2,⟨0,73⟩⟩,⟨17,7,⟨0,38⟩⟩,⟨53,3,⟨0,53⟩⟩,⟨62,3,⟨0,40⟩⟩,⟨63,3,⟨0,41⟩⟩,⟨23,3,⟨0,6⟩⟩,⟨24,5,⟨0,73⟩⟩,⟨25,8,⟨0,38⟩⟩,⟨26,9,⟨0,38⟩⟩,⟨96,3,⟨0,96⟩⟩,⟨58,3,⟨0,47⟩⟩,⟨33,6,⟨0,73⟩⟩,⟨35,10,⟨0,38⟩⟩,⟨6,3,⟨0,52⟩⟩,⟨40,7,⟨0,73⟩⟩,⟨46,8,⟨0,73⟩⟩,⟨9,9,⟨0,73⟩⟩,⟨2,10,⟨0,73⟩⟩]
def init : Row := ⟨1,0,⟨3,67⟩⟩
theorem checked : rows.all (rowOK d tick finish rows) = true := by decide +kernel

def stage (w : Bits) : Z0 := ⟨1,[z,o,o,o,o,o,o,z,o,o,o],w⟩
def good (c : Z0) : Prop := ∃ w, c=stage w ∧ d.ok (d.run 1 w)=true

theorem back (variant : Bool) (R : Bits) :
    run0 (table variant) 14 ⟨1,[o,o,o,o,o,o,z,o,o,o],R⟩ = some ⟨1,[],[z,z,z,o,o,o,z,z,z,z]++R⟩ := by
  cases variant <;> rfl

theorem short (variant : Bool) (R : Bits) :
    run0 (table variant) (if variant then 36 else 34) ⟨1,[],[z,z,z,o,o,o,z,z,z,z,z,z,z]++R⟩ =
    some ⟨1,[],[z,z,z,o,o,o,z,z,z,o,o,o,z,z,z]++R⟩ := by
  cases variant <;> rfl

theorem prep (variant : Bool) (R : Bits) :
    run0 (table variant) (if variant then 21 else 19) ⟨1,[],[z,z,z,o,o,o,z,z,z,o,o,o]++R⟩ =
    some (stage ([o,o,o]++R)) := by
  cases variant <;> rfl

theorem closed (variant : Bool) (c : Z0) (hc : good c) :
    ∃ k t, 0 < k ∧ good t ∧ run0 (table variant) k c = some t := by
  obtain ⟨w,rfl,hw⟩ := hc
  obtain ⟨v,out,hs,he,hskip,hacc⟩ := invariant d tick finish rows (sem variant)
    (tick_sound variant) (finish_sound variant) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    checked init (by decide +kernel) w hw
  have he' : emit d ⟨3,d.run 1 [o,o,o,z,z,z]⟩ v = some out := he
  obtain ⟨tail,rfl,hq⟩ := emit_three d (d.run 1 [o,o,o,z,z,z]) v out he' hskip
  have hg : d.ok (d.run 1 ([o,o,o,z,z,z]++tail)) = true := by
    rw [DFA.run_append,← hq]; exact hacc
  obtain ⟨n,hn⟩ := hs [o,o,o,o,o,o,z,o,o,o]
  have hback := back variant ([z,z,z]++tail)
  have hshort := short variant tail
  have hprep := prep variant ([z,z,z]++tail)
  have h := join0 (join0 (join0 hn hback) hshort) hprep
  refine ⟨n+14+(if variant then 36 else 34)+(if variant then 21 else 19),stage ([o,o,o,z,z,z]++tail),?_,⟨_,rfl,hg⟩,h⟩
  cases variant <;> omega

theorem first (variant : Bool) : run0 (table variant) (if variant then 143 else 137) ⟨0,[],[]⟩ =
    some (stage [o,o,o,o,o,o,o]) := by cases variant <;> decide +kernel

theorem never (variant : Bool) (m : Machine) (hm : compatible (table variant) m) : NeverHalts m :=
  never_of_invariant (table variant) good (if variant then 143 else 137) (stage [o,o,o,o,o,o,o])
    (first variant) ⟨_,rfl,by decide +kernel⟩ (closed variant) m hm
#print axioms checked
#print axioms never
end BB6Coverage.Agent35.Scan462463
