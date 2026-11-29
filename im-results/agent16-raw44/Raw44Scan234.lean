import ScanRules
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Scan234
open BB6Coverage Agent31Pump BB6Coverage.Agent35.ScanInvariant BB6Coverage.Agent35.ScanRules

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,3⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,true => some (some ⟨true,true,5⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | 5,true => some (some ⟨false,false,0⟩)
  | _,_ => none
theorem rule111 (w out : Bits) (h : Scan table ([o,o]++w) out) : Scan table ([o,o,o]++w) ([z]++out) :=
  recRule table [o,o,o] [o,o] [o] [z] 7 1 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule11000 (w out : Bits) (h : Scan table ([]++w) out) : Scan table ([o,o,z,z,z]++w) ([z,o,o,o,z]++out) :=
  recRule table [o,o,z,z,z] [] [o,o,o,z,o] [z,o,o,o,z] 5 9 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule11011 (w out : Bits) (h : Scan table ([z,z,z,o]++w) out) : Scan table ([o,o,z,o,o]++w) ([z]++out) :=
  recRule table [o,o,z,o,o] [z,z,z,o] [o] [z] 9 1 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule00 (w : Bits) : Scan table ([z,z]++w) ([o,o,o]++w) := by
  intro L; exact ⟨5,rfl⟩
theorem rule11010 (w out : Bits) (h : Scan table ([z,z,o,o]++w) out) : Scan table ([o,o,z,o,z]++w) ([z]++out) :=
  recRule table [o,o,z,o,z] [z,z,o,o] [o] [z] 9 1 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule11001 (w out : Bits) (h : Scan table ([z,z,z,z]++w) out) : Scan table ([o,o,z,z,o]++w) ([z]++out) :=
  recRule table [o,o,z,z,o] [z,z,z,z] [o] [z] 9 1 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule01 (w out : Bits) (h : Scan table ([o]++w) out) : Scan table ([z,o]++w) ([z]++out) :=
  recRule table [z,o] [o] [o] [z] 3 1 (by intro L R; rfl) (by intro L R; rfl) w out h
def buf : Nat → Bits
  | 0 => []
  | 2 => [z]
  | 3 => [o]
  | 4 => [o,o]
  | 5 => [o,o,z]
  | 6 => [o,o,z,z]
  | 7 => [o,o,z,o]
  | _ => []
def sem (s : Nat) (w v : Bits) : Prop := if s = 1 then v = w else Scan table (buf s++w) v
def tickCore : Tick := fun s b => match s,b with
  | 0,false => some (2,[])
  | 0,true => some (3,[])
  | 1,false => some (1,[z])
  | 1,true => some (1,[o])
  | 2,false => some (1,[o,o,o])
  | 2,true => some (3,[z])
  | 3,true => some (4,[])
  | 4,false => some (5,[])
  | 4,true => some (4,[z])
  | 5,false => some (6,[])
  | 5,true => some (7,[])
  | 6,false => some (0,[z,o,o,o,z])
  | 6,true => some (1,[z,o,o,o,z,z])
  | 7,false => some (1,[z,o,o,o,o,o])
  | 7,true => some (1,[z,o,o,o,z,o])
  | _,_ => none
def finishCore : Finish := fun s => match s with
  | 1 => some []
  | 4 => some [z,o,o,o,z,o,o,o]
  | 7 => some [z,o,o,o,o,o]
  | _ => none
def tick : Tick := fun s b => if s < 8 then tickCore s b else none
def finish : Finish := fun s => if s < 8 then finishCore s else none
theorem tick_sound : ∀ s b t u w v, tick s b = some (t,u) → sem t w v → sem s (b::w) (u++v) := by
  intro s b t u w v h hs
  have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ 8 ≤ s := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hlarge
  all_goals try (simp only [tick,show ¬s < 8 by omega,if_false] at h)
  all_goals cases b <;> simp [tick,tickCore] at h
  all_goals try (obtain ⟨rfl,rfl⟩ := h)
  · exact hs
  · exact hs
  · change v=w at hs; subst v; rfl
  · change v=w at hs; subst v; rfl
  · change v=w at hs; subst v
    change Scan table ([z,z]++w) ([o,o,o]++w)
    exact rule00 ([]++w)
  · change Scan table ([o]++w) v at hs
    change Scan table ([z,o]++w) ([z]++v)
    exact rule01 ([]++w) ([]++v) (by exact hs)
  · exact hs
  · exact hs
  · change Scan table ([o,o]++w) v at hs
    change Scan table ([o,o,o]++w) ([z]++v)
    exact rule111 ([]++w) ([]++v) (by exact hs)
  · exact hs
  · exact hs
  · change Scan table ([]++w) v at hs
    change Scan table ([o,o,z,z,z]++w) ([z,o,o,o,z]++v)
    exact rule11000 ([]++w) ([]++v) (by exact hs)
  · change v=w at hs; subst v
    change Scan table ([o,o,z,z,o]++w) ([z,o,o,o,z,z]++w)
    exact rule11001 ([]++w) ([o,o,o,z,z]++w) (by exact rule00 ([z,z]++w))
  · change v=w at hs; subst v
    change Scan table ([o,o,z,o,z]++w) ([z,o,o,o,o,o]++w)
    exact rule11010 ([]++w) ([o,o,o,o,o]++w) (by exact rule00 ([o,o]++w))
  · change v=w at hs; subst v
    change Scan table ([o,o,z,o,o]++w) ([z,o,o,o,z,o]++w)
    exact rule11011 ([]++w) ([o,o,o,z,o]++w) (by exact rule00 ([z,o]++w))
theorem finish_sound : ∀ s v, finish s = some v → sem s [] v := by
  intro s v h
  have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ 8 ≤ s := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hlarge
  all_goals try (simp only [finish,show ¬s < 8 by omega,if_false] at h)
  all_goals simp [finish,finishCore] at h
  all_goals subst v
  · rfl
  · intro L; exact ⟨19,rfl⟩
  · intro L; exact ⟨15,rfl⟩
def d : DFA := ⟨#[(0,0),(0,53),(0,3),(0,0),(0,5),(0,3),(0,24),(0,32),(30,17),(18,2),(33,0),(0,34),(35,17),(18,19),(12,13),(14,36),(37,38),(0,9),(0,21),(0,39),(40,0),(0,5),(0,20),(18,0),(0,22),(0,23),(0,25),(0,41),(0,26),(0,27),(42,29),(0,4),(43,2),(44,45),(0,46),(47,38),(48,49),(50,26),(0,17),(4,2),(0,51),(4,2),(0,52),(0,90),(77,29),(0,91),(83,92),(6,26),(87,9),(48,79),(0,93),(0,2),(0,67),(0,63),(4,0),(6,0),(0,7),(8,9),(10,11),(14,15),(16,17),(28,29),(31,0),(64,89),(65,24),(66,0),(0,68),(0,54),(0,69),(0,70),(71,0),(72,20),(73,0),(74,80),(75,0),(76,0),(77,0),(78,0),(55,56),(57,0),(0,81),(0,82),(83,0),(84,85),(58,0),(14,59),(60,13),(61,17),(0,62),(0,94),(0,2),(0,79),(0,86),(0,88),(0,96),(35,0),(97,0),(98,22),(99,0),(0,100),(0,101),(0,102),(103,110),(104,106),(105,0),(0,11),(0,107),(0,108),(109,0),(95,0),(0,40)], #[false,false,false,true,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]⟩
def rows : List Row := [
  ⟨1,0,⟨1,63⟩⟩,
  ⟨53,3,⟨1,63⟩⟩,
  ⟨63,4,⟨1,63⟩⟩,
  ⟨64,5,⟨1,63⟩⟩,
  ⟨89,4,⟨0,63⟩⟩,
  ⟨65,6,⟨1,63⟩⟩,
  ⟨24,7,⟨1,63⟩⟩,
  ⟨94,4,⟨0,64⟩⟩,
  ⟨66,0,⟨0,97⟩⟩,
  ⟨22,1,⟨0,22⟩⟩,
  ⟨96,4,⟨0,65⟩⟩,
  ⟨68,3,⟨0,97⟩⟩,
  ⟨20,1,⟨0,20⟩⟩,
  ⟨97,5,⟨0,65⟩⟩,
  ⟨69,4,⟨0,97⟩⟩,
  ⟨40,1,⟨0,40⟩⟩,
  ⟨98,6,⟨0,65⟩⟩,
  ⟨22,7,⟨0,65⟩⟩,
  ⟨70,4,⟨0,98⟩⟩,
  ⟨51,1,⟨0,51⟩⟩,
  ⟨99,0,⟨0,71⟩⟩,
  ⟨71,5,⟨0,98⟩⟩,
  ⟨2,1,⟨0,2⟩⟩,
  ⟨100,3,⟨0,71⟩⟩,
  ⟨72,6,⟨0,98⟩⟩,
  ⟨20,7,⟨0,98⟩⟩,
  ⟨3,1,⟨0,3⟩⟩,
  ⟨101,4,⟨0,71⟩⟩,
  ⟨73,0,⟨0,103⟩⟩,
  ⟨102,4,⟨0,72⟩⟩,
  ⟨74,2,⟨0,103⟩⟩,
  ⟨80,3,⟨0,103⟩⟩,
  ⟨103,5,⟨0,72⟩⟩,
  ⟨110,4,⟨0,73⟩⟩,
  ⟨75,1,⟨0,108⟩⟩,
  ⟨81,4,⟨0,103⟩⟩,
  ⟨104,6,⟨0,72⟩⟩,
  ⟨106,7,⟨0,72⟩⟩,
  ⟨40,4,⟨0,74⟩⟩,
  ⟨76,1,⟨0,109⟩⟩,
  ⟨82,4,⟨0,104⟩⟩,
  ⟨105,0,⟨0,83⟩⟩,
  ⟨107,1,⟨0,85⟩⟩,
  ⟨51,4,⟨0,75⟩⟩,
  ⟨77,1,⟨0,95⟩⟩,
  ⟨83,5,⟨0,104⟩⟩,
  ⟨11,3,⟨0,83⟩⟩,
  ⟨108,1,⟨0,59⟩⟩,
  ⟨2,4,⟨0,76⟩⟩,
  ⟨78,1,⟨0,35⟩⟩,
  ⟨84,6,⟨0,104⟩⟩,
  ⟨85,7,⟨0,104⟩⟩,
  ⟨34,4,⟨0,83⟩⟩,
  ⟨109,1,⟨0,14⟩⟩,
  ⟨3,4,⟨0,77⟩⟩,
  ⟨55,1,⟨0,47⟩⟩,
  ⟨56,1,⟨0,38⟩⟩,
  ⟨58,0,⟨0,83⟩⟩,
  ⟨14,1,⟨0,86⟩⟩,
  ⟨59,1,⟨0,85⟩⟩,
  ⟨46,4,⟨0,84⟩⟩,
  ⟨95,1,⟨0,12⟩⟩,
  ⟨6,1,⟨0,6⟩⟩,
  ⟨7,1,⟨0,17⟩⟩,
  ⟨10,2,⟨0,83⟩⟩,
  ⟨12,1,⟨0,60⟩⟩,
  ⟨13,1,⟨0,13⟩⟩,
  ⟨14,1,⟨0,14⟩⟩,
  ⟨15,1,⟨0,59⟩⟩,
  ⟨83,5,⟨0,84⟩⟩,
  ⟨92,4,⟨0,58⟩⟩,
  ⟨35,1,⟨0,35⟩⟩,
  ⟨24,1,⟨0,24⟩⟩,
  ⟨32,1,⟨0,9⟩⟩,
  ⟨33,1,⟨0,15⟩⟩,
  ⟨35,1,⟨0,16⟩⟩,
  ⟨17,1,⟨0,17⟩⟩,
  ⟨18,1,⟨0,18⟩⟩,
  ⟨19,1,⟨0,19⟩⟩,
  ⟨12,1,⟨0,12⟩⟩,
  ⟨36,1,⟨0,15⟩⟩,
  ⟨84,6,⟨0,84⟩⟩,
  ⟨85,7,⟨0,84⟩⟩,
  ⟨86,4,⟨0,10⟩⟩,
  ⟨47,1,⟨0,47⟩⟩,
  ⟨38,1,⟨0,38⟩⟩,
  ⟨43,1,⟨0,18⟩⟩,
  ⟨44,1,⟨0,14⟩⟩,
  ⟨45,1,⟨0,36⟩⟩,
  ⟨47,1,⟨0,37⟩⟩,
  ⟨9,1,⟨0,9⟩⟩,
  ⟨21,1,⟨0,21⟩⟩,
  ⟨39,1,⟨0,39⟩⟩,
  ⟨48,1,⟨0,14⟩⟩,
  ⟨49,1,⟨0,36⟩⟩,
  ⟨60,5,⟨0,10⟩⟩,
  ⟨13,4,⟨0,33⟩⟩,
  ⟨26,1,⟨0,26⟩⟩,
  ⟨90,1,⟨0,21⟩⟩,
  ⟨77,1,⟨0,12⟩⟩,
  ⟨29,1,⟨0,13⟩⟩,
  ⟨91,1,⟨0,49⟩⟩,
  ⟨6,1,⟨0,50⟩⟩,
  ⟨5,1,⟨0,5⟩⟩,
  ⟨4,1,⟨0,4⟩⟩,
  ⟨87,1,⟨0,12⟩⟩,
  ⟨9,1,⟨0,13⟩⟩,
  ⟨48,1,⟨0,48⟩⟩,
  ⟨79,1,⟨0,49⟩⟩,
  ⟨16,6,⟨0,10⟩⟩,
  ⟨17,7,⟨0,10⟩⟩,
  ⟨18,5,⟨0,33⟩⟩,
  ⟨19,4,⟨0,44⟩⟩,
  ⟨25,1,⟨0,25⟩⟩,
  ⟨2,1,⟨0,5⟩⟩,
  ⟨27,1,⟨0,19⟩⟩,
  ⟨79,1,⟨0,79⟩⟩,
  ⟨24,1,⟨0,93⟩⟩,
  ⟨61,1,⟨0,35⟩⟩,
  ⟨2,1,⟨0,19⟩⟩,
  ⟨87,1,⟨0,87⟩⟩,
  ⟨57,1,⟨0,48⟩⟩,
  ⟨37,0,⟨0,57⟩⟩,
  ⟨38,1,⟨0,8⟩⟩,
  ⟨21,7,⟨0,33⟩⟩,
  ⟨39,4,⟨0,77⟩⟩,
  ⟨23,1,⟨0,23⟩⟩,
  ⟨41,1,⟨0,39⟩⟩,
  ⟨57,1,⟨0,57⟩⟩,
  ⟨22,1,⟨0,88⟩⟩,
  ⟨28,1,⟨0,47⟩⟩,
  ⟨29,1,⟨0,38⟩⟩,
  ⟨3,1,⟨0,39⟩⟩,
  ⟨61,1,⟨0,61⟩⟩,
  ⟨8,1,⟨0,87⟩⟩,
  ⟨50,2,⟨0,57⟩⟩,
  ⟨26,3,⟨0,57⟩⟩,
  ⟨4,5,⟨0,77⟩⟩,
  ⟨2,4,⟨0,78⟩⟩,
  ⟨8,1,⟨0,8⟩⟩,
  ⟨20,1,⟨0,62⟩⟩,
  ⟨27,1,⟨0,17⟩⟩,
  ⟨28,1,⟨0,28⟩⟩,
  ⟨29,1,⟨0,29⟩⟩,
  ⟨30,1,⟨0,61⟩⟩,
  ⟨93,3,⟨0,8⟩⟩,
  ⟨25,4,⟨0,57⟩⟩,
  ⟨5,7,⟨0,77⟩⟩,
  ⟨3,4,⟨0,55⟩⟩,
  ⟨30,1,⟨0,30⟩⟩,
  ⟨40,1,⟨0,31⟩⟩,
  ⟨41,1,⟨0,9⟩⟩,
  ⟨27,1,⟨0,27⟩⟩,
  ⟨42,1,⟨0,28⟩⟩,
  ⟨88,4,⟨0,8⟩⟩,
  ⟨23,4,⟨0,8⟩⟩,
  ⟨3,1,⟨0,90⟩⟩,
  ⟨42,1,⟨0,42⟩⟩,
  ⟨51,1,⟨0,4⟩⟩,
  ⟨4,1,⟨0,18⟩⟩,
  ⟨41,1,⟨0,41⟩⟩,
  ⟨52,1,⟨0,26⟩⟩,
  ⟨62,4,⟨0,30⟩⟩,
  ⟨18,5,⟨0,8⟩⟩,
  ⟨52,1,⟨0,52⟩⟩,
  ⟨5,1,⟨0,21⟩⟩,
  ⟨67,1,⟨0,25⟩⟩,
  ⟨31,5,⟨0,30⟩⟩,
  ⟨21,7,⟨0,8⟩⟩,
  ⟨67,1,⟨0,67⟩⟩,
  ⟨3,1,⟨0,5⟩⟩,
  ⟨54,1,⟨0,23⟩⟩,
  ⟨4,7,⟨0,30⟩⟩,
  ⟨54,1,⟨0,54⟩⟩]
def init : Row := ⟨1,0,⟨1,63⟩⟩
theorem checked : rows.all (rowOK d tick finish rows) = true := by decide +kernel
def stage (w : Bits) : Z0 := ⟨1,[z,o],w⟩
def good (c : Z0) : Prop := ∃ w, c=stage w ∧ d.ok (d.run 1 w)=true
theorem wrap (R : Bits) : run0 table 13 ⟨1,[o],[z]++R⟩ = some (stage ([o,o]++R)) := rfl
theorem closed (c : Z0) (hc : good c) : ∃ k t, 0 < k ∧ good t ∧ run0 table k c = some t := by
  obtain ⟨w,rfl,hw⟩ := hc
  obtain ⟨v,out,hs,he,hskip,hacc⟩ := invariant d tick finish rows sem tick_sound finish_sound
    (by decide +kernel) (by decide +kernel) (by decide +kernel) checked init (by decide +kernel) w hw
  have he' : emit d ⟨1,d.run 1 [o,o]⟩ v = some out := he
  obtain ⟨tail,ht,hq⟩ := emit_n d 1 (d.run 1 [o,o]) v out he' hskip
  change v = [z]++tail at ht
  rw [ht] at hs
  have hg : d.ok (d.run 1 ([o,o]++tail)) = true := by rw [DFA.run_append,← hq]; exact hacc
  obtain ⟨n,hn⟩ := hs [o]
  exact ⟨n+13,stage ([o,o]++tail),by omega,⟨_,rfl,hg⟩,join0 hn (wrap tail)⟩
theorem first : run0 table 10 ⟨0,[],[]⟩ = some (stage [o,o,o]) := by decide +kernel
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_invariant table good 10 (stage [o,o,o]) first ⟨_,rfl,by decide +kernel⟩ closed m hm
#print axioms never
end BB6Coverage.Agent16.Raw44Scan234
