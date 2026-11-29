import ScanRules
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Scan214
open BB6Coverage Agent31Pump BB6Coverage.Agent35.ScanInvariant BB6Coverage.Agent35.ScanRules

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,true => some (some ⟨true,true,0⟩)
  | 5,false => some (some ⟨true,false,2⟩)
  | 5,true => some (some ⟨true,false,3⟩)
  | _,_ => none
theorem rule01 (w out : Bits) (h : Scan table ([o]++w) out) : Scan table ([z,o]++w) ([z]++out) :=
  recRule table [z,o] [o] [o] [z] 3 1 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule1100 (w out : Bits) (h : Scan table ([]++w) out) : Scan table ([o,o,z,z]++w) ([z,o,o,o]++out) :=
  recRule table [o,o,z,z] [] [o,o,z,o] [z,o,o,o] 4 8 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule1101 (w out : Bits) (h : Scan table ([z,z,z]++w) out) : Scan table ([o,o,z,o]++w) ([z]++out) :=
  recRule table [o,o,z,o] [z,z,z] [o] [z] 7 1 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule00 (w : Bits) : Scan table ([z,z]++w) ([o,o,o]++w) := by
  intro L; exact ⟨5,rfl⟩
theorem rule1111 (w out : Bits) (h : Scan table ([z,o,o]++w) out) : Scan table ([o,o,o,o]++w) ([z]++out) :=
  recRule table [o,o,o,o] [z,o,o] [o] [z] 7 1 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule111011 (w out : Bits) (h : Scan table ([o,o]++w) out) : Scan table ([o,o,o,z,o,o]++w) ([z,o,o,o]++out) :=
  recRule table [o,o,o,z,o,o] [o,o] [o,o,z,o] [z,o,o,o] 14 8 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule11100000 (w out : Bits) (h : Scan table ([z,o,o,o,o,o,o]++w) out) : Scan table ([o,o,o,z,z,z,z,z]++w) ([z]++out) :=
  recRule table [o,o,o,z,z,z,z,z] [z,o,o,o,o,o,o] [o] [z] 21 1 (by intro L R; rfl) (by intro L R; rfl) w out h
def buf : Nat → Bits
  | 0 => []
  | 2 => [z]
  | 3 => [o]
  | 4 => [o,o]
  | 5 => [o,o,z]
  | 6 => [o,o,o]
  | 7 => [o,o,o,z]
  | 8 => [o,o,o,z,z]
  | 9 => [o,o,o,z,o]
  | 10 => [o,o,o,z,z,z]
  | 11 => [o,o,o,z,z,z,z]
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
  | 4,true => some (6,[])
  | 5,false => some (0,[z,o,o,o])
  | 5,true => some (1,[z,o,o,o,z])
  | 6,false => some (7,[])
  | 6,true => some (4,[z,z])
  | 7,false => some (8,[])
  | 7,true => some (9,[])
  | 8,false => some (10,[])
  | 9,true => some (4,[z,o,o,o])
  | 10,false => some (11,[])
  | 11,false => some (4,[z,z,z,z,z,z])
  | _,_ => none
def finishCore : Finish := fun s => match s with
  | 1 => some []
  | 4 => some [z,o,o,o,o,o,o]
  | 6 => some [z,z,z,z,z,z,z,o,o,o,o,o,o]
  | _ => none
def tick : Tick := fun s b => if s < 12 then tickCore s b else none
def finish : Finish := fun s => if s < 12 then finishCore s else none
theorem tick_sound : ∀ s b t u w v, tick s b = some (t,u) → sem t w v → sem s (b::w) (u++v) := by
  intro s b t u w v h hs
  have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ 12 ≤ s := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hlarge
  all_goals try (simp only [tick,show ¬s < 12 by omega,if_false] at h)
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
  · exact hs
  · change Scan table ([]++w) v at hs
    change Scan table ([o,o,z,z]++w) ([z,o,o,o]++v)
    exact rule1100 ([]++w) ([]++v) (by exact hs)
  · change v=w at hs; subst v
    change Scan table ([o,o,z,o]++w) ([z,o,o,o,z]++w)
    exact rule1101 ([]++w) ([o,o,o,z]++w) (by exact rule00 ([z]++w))
  · exact hs
  · change Scan table ([o,o]++w) v at hs
    change Scan table ([o,o,o,o]++w) ([z,z]++v)
    exact rule1111 ([]++w) ([z]++v) (by exact rule01 ([o]++w) ([]++v) (by exact hs))
  · exact hs
  · exact hs
  · exact hs
  · change Scan table ([o,o]++w) v at hs
    change Scan table ([o,o,o,z,o,o]++w) ([z,o,o,o]++v)
    exact rule111011 ([]++w) ([]++v) (by exact hs)
  · exact hs
  · change Scan table ([o,o]++w) v at hs
    change Scan table ([o,o,o,z,z,z,z,z]++w) ([z,z,z,z,z,z]++v)
    exact rule11100000 ([]++w) ([z,z,z,z,z]++v) (by exact rule01 ([o,o,o,o,o]++w) ([z,z,z,z]++v) (by exact rule1111 ([o,o]++w) ([z,z,z]++v) (by exact rule01 ([o,o,o]++w) ([z,z]++v) (by exact rule1111 ([]++w) ([z]++v) (by exact rule01 ([o]++w) ([]++v) (by exact hs))))))
theorem finish_sound : ∀ s v, finish s = some v → sem s [] v := by
  intro s v h
  have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ 12 ≤ s := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hlarge
  all_goals try (simp only [finish,show ¬s < 12 by omega,if_false] at h)
  all_goals simp [finish,finishCore] at h
  all_goals subst v
  · rfl
  · intro L; exact ⟨17,rfl⟩
  · intro L; exact ⟨67,rfl⟩
def d : DFA := ⟨#[(0,0),(2,54),(0,5),(4,0),(6,0),(0,7),(8,0),(0,0),(9,0),(10,11),(12,0),(0,13),(15,16),(0,17),(0,18),(19,0),(0,20),(0,2),(3,2),(21,0),(0,22),(23,0),(24,25),(26,0),(27,0),(0,28),(29,0),(30,0),(0,19),(35,36),(37,0),(38,0),(0,39),(0,40),(41,0),(31,0),(0,32),(43,0),(44,0),(0,45),(0,14),(33,0),(46,0),(10,47),(41,0),(0,48),(49,0),(0,50),(0,34),(51,0),(0,52),(0,11),(0,53),(0,87),(0,56),(42,0),(57,86),(58,11),(59,84),(60,0),(61,0),(62,0),(63,74),(64,0),(0,65),(0,66),(0,67),(68,0),(69,0),(70,0),(71,0),(72,0),(73,0),(55,0),(0,75),(0,76),(77,82),(78,0),(79,0),(80,0),(81,0),(10,0),(0,83),(0,64),(0,85),(0,69),(0,88),(0,29),(0,89),(90,102),(91,13),(92,0),(93,0),(94,0),(95,0),(96,0),(0,97),(0,98),(0,99),(0,100),(0,101),(0,51),(0,103),(0,60)], #[false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]⟩
def rows : List Row := [
  ⟨1,0,⟨1,56⟩⟩,
  ⟨2,2,⟨1,56⟩⟩,
  ⟨54,3,⟨1,56⟩⟩,
  ⟨5,3,⟨0,56⟩⟩,
  ⟨56,4,⟨1,56⟩⟩,
  ⟨7,4,⟨0,56⟩⟩,
  ⟨57,5,⟨1,56⟩⟩,
  ⟨86,6,⟨1,56⟩⟩,
  ⟨58,0,⟨0,89⟩⟩,
  ⟨11,1,⟨0,90⟩⟩,
  ⟨88,4,⟨0,57⟩⟩,
  ⟨59,2,⟨0,89⟩⟩,
  ⟨84,3,⟨0,89⟩⟩,
  ⟨13,1,⟨0,13⟩⟩,
  ⟨89,6,⟨0,57⟩⟩,
  ⟨60,1,⟨0,60⟩⟩,
  ⟨85,4,⟨0,89⟩⟩,
  ⟨17,1,⟨0,17⟩⟩,
  ⟨90,7,⟨0,57⟩⟩,
  ⟨102,4,⟨0,59⟩⟩,
  ⟨61,1,⟨0,61⟩⟩,
  ⟨69,6,⟨0,89⟩⟩,
  ⟨2,1,⟨0,2⟩⟩,
  ⟨91,8,⟨0,57⟩⟩,
  ⟨13,9,⟨0,57⟩⟩,
  ⟨103,6,⟨0,59⟩⟩,
  ⟨62,1,⟨0,62⟩⟩,
  ⟨70,7,⟨0,89⟩⟩,
  ⟨5,1,⟨0,5⟩⟩,
  ⟨92,10,⟨0,57⟩⟩,
  ⟨17,4,⟨0,69⟩⟩,
  ⟨60,4,⟨0,61⟩⟩,
  ⟨63,1,⟨0,63⟩⟩,
  ⟨74,1,⟨0,74⟩⟩,
  ⟨71,8,⟨0,89⟩⟩,
  ⟨7,1,⟨0,7⟩⟩,
  ⟨93,11,⟨0,57⟩⟩,
  ⟨2,6,⟨0,69⟩⟩,
  ⟨61,5,⟨0,61⟩⟩,
  ⟨64,1,⟨0,64⟩⟩,
  ⟨75,1,⟨0,75⟩⟩,
  ⟨72,10,⟨0,89⟩⟩,
  ⟨94,4,⟨0,63⟩⟩,
  ⟨5,4,⟨0,71⟩⟩,
  ⟨62,0,⟨0,76⟩⟩,
  ⟨65,1,⟨0,65⟩⟩,
  ⟨76,1,⟨0,76⟩⟩,
  ⟨73,11,⟨0,89⟩⟩,
  ⟨95,5,⟨0,63⟩⟩,
  ⟨7,6,⟨0,71⟩⟩,
  ⟨63,2,⟨0,76⟩⟩,
  ⟨74,3,⟨0,76⟩⟩,
  ⟨66,1,⟨0,66⟩⟩,
  ⟨77,1,⟨0,77⟩⟩,
  ⟨82,1,⟨0,82⟩⟩,
  ⟨55,4,⟨0,95⟩⟩,
  ⟨96,0,⟨0,67⟩⟩,
  ⟨75,4,⟨0,76⟩⟩,
  ⟨67,1,⟨0,67⟩⟩,
  ⟨78,1,⟨0,78⟩⟩,
  ⟨83,1,⟨0,83⟩⟩,
  ⟨42,5,⟨0,95⟩⟩,
  ⟨97,3,⟨0,67⟩⟩,
  ⟨76,6,⟨0,76⟩⟩,
  ⟨68,1,⟨0,68⟩⟩,
  ⟨79,1,⟨0,79⟩⟩,
  ⟨46,0,⟨0,99⟩⟩,
  ⟨98,4,⟨0,67⟩⟩,
  ⟨77,7,⟨0,76⟩⟩,
  ⟨82,4,⟨0,78⟩⟩,
  ⟨69,1,⟨0,69⟩⟩,
  ⟨80,1,⟨0,80⟩⟩,
  ⟨49,2,⟨0,99⟩⟩,
  ⟨99,6,⟨0,67⟩⟩,
  ⟨78,8,⟨0,76⟩⟩,
  ⟨83,6,⟨0,78⟩⟩,
  ⟨70,1,⟨0,70⟩⟩,
  ⟨81,1,⟨0,81⟩⟩,
  ⟨51,1,⟨0,51⟩⟩,
  ⟨100,4,⟨0,69⟩⟩,
  ⟨79,10,⟨0,76⟩⟩,
  ⟨64,4,⟨0,80⟩⟩,
  ⟨71,1,⟨0,71⟩⟩,
  ⟨10,1,⟨0,10⟩⟩,
  ⟨11,1,⟨0,11⟩⟩,
  ⟨101,6,⟨0,69⟩⟩,
  ⟨80,11,⟨0,76⟩⟩,
  ⟨65,6,⟨0,80⟩⟩,
  ⟨72,1,⟨0,72⟩⟩,
  ⟨12,1,⟨0,12⟩⟩,
  ⟨51,4,⟨0,71⟩⟩,
  ⟨81,4,⟨0,10⟩⟩,
  ⟨66,4,⟨0,10⟩⟩,
  ⟨73,1,⟨0,73⟩⟩,
  ⟨15,1,⟨0,15⟩⟩,
  ⟨16,1,⟨0,16⟩⟩,
  ⟨11,6,⟨0,71⟩⟩,
  ⟨10,5,⟨0,10⟩⟩,
  ⟨67,6,⟨0,10⟩⟩,
  ⟨55,1,⟨0,55⟩⟩,
  ⟨19,1,⟨0,19⟩⟩,
  ⟨20,1,⟨0,20⟩⟩,
  ⟨13,4,⟨0,73⟩⟩,
  ⟨12,0,⟨0,22⟩⟩,
  ⟨68,7,⟨0,10⟩⟩,
  ⟨42,1,⟨0,42⟩⟩,
  ⟨21,1,⟨0,21⟩⟩,
  ⟨22,1,⟨0,22⟩⟩,
  ⟨17,6,⟨0,73⟩⟩,
  ⟨15,2,⟨0,22⟩⟩,
  ⟨16,3,⟨0,22⟩⟩,
  ⟨69,8,⟨0,10⟩⟩,
  ⟨46,1,⟨0,46⟩⟩,
  ⟨23,1,⟨0,23⟩⟩,
  ⟨24,1,⟨0,24⟩⟩,
  ⟨25,1,⟨0,25⟩⟩,
  ⟨2,4,⟨0,42⟩⟩,
  ⟨20,4,⟨0,22⟩⟩,
  ⟨70,10,⟨0,10⟩⟩,
  ⟨49,1,⟨0,49⟩⟩,
  ⟨26,1,⟨0,26⟩⟩,
  ⟨27,1,⟨0,27⟩⟩,
  ⟨28,1,⟨0,28⟩⟩,
  ⟨5,6,⟨0,42⟩⟩,
  ⟨22,6,⟨0,22⟩⟩,
  ⟨71,11,⟨0,10⟩⟩,
  ⟨29,1,⟨0,29⟩⟩,
  ⟨30,1,⟨0,30⟩⟩,
  ⟨7,4,⟨0,49⟩⟩,
  ⟨24,7,⟨0,22⟩⟩,
  ⟨25,4,⟨0,27⟩⟩,
  ⟨72,4,⟨0,26⟩⟩,
  ⟨35,1,⟨0,35⟩⟩,
  ⟨36,1,⟨0,36⟩⟩,
  ⟨37,1,⟨0,37⟩⟩,
  ⟨27,8,⟨0,22⟩⟩,
  ⟨28,6,⟨0,27⟩⟩,
  ⟨73,5,⟨0,26⟩⟩,
  ⟨31,1,⟨0,31⟩⟩,
  ⟨32,1,⟨0,32⟩⟩,
  ⟨43,1,⟨0,43⟩⟩,
  ⟨30,10,⟨0,22⟩⟩,
  ⟨19,4,⟨0,37⟩⟩,
  ⟨55,0,⟨0,39⟩⟩,
  ⟨38,1,⟨0,38⟩⟩,
  ⟨39,1,⟨0,39⟩⟩,
  ⟨47,1,⟨0,47⟩⟩,
  ⟨37,11,⟨0,22⟩⟩,
  ⟨21,5,⟨0,37⟩⟩,
  ⟨42,2,⟨0,39⟩⟩,
  ⟨44,1,⟨0,44⟩⟩,
  ⟨45,1,⟨0,45⟩⟩,
  ⟨50,1,⟨0,50⟩⟩,
  ⟨43,4,⟨0,10⟩⟩,
  ⟨23,0,⟨0,52⟩⟩,
  ⟨46,1,⟨0,34⟩⟩,
  ⟨41,1,⟨0,41⟩⟩,
  ⟨48,1,⟨0,48⟩⟩,
  ⟨52,1,⟨0,52⟩⟩,
  ⟨47,6,⟨0,10⟩⟩,
  ⟨26,2,⟨0,52⟩⟩,
  ⟨49,1,⟨0,41⟩⟩,
  ⟨33,1,⟨0,33⟩⟩,
  ⟨34,1,⟨0,34⟩⟩,
  ⟨53,1,⟨0,53⟩⟩,
  ⟨50,4,⟨0,15⟩⟩,
  ⟨51,1,⟨0,33⟩⟩,
  ⟨40,1,⟨0,40⟩⟩,
  ⟨87,1,⟨0,87⟩⟩,
  ⟨52,6,⟨0,15⟩⟩,
  ⟨11,1,⟨0,40⟩⟩,
  ⟨14,1,⟨0,14⟩⟩,
  ⟨53,4,⟨0,21⟩⟩,
  ⟨13,1,⟨0,14⟩⟩,
  ⟨18,1,⟨0,18⟩⟩,
  ⟨87,6,⟨0,21⟩⟩,
  ⟨17,1,⟨0,18⟩⟩,
  ⟨3,1,⟨0,3⟩⟩,
  ⟨29,4,⟨0,26⟩⟩,
  ⟨4,1,⟨0,4⟩⟩,
  ⟨35,5,⟨0,26⟩⟩,
  ⟨36,6,⟨0,26⟩⟩,
  ⟨6,1,⟨0,6⟩⟩,
  ⟨31,0,⟨0,39⟩⟩,
  ⟨32,4,⟨0,35⟩⟩,
  ⟨8,1,⟨0,8⟩⟩,
  ⟨38,2,⟨0,39⟩⟩,
  ⟨39,6,⟨0,35⟩⟩,
  ⟨9,1,⟨0,9⟩⟩,
  ⟨44,1,⟨0,34⟩⟩,
  ⟨45,4,⟨0,38⟩⟩,
  ⟨48,6,⟨0,38⟩⟩,
  ⟨34,4,⟨0,41⟩⟩,
  ⟨41,5,⟨0,41⟩⟩,
  ⟨33,0,⟨0,18⟩⟩,
  ⟨40,3,⟨0,18⟩⟩,
  ⟨14,4,⟨0,18⟩⟩,
  ⟨18,6,⟨0,18⟩⟩,
  ⟨3,7,⟨0,18⟩⟩,
  ⟨2,4,⟨0,4⟩⟩,
  ⟨4,8,⟨0,18⟩⟩,
  ⟨5,6,⟨0,4⟩⟩,
  ⟨6,10,⟨0,18⟩⟩,
  ⟨7,4,⟨0,8⟩⟩,
  ⟨8,11,⟨0,18⟩⟩,
  ⟨9,4,⟨0,10⟩⟩,
  ⟨11,6,⟨0,10⟩⟩,
  ⟨13,4,⟨0,15⟩⟩,
  ⟨17,6,⟨0,15⟩⟩,
  ⟨2,4,⟨0,21⟩⟩,
  ⟨5,6,⟨0,21⟩⟩,
  ⟨7,4,⟨0,26⟩⟩]
def init : Row := ⟨1,0,⟨1,56⟩⟩
theorem checked : rows.all (rowOK d tick finish rows) = true := by decide +kernel
def stage (w : Bits) : Z0 := ⟨1,[z,o,o,o,o,o,o],w⟩
def good (c : Z0) : Prop := ∃ w, c=stage w ∧ d.ok (d.run 1 w)=true
theorem wrap (R : Bits) : run0 table 55 ⟨1,[o,o,o,o,o,o],[z]++R⟩ = some (stage ([o,o]++R)) := rfl
theorem closed (c : Z0) (hc : good c) : ∃ k t, 0 < k ∧ good t ∧ run0 table k c = some t := by
  obtain ⟨w,rfl,hw⟩ := hc
  obtain ⟨v,out,hs,he,hskip,hacc⟩ := invariant d tick finish rows sem tick_sound finish_sound
    (by decide +kernel) (by decide +kernel) (by decide +kernel) checked init (by decide +kernel) w hw
  have he' : emit d ⟨1,d.run 1 [o,o]⟩ v = some out := he
  obtain ⟨tail,ht,hq⟩ := emit_n d 1 (d.run 1 [o,o]) v out he' hskip
  change v = [z]++tail at ht
  rw [ht] at hs
  have hg : d.ok (d.run 1 ([o,o]++tail)) = true := by rw [DFA.run_append,← hq]; exact hacc
  obtain ⟨n,hn⟩ := hs [o,o,o,o,o,o]
  exact ⟨n+55,stage ([o,o]++tail),by omega,⟨_,rfl,hg⟩,join0 hn (wrap tail)⟩
theorem first : run0 table 51 ⟨0,[],[]⟩ = some (stage [z,o,o]) := by decide +kernel
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_invariant table good 51 (stage [z,o,o]) first ⟨_,rfl,by decide +kernel⟩ closed m hm
#print axioms never
end BB6Coverage.Agent16.Raw44Scan214
