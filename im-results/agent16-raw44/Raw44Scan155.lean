import ScanRules
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Scan155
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
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨true,false,2⟩)
  | 5,true => some (some ⟨true,true,4⟩)
  | _,_ => none
theorem rule11 (w out : Bits) (h : Scan table ([o]++w) out) : Scan table ([o,o]++w) ([z]++out) :=
  recRule table [o,o] [o] [o] [z] 5 1 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule1001 (w out : Bits) (h : Scan table ([z,z,z]++w) out) : Scan table ([o,z,z,o]++w) ([z]++out) :=
  recRule table [o,z,z,o] [z,z,z] [o] [z] 7 1 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule00 (w : Bits) : Scan table ([z,z]++w) ([o,o,o]++w) := by
  intro L; exact ⟨5,rfl⟩
theorem rule10111 (w out : Bits) (h : Scan table ([o]++w) out) : Scan table ([o,z,o,o,o]++w) ([z,o,o,o]++out) :=
  recRule table [o,z,o,o,o] [o] [o,o,z,o] [z,o,o,o] 10 8 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule1000 (w out : Bits) (h : Scan table ([]++w) out) : Scan table ([o,z,z,z]++w) ([z,o,o,o]++out) :=
  recRule table [o,z,z,z] [] [o,o,z,o] [z,o,o,o] 4 8 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule01 (w out : Bits) (h : Scan table ([o]++w) out) : Scan table ([z,o]++w) ([z]++out) :=
  recRule table [z,o] [o] [o] [z] 3 1 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule1011000 (w out : Bits) (h : Scan table ([]++w) out) : Scan table ([o,z,o,o,z,z,z]++w) ([z,o,o,o,z,z,z]++out) :=
  recRule table [o,z,o,o,z,z,z] [] [o,o,o,o,o,z,o] [z,o,o,o,z,z,z] 7 11 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule10110111 (w out : Bits) (h : Scan table ([o]++w) out) : Scan table ([o,z,o,o,z,o,o,o]++w) ([z,o,o,o,z,z,z]++out) :=
  recRule table [o,z,o,o,z,o,o,o] [o] [o,o,o,o,o,z,o] [z,o,o,o,z,z,z] 13 11 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule10110110111 (w out : Bits) (h : Scan table ([o]++w) out) : Scan table ([o,z,o,o,z,o,o,z,o,o,o]++w) ([z,o,o,o,z,z,z,z,z,z]++out) :=
  recRule table [o,z,o,o,z,o,o,z,o,o,o] [o] [o,o,o,o,o,o,o,o,z,o] [z,o,o,o,z,z,z,z,z,z] 16 14 (by intro L R; rfl) (by intro L R; rfl) w out h
def buf : Nat → Bits
  | 0 => []
  | 2 => [z]
  | 3 => [o]
  | 4 => [o,z]
  | 5 => [o,z,z]
  | 6 => [o,z,o]
  | 7 => [o,z,o,o]
  | 8 => [o,z,o,o,z]
  | 9 => [o,z,o,o,z,z]
  | 10 => [o,z,o,o,z,o]
  | 11 => [o,z,o,o,z,o,o]
  | 12 => [o,z,o,o,z,o,o,z]
  | 13 => [o,z,o,o,z,o,o,z,o]
  | 14 => [o,z,o,o,z,o,o,z,o,o]
  | _ => []
def sem (s : Nat) (w v : Bits) : Prop := if s = 1 then v = w else Scan table (buf s++w) v
def tickCore : Tick := fun s b => match s,b with
  | 0,false => some (2,[])
  | 0,true => some (3,[])
  | 1,false => some (1,[z])
  | 1,true => some (1,[o])
  | 2,false => some (1,[o,o,o])
  | 2,true => some (3,[z])
  | 3,false => some (4,[])
  | 3,true => some (3,[z])
  | 4,false => some (5,[])
  | 4,true => some (6,[])
  | 5,false => some (0,[z,o,o,o])
  | 5,true => some (1,[z,o,o,o,z])
  | 6,true => some (7,[])
  | 7,false => some (8,[])
  | 7,true => some (3,[z,o,o,o])
  | 8,false => some (9,[])
  | 8,true => some (10,[])
  | 9,false => some (0,[z,o,o,o,z,z,z])
  | 10,true => some (11,[])
  | 11,false => some (12,[])
  | 11,true => some (3,[z,o,o,o,z,z,z])
  | 12,true => some (13,[])
  | 13,true => some (14,[])
  | 14,true => some (3,[z,o,o,o,z,z,z,z,z,z])
  | _,_ => none
def finishCore : Finish := fun s => match s with
  | 1 => some []
  | 3 => some [z,o,o,o,o,o,o]
  | _ => none
def tick : Tick := fun s b => if s < 15 then tickCore s b else none
def finish : Finish := fun s => if s < 15 then finishCore s else none
theorem tick_sound : ∀ s b t u w v, tick s b = some (t,u) → sem t w v → sem s (b::w) (u++v) := by
  intro s b t u w v h hs
  have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 ∨ 15 ≤ s := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hlarge
  all_goals try (simp only [tick,show ¬s < 15 by omega,if_false] at h)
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
  · change Scan table ([o]++w) v at hs
    change Scan table ([o,o]++w) ([z]++v)
    exact rule11 ([]++w) ([]++v) (by exact hs)
  · exact hs
  · exact hs
  · change Scan table ([]++w) v at hs
    change Scan table ([o,z,z,z]++w) ([z,o,o,o]++v)
    exact rule1000 ([]++w) ([]++v) (by exact hs)
  · change v=w at hs; subst v
    change Scan table ([o,z,z,o]++w) ([z,o,o,o,z]++w)
    exact rule1001 ([]++w) ([o,o,o,z]++w) (by exact rule00 ([z]++w))
  · exact hs
  · exact hs
  · change Scan table ([o]++w) v at hs
    change Scan table ([o,z,o,o,o]++w) ([z,o,o,o]++v)
    exact rule10111 ([]++w) ([]++v) (by exact hs)
  · exact hs
  · exact hs
  · change Scan table ([]++w) v at hs
    change Scan table ([o,z,o,o,z,z,z]++w) ([z,o,o,o,z,z,z]++v)
    exact rule1011000 ([]++w) ([]++v) (by exact hs)
  · exact hs
  · exact hs
  · change Scan table ([o]++w) v at hs
    change Scan table ([o,z,o,o,z,o,o,o]++w) ([z,o,o,o,z,z,z]++v)
    exact rule10110111 ([]++w) ([]++v) (by exact hs)
  · exact hs
  · exact hs
  · change Scan table ([o]++w) v at hs
    change Scan table ([o,z,o,o,z,o,o,z,o,o,o]++w) ([z,o,o,o,z,z,z,z,z,z]++v)
    exact rule10110110111 ([]++w) ([]++v) (by exact hs)
theorem finish_sound : ∀ s v, finish s = some v → sem s [] v := by
  intro s v h
  have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 ∨ 15 ≤ s := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hlarge
  all_goals try (simp only [finish,show ¬s < 15 by omega,if_false] at h)
  all_goals simp [finish,finishCore] at h
  all_goals subst v
  · rfl
  · intro L; exact ⟨17,rfl⟩
def d : DFA := ⟨#[(0,0),(0,35),(0,4),(0,5),(0,0),(0,6),(0,7),(0,2),(9,0),(10,0),(11,0),(0,3),(9,3),(57,2),(44,45),(0,46),(0,83),(84,5),(0,85),(11,3),(0,37),(8,7),(55,56),(86,87),(41,0),(54,0),(0,88),(79,0),(0,77),(0,81),(0,47),(39,0),(0,40),(0,11),(36,0),(0,58),(8,0),(3,7),(10,0),(12,0),(3,13),(14,15),(0,16),(17,18),(19,0),(0,20),(0,21),(0,22),(23,0),(0,24),(25,0),(0,26),(27,28),(0,29),(0,30),(31,32),(0,33),(34,0),(59,4),(11,60),(0,61),(0,62),(63,0),(0,65),(0,38),(0,66),(0,67),(68,2),(10,71),(0,42),(0,43),(0,72),(0,73),(74,0),(36,28),(48,47),(0,49),(0,78),(52,53),(80,0),(50,51),(82,0),(54,3),(0,64),(12,3),(0,10),(24,69),(0,70),(75,76)], #[false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]⟩
def rows : List Row := [
  ⟨1,0,⟨1,58⟩⟩,
  ⟨35,3,⟨1,58⟩⟩,
  ⟨58,3,⟨0,58⟩⟩,
  ⟨59,4,⟨0,58⟩⟩,
  ⟨4,3,⟨0,59⟩⟩,
  ⟨11,5,⟨0,58⟩⟩,
  ⟨60,6,⟨0,58⟩⟩,
  ⟨3,1,⟨0,63⟩⟩,
  ⟨61,7,⟨0,58⟩⟩,
  ⟨5,1,⟨0,65⟩⟩,
  ⟨62,3,⟨0,62⟩⟩,
  ⟨6,1,⟨0,66⟩⟩,
  ⟨63,4,⟨0,62⟩⟩,
  ⟨7,1,⟨0,67⟩⟩,
  ⟨65,6,⟨0,62⟩⟩,
  ⟨2,1,⟨0,2⟩⟩,
  ⟨66,7,⟨0,62⟩⟩,
  ⟨4,1,⟨0,4⟩⟩,
  ⟨67,3,⟨0,67⟩⟩,
  ⟨68,4,⟨0,67⟩⟩,
  ⟨2,3,⟨0,68⟩⟩,
  ⟨10,5,⟨0,67⟩⟩,
  ⟨71,6,⟨0,67⟩⟩,
  ⟨4,3,⟨0,10⟩⟩,
  ⟨11,0,⟨0,73⟩⟩,
  ⟨72,7,⟨0,67⟩⟩,
  ⟨3,3,⟨0,73⟩⟩,
  ⟨73,3,⟨0,73⟩⟩,
  ⟨5,3,⟨0,74⟩⟩,
  ⟨74,4,⟨0,73⟩⟩,
  ⟨6,3,⟨0,36⟩⟩,
  ⟨36,5,⟨0,73⟩⟩,
  ⟨28,6,⟨0,73⟩⟩,
  ⟨7,3,⟨0,8⟩⟩,
  ⟨8,0,⟨0,78⟩⟩,
  ⟨77,7,⟨0,73⟩⟩,
  ⟨2,3,⟨0,9⟩⟩,
  ⟨9,2,⟨0,78⟩⟩,
  ⟨78,3,⟨0,78⟩⟩,
  ⟨10,1,⟨0,81⟩⟩,
  ⟨52,4,⟨0,78⟩⟩,
  ⟨53,3,⟨0,52⟩⟩,
  ⟨11,1,⟨0,82⟩⟩,
  ⟨27,5,⟨0,78⟩⟩,
  ⟨28,6,⟨0,78⟩⟩,
  ⟨29,3,⟨0,27⟩⟩,
  ⟨3,1,⟨0,3⟩⟩,
  ⟨79,0,⟨0,78⟩⟩,
  ⟨77,7,⟨0,78⟩⟩,
  ⟨81,3,⟨0,79⟩⟩,
  ⟨5,1,⟨0,5⟩⟩,
  ⟨80,2,⟨0,78⟩⟩,
  ⟨82,4,⟨0,79⟩⟩,
  ⟨6,1,⟨0,6⟩⟩,
  ⟨50,1,⟨0,81⟩⟩,
  ⟨51,3,⟨0,52⟩⟩,
  ⟨54,5,⟨0,79⟩⟩,
  ⟨3,6,⟨0,79⟩⟩,
  ⟨7,1,⟨0,7⟩⟩,
  ⟨25,1,⟨0,82⟩⟩,
  ⟨26,3,⟨0,27⟩⟩,
  ⟨30,1,⟨0,75⟩⟩,
  ⟨5,7,⟨0,79⟩⟩,
  ⟨54,1,⟨0,54⟩⟩,
  ⟨88,3,⟨0,79⟩⟩,
  ⟨47,1,⟨0,47⟩⟩,
  ⟨6,3,⟨0,88⟩⟩,
  ⟨30,1,⟨0,30⟩⟩,
  ⟨75,4,⟨0,79⟩⟩,
  ⟨76,3,⟨0,80⟩⟩,
  ⟨22,1,⟨0,22⟩⟩,
  ⟨7,3,⟨0,75⟩⟩,
  ⟨48,5,⟨0,79⟩⟩,
  ⟨47,6,⟨0,79⟩⟩,
  ⟨49,3,⟨0,50⟩⟩,
  ⟨55,1,⟨0,55⟩⟩,
  ⟨56,1,⟨0,56⟩⟩,
  ⟨2,3,⟨0,48⟩⟩,
  ⟨23,0,⟨0,88⟩⟩,
  ⟨22,7,⟨0,79⟩⟩,
  ⟨24,3,⟨0,25⟩⟩,
  ⟨31,1,⟨0,31⟩⟩,
  ⟨32,1,⟨0,32⟩⟩,
  ⟨33,1,⟨0,33⟩⟩,
  ⟨4,3,⟨0,23⟩⟩,
  ⟨86,2,⟨0,88⟩⟩,
  ⟨87,3,⟨0,88⟩⟩,
  ⟨55,8,⟨0,79⟩⟩,
  ⟨56,3,⟨0,88⟩⟩,
  ⟨41,4,⟨0,25⟩⟩,
  ⟨39,1,⟨0,39⟩⟩,
  ⟨40,1,⟨0,40⟩⟩,
  ⟨11,1,⟨0,11⟩⟩,
  ⟨24,1,⟨0,24⟩⟩,
  ⟨69,3,⟨0,75⟩⟩,
  ⟨70,3,⟨0,75⟩⟩,
  ⟨31,9,⟨0,79⟩⟩,
  ⟨32,10,⟨0,79⟩⟩,
  ⟨33,3,⟨0,75⟩⟩,
  ⟨14,5,⟨0,25⟩⟩,
  ⟨15,6,⟨0,25⟩⟩,
  ⟨12,1,⟨0,12⟩⟩,
  ⟨13,1,⟨0,13⟩⟩,
  ⟨41,1,⟨0,41⟩⟩,
  ⟨42,3,⟨0,48⟩⟩,
  ⟨43,3,⟨0,48⟩⟩,
  ⟨39,0,⟨0,23⟩⟩,
  ⟨40,11,⟨0,79⟩⟩,
  ⟨11,3,⟨0,48⟩⟩,
  ⟨44,0,⟨0,22⟩⟩,
  ⟨45,1,⟨0,55⟩⟩,
  ⟨46,7,⟨0,25⟩⟩,
  ⟨9,1,⟨0,9⟩⟩,
  ⟨57,1,⟨0,57⟩⟩,
  ⟨14,1,⟨0,14⟩⟩,
  ⟨15,1,⟨0,15⟩⟩,
  ⟨16,3,⟨0,23⟩⟩,
  ⟨17,4,⟨0,48⟩⟩,
  ⟨18,3,⟨0,23⟩⟩,
  ⟨12,2,⟨0,23⟩⟩,
  ⟨3,12,⟨0,79⟩⟩,
  ⟨13,3,⟨0,23⟩⟩,
  ⟨3,3,⟨0,23⟩⟩,
  ⟨19,2,⟨0,22⟩⟩,
  ⟨20,1,⟨0,32⟩⟩,
  ⟨21,3,⟨0,22⟩⟩,
  ⟨10,1,⟨0,10⟩⟩,
  ⟨34,1,⟨0,34⟩⟩,
  ⟨44,1,⟨0,44⟩⟩,
  ⟨45,1,⟨0,45⟩⟩,
  ⟨46,1,⟨0,46⟩⟩,
  ⟨83,3,⟨0,86⟩⟩,
  ⟨84,5,⟨0,48⟩⟩,
  ⟨5,6,⟨0,48⟩⟩,
  ⟨85,3,⟨0,86⟩⟩,
  ⟨9,1,⟨0,43⟩⟩,
  ⟨3,3,⟨0,86⟩⟩,
  ⟨5,13,⟨0,79⟩⟩,
  ⟨57,4,⟨0,23⟩⟩,
  ⟨2,3,⟨0,86⟩⟩,
  ⟨5,3,⟨0,86⟩⟩,
  ⟨3,3,⟨0,55⟩⟩,
  ⟨37,1,⟨0,40⟩⟩,
  ⟨8,4,⟨0,22⟩⟩,
  ⟨7,3,⟨0,55⟩⟩,
  ⟨36,1,⟨0,36⟩⟩,
  ⟨19,1,⟨0,19⟩⟩,
  ⟨20,1,⟨0,20⟩⟩,
  ⟨21,1,⟨0,21⟩⟩,
  ⟨64,3,⟨0,24⟩⟩,
  ⟨12,0,⟨0,43⟩⟩,
  ⟨3,1,⟨0,17⟩⟩,
  ⟨6,7,⟨0,48⟩⟩,
  ⟨10,3,⟨0,24⟩⟩,
  ⟨10,1,⟨0,17⟩⟩,
  ⟨5,3,⟨0,24⟩⟩,
  ⟨6,14,⟨0,79⟩⟩,
  ⟨34,5,⟨0,23⟩⟩,
  ⟨4,3,⟨0,24⟩⟩,
  ⟨6,3,⟨0,24⟩⟩,
  ⟨5,3,⟨0,31⟩⟩,
  ⟨7,1,⟨0,13⟩⟩,
  ⟨9,5,⟨0,22⟩⟩,
  ⟨2,3,⟨0,31⟩⟩,
  ⟨8,1,⟨0,8⟩⟩,
  ⟨37,1,⟨0,37⟩⟩,
  ⟨38,3,⟨0,41⟩⟩,
  ⟨9,2,⟨0,43⟩⟩,
  ⟨3,3,⟨0,43⟩⟩,
  ⟨7,3,⟨0,43⟩⟩,
  ⟨11,4,⟨0,24⟩⟩,
  ⟨11,1,⟨0,84⟩⟩,
  ⟨6,3,⟨0,41⟩⟩,
  ⟨7,3,⟨0,41⟩⟩,
  ⟨36,0,⟨0,16⟩⟩,
  ⟨6,3,⟨0,39⟩⟩,
  ⟨10,0,⟨0,13⟩⟩,
  ⟨4,3,⟨0,39⟩⟩,
  ⟨10,4,⟨0,41⟩⟩,
  ⟨5,3,⟨0,17⟩⟩,
  ⟨2,3,⟨0,17⟩⟩,
  ⟨3,6,⟨0,24⟩⟩,
  ⟨7,3,⟨0,14⟩⟩,
  ⟨2,3,⟨0,14⟩⟩,
  ⟨8,2,⟨0,16⟩⟩,
  ⟨7,3,⟨0,12⟩⟩,
  ⟨11,2,⟨0,13⟩⟩,
  ⟨11,5,⟨0,41⟩⟩,
  ⟨6,3,⟨0,84⟩⟩,
  ⟨4,3,⟨0,84⟩⟩,
  ⟨5,7,⟨0,24⟩⟩,
  ⟨2,3,⟨0,44⟩⟩,
  ⟨4,3,⟨0,44⟩⟩,
  ⟨9,1,⟨0,38⟩⟩,
  ⟨3,3,⟨0,57⟩⟩,
  ⟨6,3,⟨0,21⟩⟩,
  ⟨4,3,⟨0,19⟩⟩,
  ⟨5,3,⟨0,34⟩⟩]
def init : Row := ⟨1,0,⟨1,58⟩⟩
theorem checked : rows.all (rowOK d tick finish rows) = true := by decide +kernel
def stage (w : Bits) : Z0 := ⟨1,[z,o],w⟩
def good (c : Z0) : Prop := ∃ w, c=stage w ∧ d.ok (d.run 1 w)=true
theorem wrap (R : Bits) : run0 table 11 ⟨1,[o],[z]++R⟩ = some (stage ([o,o]++R)) := rfl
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
  exact ⟨n+11,stage ([o,o]++tail),by omega,⟨_,rfl,hg⟩,join0 hn (wrap tail)⟩
theorem first : run0 table 10 ⟨0,[],[]⟩ = some (stage [o,o,o]) := by decide +kernel
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_invariant table good 10 (stage [o,o,o]) first ⟨_,rfl,by decide +kernel⟩ closed m hm
#print axioms never
end BB6Coverage.Agent16.Raw44Scan155
