import ScanRules
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Scan678
open BB6Coverage Agent31Pump BB6Coverage.Agent35.ScanInvariant BB6Coverage.Agent35.ScanRules

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,false => some (some ⟨false,true,5⟩)
  | 4,true => some (some ⟨true,true,2⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | _,_ => none
theorem rule1110000 (w out : Bits) (h : Scan table ([]++w) out) : Scan table ([o,o,o,z,z,z,z]++w) ([z,z,z,z,o,o,o]++out) :=
  recRule table [o,o,o,z,z,z,z] [] [o,o,z,o,o,o,o] [z,z,z,z,o,o,o] 7 11 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule00 (w : Bits) : Scan table ([z,z]++w) ([o,o,o]++w) := by
  intro L; exact ⟨5,rfl⟩
theorem rule11111100 (w : Bits) : Scan table ([o,o,o,o,o,o,z,z]++w) ([z,z,z,z,z,z,o,o,o]++w) := by
  intro L; exact ⟨17,rfl⟩
theorem rule11111101 (w out : Bits) (h : Scan table ([o]++w) out) : Scan table ([o,o,o,o,o,o,z,o]++w) ([z,z,z,z,z,z,z]++out) :=
  recRule table [o,o,o,o,o,o,z,o] [o] [o,o,o,o,o,o,o] [z,z,z,z,z,z,z] 9 7 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule1111111110000 (w out : Bits) (h : Scan table ([]++w) out) : Scan table ([o,o,o,o,o,o,o,o,o,z,z,z,z]++w) ([z,z,z,z,z,z,z,z,z,z,o,o,o]++out) :=
  recRule table [o,o,o,o,o,o,o,o,o,z,z,z,z] [] [o,o,z,o,o,o,o,o,o,o,o,o,o] [z,z,z,z,z,z,z,z,z,z,o,o,o] 13 17 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule1111111110001 (w out : Bits) (h : Scan table ([z,z,z]++w) out) : Scan table ([o,o,o,o,o,o,o,o,o,z,z,z,o]++w) ([z,z,z,z,z,z,z,z,z,z]++out) :=
  recRule table [o,o,o,o,o,o,o,o,o,z,z,z,o] [z,z,z] [o,o,o,o,o,o,o,o,o,o] [z,z,z,z,z,z,z,z,z,z] 16 10 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule1111111110011100 (w out : Bits) (h : Scan table ([z,z,z,o,o,o]++w) out) : Scan table ([o,o,o,o,o,o,o,o,o,z,z,o,o,o,z,z]++w) ([z,z,z,z,z,z,z,z,z,z]++out) :=
  recRule table [o,o,o,o,o,o,o,o,o,z,z,o,o,o,z,z] [z,z,z,o,o,o] [o,o,o,o,o,o,o,o,o,o] [z,z,z,z,z,z,z,z,z,z] 26 10 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule1111111110011101 (w out : Bits) (h : Scan table ([o]++w) out) : Scan table ([o,o,o,o,o,o,o,o,o,z,z,o,o,o,z,o]++w) ([z,z,z,z,z,z,z,z,z,z,o,o,o,z,z]++out) :=
  recRule table [o,o,o,o,o,o,o,o,o,z,z,o,o,o,z,o] [o] [o,o,o,o,z,o,o,o,o,o,o,o,o,o,o] [z,z,z,z,z,z,z,z,z,z,o,o,o,z,z] 21 19 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule01 (w out : Bits) (h : Scan table ([o]++w) out) : Scan table ([z,o]++w) ([z]++out) :=
  recRule table [z,o] [o] [o] [z] 3 1 (by intro L R; rfl) (by intro L R; rfl) w out h
def buf : Nat → Bits
  | 0 => []
  | 2 => [z]
  | 3 => [o]
  | 4 => [o,o]
  | 5 => [o,o,o]
  | 6 => [o,o,o,z]
  | 7 => [o,o,o,o]
  | 8 => [o,o,o,z,z]
  | 9 => [o,o,o,o,o]
  | 10 => [o,o,o,z,z,z]
  | 11 => [o,o,o,z,z,o]
  | 12 => [o,o,o,o,o,o]
  | 13 => [o,o,o,z,z,o,o]
  | 14 => [o,o,o,o,o,o,z]
  | 15 => [o,o,o,o,o,o,o]
  | 16 => [o,o,o,z,z,o,o,o]
  | 17 => [o,o,o,o,o,o,o,o]
  | 18 => [o,o,o,z,z,o,o,o,o]
  | 19 => [o,o,o,o,o,o,o,o,o]
  | 20 => [o,o,o,z,z,o,o,o,o,o]
  | 21 => [o,o,o,o,o,o,o,o,o,z]
  | 22 => [o,o,o,o,o,o,o,o,o,o]
  | 23 => [o,o,o,z,z,o,o,o,o,o,o]
  | 24 => [o,o,o,o,o,o,o,o,o,z,z]
  | 25 => [o,o,o,o,o,o,o,o,o,o,o]
  | 26 => [o,o,o,o,o,o,o,o,o,z,z,z]
  | 27 => [o,o,o,o,o,o,o,o,o,z,z,o]
  | 28 => [o,o,o,o,o,o,o,o,o,o,o,o]
  | 29 => [o,o,o,o,o,o,o,o,o,z,z,o,o]
  | 30 => [o,o,o,o,o,o,o,o,o,z,z,o,o,o]
  | 31 => [o,o,o,o,o,o,o,o,o,z,z,o,o,o,z]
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
  | 4,true => some (5,[])
  | 5,false => some (6,[])
  | 5,true => some (7,[])
  | 6,false => some (8,[])
  | 7,true => some (9,[])
  | 8,false => some (10,[])
  | 8,true => some (11,[])
  | 9,true => some (12,[])
  | 10,false => some (0,[z,z,z,z,o,o,o])
  | 11,true => some (13,[])
  | 12,false => some (14,[])
  | 12,true => some (15,[])
  | 13,true => some (16,[])
  | 14,false => some (1,[z,z,z,z,z,z,o,o,o])
  | 14,true => some (3,[z,z,z,z,z,z,z])
  | 15,true => some (17,[])
  | 16,true => some (18,[])
  | 17,true => some (19,[])
  | 18,true => some (20,[])
  | 19,false => some (21,[])
  | 19,true => some (22,[])
  | 20,true => some (23,[])
  | 21,false => some (24,[])
  | 22,true => some (25,[])
  | 24,false => some (26,[])
  | 24,true => some (27,[])
  | 25,true => some (28,[])
  | 26,false => some (0,[z,z,z,z,z,z,z,z,z,z,o,o,o])
  | 26,true => some (1,[z,z,z,z,z,z,z,z,z,z,o,o,o,z])
  | 27,true => some (29,[])
  | 29,true => some (30,[])
  | 30,false => some (31,[])
  | 31,false => some (1,[z,z,z,z,z,z,z,z,z,z,o,o,o,z,o,o,o])
  | 31,true => some (3,[z,z,z,z,z,z,z,z,z,z,o,o,o,z,z])
  | _,_ => none
def finishCore : Finish := fun s => match s with
  | 1 => some []
  | 5 => some [z,z,z,z,o,o,o,o,o,o]
  | 9 => some [z,z,z,z,z,z,o,o,o,o,o,o]
  | 12 => some [z,z,z,z,z,z,o,o,o]
  | 23 => some [z,z,z,z,o,o,o,z,z,z,z,z,o,o,o,o,o,o]
  | 28 => some [z,z,z,z,z,z,z,z,z,z,z,z,o,o,o]
  | _ => none
def tick : Tick := fun s b => if s < 32 then tickCore s b else none
def finish : Finish := fun s => if s < 32 then finishCore s else none
theorem tick_sound : ∀ s b t u w v, tick s b = some (t,u) → sem t w v → sem s (b::w) (u++v) := by
  intro s b t u w v h hs
  have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 ∨ s = 15 ∨ s = 16 ∨ s = 17 ∨ s = 18 ∨ s = 19 ∨ s = 20 ∨ s = 21 ∨ s = 22 ∨ s = 23 ∨ s = 24 ∨ s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 28 ∨ s = 29 ∨ s = 30 ∨ s = 31 ∨ 32 ≤ s := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hlarge
  all_goals try (simp only [tick,show ¬s < 32 by omega,if_false] at h)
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
  · exact hs
  · exact hs
  · exact hs
  · exact hs
  · exact hs
  · exact hs
  · change Scan table ([]++w) v at hs
    change Scan table ([o,o,o,z,z,z,z]++w) ([z,z,z,z,o,o,o]++v)
    exact rule1110000 ([]++w) ([]++v) (by exact hs)
  · exact hs
  · exact hs
  · exact hs
  · exact hs
  · change v=w at hs; subst v
    change Scan table ([o,o,o,o,o,o,z,z]++w) ([z,z,z,z,z,z,o,o,o]++w)
    exact rule11111100 ([]++w)
  · change Scan table ([o]++w) v at hs
    change Scan table ([o,o,o,o,o,o,z,o]++w) ([z,z,z,z,z,z,z]++v)
    exact rule11111101 ([]++w) ([]++v) (by exact hs)
  · exact hs
  · exact hs
  · exact hs
  · exact hs
  · exact hs
  · exact hs
  · exact hs
  · exact hs
  · exact hs
  · exact hs
  · exact hs
  · exact hs
  · change Scan table ([]++w) v at hs
    change Scan table ([o,o,o,o,o,o,o,o,o,z,z,z,z]++w) ([z,z,z,z,z,z,z,z,z,z,o,o,o]++v)
    exact rule1111111110000 ([]++w) ([]++v) (by exact hs)
  · change v=w at hs; subst v
    change Scan table ([o,o,o,o,o,o,o,o,o,z,z,z,o]++w) ([z,z,z,z,z,z,z,z,z,z,o,o,o,z]++w)
    exact rule1111111110001 ([]++w) ([o,o,o,z]++w) (by exact rule00 ([z]++w))
  · exact hs
  · exact hs
  · exact hs
  · change v=w at hs; subst v
    change Scan table ([o,o,o,o,o,o,o,o,o,z,z,o,o,o,z,z]++w) ([z,z,z,z,z,z,z,z,z,z,o,o,o,z,o,o,o]++w)
    exact rule1111111110011100 ([]++w) ([o,o,o,z,o,o,o]++w) (by exact rule00 ([z,o,o,o]++w))
  · change Scan table ([o]++w) v at hs
    change Scan table ([o,o,o,o,o,o,o,o,o,z,z,o,o,o,z,o]++w) ([z,z,z,z,z,z,z,z,z,z,o,o,o,z,z]++v)
    exact rule1111111110011101 ([]++w) ([]++v) (by exact hs)
theorem finish_sound : ∀ s v, finish s = some v → sem s [] v := by
  intro s v h
  have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 ∨ s = 15 ∨ s = 16 ∨ s = 17 ∨ s = 18 ∨ s = 19 ∨ s = 20 ∨ s = 21 ∨ s = 22 ∨ s = 23 ∨ s = 24 ∨ s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 28 ∨ s = 29 ∨ s = 30 ∨ s = 31 ∨ 32 ≤ s := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hlarge
  all_goals try (simp only [finish,show ¬s < 32 by omega,if_false] at h)
  all_goals simp [finish,finishCore] at h
  all_goals subst v
  · rfl
  · intro L; exact ⟨23,rfl⟩
  · intro L; exact ⟨27,rfl⟩
  · intro L; exact ⟨17,rfl⟩
  · intro L; exact ⟨47,rfl⟩
  · intro L; exact ⟨29,rfl⟩
def d : DFA := ⟨#[(0,0),(0,92),(0,0),(9,10),(0,11),(0,12),(0,13),(14,0),(0,10),(15,0),(0,5),(0,16),(0,6),(0,2),(3,17),(18,0),(19,20),(0,21),(22,0),(23,0),(0,24),(0,31),(25,0),(32,0),(0,9),(33,0),(34,35),(0,36),(3,4),(7,0),(0,8),(37,20),(41,0),(12,0),(46,0),(0,47),(0,49),(54,0),(8,0),(0,60),(61,0),(62,63),(38,39),(40,10),(64,0),(0,44),(65,27),(0,66),(67,0),(68,0),(69,0),(0,70),(50,0),(0,51),(71,0),(72,0),(0,30),(0,73),(55,56),(0,57),(0,58),(38,59),(74,0),(0,75),(52,53),(76,0),(77,78),(8,79),(80,0),(81,10),(82,13),(83,0),(84,0),(85,56),(12,86),(0,87),(48,0),(88,0),(0,89),(0,45),(90,79),(42,0),(43,0),(91,35),(28,0),(29,0),(0,103),(77,104),(93,0),(0,122),(12,10),(94,0),(0,95),(26,0),(12,27),(0,98),(0,94),(76,6),(99,13),(100,0),(101,0),(102,0),(38,105),(0,18),(0,96),(0,106),(0,107),(108,56),(109,0),(110,0),(111,0),(112,113),(9,0),(0,114),(0,115),(116,20),(117,0),(118,0),(119,0),(120,35),(121,0),(0,27),(97,27)], #[false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]⟩
def rows : List Row := [
  ⟨1,0,⟨0,98⟩⟩,
  ⟨92,3,⟨0,98⟩⟩,
  ⟨95,4,⟨0,98⟩⟩,
  ⟨98,5,⟨0,98⟩⟩,
  ⟨99,6,⟨0,98⟩⟩,
  ⟨13,7,⟨0,98⟩⟩,
  ⟨100,8,⟨0,98⟩⟩,
  ⟨2,9,⟨0,98⟩⟩,
  ⟨101,10,⟨0,98⟩⟩,
  ⟨102,0,⟨0,107⟩⟩,
  ⟨38,2,⟨0,107⟩⟩,
  ⟨105,3,⟨0,107⟩⟩,
  ⟨8,1,⟨0,8⟩⟩,
  ⟨106,4,⟨0,107⟩⟩,
  ⟨10,1,⟨0,10⟩⟩,
  ⟨107,5,⟨0,107⟩⟩,
  ⟨5,1,⟨0,5⟩⟩,
  ⟨108,6,⟨0,107⟩⟩,
  ⟨56,7,⟨0,107⟩⟩,
  ⟨12,1,⟨0,12⟩⟩,
  ⟨109,8,⟨0,107⟩⟩,
  ⟨30,9,⟨0,107⟩⟩,
  ⟨6,1,⟨0,6⟩⟩,
  ⟨110,10,⟨0,107⟩⟩,
  ⟨8,12,⟨0,107⟩⟩,
  ⟨13,1,⟨0,13⟩⟩,
  ⟨111,0,⟨0,115⟩⟩,
  ⟨10,15,⟨0,107⟩⟩,
  ⟨2,1,⟨0,2⟩⟩,
  ⟨112,2,⟨0,115⟩⟩,
  ⟨113,3,⟨0,115⟩⟩,
  ⟨5,17,⟨0,107⟩⟩,
  ⟨9,1,⟨0,9⟩⟩,
  ⟨114,4,⟨0,115⟩⟩,
  ⟨12,19,⟨0,107⟩⟩,
  ⟨15,1,⟨0,15⟩⟩,
  ⟨115,5,⟨0,115⟩⟩,
  ⟨6,22,⟨0,107⟩⟩,
  ⟨18,1,⟨0,18⟩⟩,
  ⟨116,6,⟨0,115⟩⟩,
  ⟨20,7,⟨0,115⟩⟩,
  ⟨13,25,⟨0,107⟩⟩,
  ⟨22,1,⟨0,22⟩⟩,
  ⟨117,8,⟨0,115⟩⟩,
  ⟨24,9,⟨0,115⟩⟩,
  ⟨2,28,⟨0,107⟩⟩,
  ⟨25,1,⟨0,25⟩⟩,
  ⟨118,10,⟨0,115⟩⟩,
  ⟨9,12,⟨0,115⟩⟩,
  ⟨33,1,⟨0,33⟩⟩,
  ⟨119,0,⟨0,66⟩⟩,
  ⟨15,14,⟨0,115⟩⟩,
  ⟨120,2,⟨0,66⟩⟩,
  ⟨35,3,⟨0,66⟩⟩,
  ⟨18,1,⟨0,49⟩⟩,
  ⟨121,1,⟨0,122⟩⟩,
  ⟨47,4,⟨0,66⟩⟩,
  ⟨22,1,⟨0,68⟩⟩,
  ⟨27,1,⟨0,27⟩⟩,
  ⟨66,5,⟨0,66⟩⟩,
  ⟨25,1,⟨0,80⟩⟩,
  ⟨36,1,⟨0,36⟩⟩,
  ⟨77,6,⟨0,66⟩⟩,
  ⟨78,7,⟨0,66⟩⟩,
  ⟨33,1,⟨0,90⟩⟩,
  ⟨49,1,⟨0,49⟩⟩,
  ⟨88,8,⟨0,66⟩⟩,
  ⟨89,9,⟨0,66⟩⟩,
  ⟨68,1,⟨0,68⟩⟩,
  ⟨93,10,⟨0,66⟩⟩,
  ⟨122,12,⟨0,66⟩⟩,
  ⟨80,1,⟨0,80⟩⟩,
  ⟨26,0,⟨0,66⟩⟩,
  ⟨97,14,⟨0,66⟩⟩,
  ⟨27,15,⟨0,66⟩⟩,
  ⟨90,1,⟨0,90⟩⟩,
  ⟨79,1,⟨0,79⟩⟩,
  ⟨34,2,⟨0,66⟩⟩,
  ⟨76,1,⟨0,49⟩⟩,
  ⟨6,3,⟨0,65⟩⟩,
  ⟨36,17,⟨0,66⟩⟩,
  ⟨45,1,⟨0,45⟩⟩,
  ⟨46,1,⟨0,122⟩⟩,
  ⟨48,1,⟨0,68⟩⟩,
  ⟨13,4,⟨0,65⟩⟩,
  ⟨49,19,⟨0,66⟩⟩,
  ⟨44,1,⟨0,44⟩⟩,
  ⟨65,1,⟨0,97⟩⟩,
  ⟨67,1,⟨0,80⟩⟩,
  ⟨2,5,⟨0,65⟩⟩,
  ⟨68,21,⟨0,66⟩⟩,
  ⟨64,1,⟨0,64⟩⟩,
  ⟨76,1,⟨0,76⟩⟩,
  ⟨8,1,⟨0,90⟩⟩,
  ⟨80,24,⟨0,66⟩⟩,
  ⟨52,1,⟨0,52⟩⟩,
  ⟨53,1,⟨0,53⟩⟩,
  ⟨48,1,⟨0,48⟩⟩,
  ⟨90,26,⟨0,66⟩⟩,
  ⟨79,27,⟨0,66⟩⟩,
  ⟨50,1,⟨0,50⟩⟩,
  ⟨51,1,⟨0,51⟩⟩,
  ⟨67,1,⟨0,67⟩⟩,
  ⟨12,0,⟨0,44⟩⟩,
  ⟨10,1,⟨0,64⟩⟩,
  ⟨45,29,⟨0,66⟩⟩,
  ⟨69,1,⟨0,69⟩⟩,
  ⟨70,1,⟨0,70⟩⟩,
  ⟨6,3,⟨0,44⟩⟩,
  ⟨5,1,⟨0,53⟩⟩,
  ⟨44,30,⟨0,66⟩⟩,
  ⟨81,1,⟨0,81⟩⟩,
  ⟨82,1,⟨0,82⟩⟩,
  ⟨13,4,⟨0,44⟩⟩,
  ⟨12,1,⟨0,51⟩⟩,
  ⟨64,31,⟨0,66⟩⟩,
  ⟨42,1,⟨0,42⟩⟩,
  ⟨43,1,⟨0,43⟩⟩,
  ⟨2,5,⟨0,44⟩⟩,
  ⟨6,1,⟨0,70⟩⟩,
  ⟨52,1,⟨0,70⟩⟩,
  ⟨53,3,⟨0,52⟩⟩,
  ⟨38,1,⟨0,38⟩⟩,
  ⟨39,1,⟨0,39⟩⟩,
  ⟨40,1,⟨0,40⟩⟩,
  ⟨50,1,⟨0,82⟩⟩,
  ⟨51,4,⟨0,52⟩⟩,
  ⟨60,1,⟨0,60⟩⟩,
  ⟨61,1,⟨0,61⟩⟩,
  ⟨69,1,⟨0,43⟩⟩,
  ⟨70,5,⟨0,52⟩⟩,
  ⟨58,1,⟨0,58⟩⟩,
  ⟨59,1,⟨0,59⟩⟩,
  ⟨81,1,⟨0,40⟩⟩,
  ⟨82,6,⟨0,52⟩⟩,
  ⟨13,7,⟨0,52⟩⟩,
  ⟨55,1,⟨0,55⟩⟩,
  ⟨56,1,⟨0,56⟩⟩,
  ⟨57,1,⟨0,57⟩⟩,
  ⟨42,1,⟨0,61⟩⟩,
  ⟨43,8,⟨0,52⟩⟩,
  ⟨2,9,⟨0,52⟩⟩,
  ⟨72,1,⟨0,72⟩⟩,
  ⟨30,1,⟨0,30⟩⟩,
  ⟨73,1,⟨0,73⟩⟩,
  ⟨39,1,⟨0,59⟩⟩,
  ⟨40,10,⟨0,52⟩⟩,
  ⟨10,11,⟨0,52⟩⟩,
  ⟨84,1,⟨0,84⟩⟩,
  ⟨85,1,⟨0,85⟩⟩,
  ⟨60,1,⟨0,57⟩⟩,
  ⟨61,0,⟨0,58⟩⟩,
  ⟨5,13,⟨0,52⟩⟩,
  ⟨28,1,⟨0,28⟩⟩,
  ⟨29,1,⟨0,29⟩⟩,
  ⟨58,1,⟨0,73⟩⟩,
  ⟨38,2,⟨0,58⟩⟩,
  ⟨59,3,⟨0,58⟩⟩,
  ⟨12,16,⟨0,52⟩⟩,
  ⟨3,1,⟨0,3⟩⟩,
  ⟨4,1,⟨0,4⟩⟩,
  ⟨7,1,⟨0,7⟩⟩,
  ⟨55,1,⟨0,85⟩⟩,
  ⟨57,4,⟨0,58⟩⟩,
  ⟨6,18,⟨0,52⟩⟩,
  ⟨11,1,⟨0,11⟩⟩,
  ⟨14,1,⟨0,14⟩⟩,
  ⟨72,1,⟨0,29⟩⟩,
  ⟨73,5,⟨0,58⟩⟩,
  ⟨13,20,⟨0,52⟩⟩,
  ⟨16,1,⟨0,16⟩⟩,
  ⟨17,1,⟨0,17⟩⟩,
  ⟨84,1,⟨0,7⟩⟩,
  ⟨85,6,⟨0,58⟩⟩,
  ⟨56,7,⟨0,58⟩⟩,
  ⟨2,23,⟨0,52⟩⟩,
  ⟨19,1,⟨0,19⟩⟩,
  ⟨20,1,⟨0,20⟩⟩,
  ⟨21,1,⟨0,21⟩⟩,
  ⟨28,1,⟨0,14⟩⟩,
  ⟨29,8,⟨0,58⟩⟩,
  ⟨30,9,⟨0,58⟩⟩,
  ⟨23,1,⟨0,23⟩⟩,
  ⟨24,1,⟨0,24⟩⟩,
  ⟨31,1,⟨0,31⟩⟩,
  ⟨4,1,⟨0,17⟩⟩,
  ⟨7,10,⟨0,58⟩⟩,
  ⟨8,12,⟨0,58⟩⟩,
  ⟨32,1,⟨0,32⟩⟩,
  ⟨37,1,⟨0,37⟩⟩,
  ⟨11,1,⟨0,21⟩⟩,
  ⟨14,0,⟨0,16⟩⟩,
  ⟨10,15,⟨0,58⟩⟩,
  ⟨41,1,⟨0,41⟩⟩,
  ⟨54,1,⟨0,54⟩⟩,
  ⟨16,1,⟨0,31⟩⟩,
  ⟨3,2,⟨0,16⟩⟩,
  ⟨17,3,⟨0,16⟩⟩,
  ⟨5,17,⟨0,58⟩⟩,
  ⟨62,1,⟨0,62⟩⟩,
  ⟨63,1,⟨0,63⟩⟩,
  ⟨71,1,⟨0,71⟩⟩,
  ⟨19,1,⟨0,37⟩⟩,
  ⟨10,3,⟨0,19⟩⟩,
  ⟨21,4,⟨0,16⟩⟩,
  ⟨12,19,⟨0,58⟩⟩,
  ⟨74,1,⟨0,74⟩⟩,
  ⟨75,1,⟨0,75⟩⟩,
  ⟨83,1,⟨0,83⟩⟩,
  ⟨23,1,⟨0,54⟩⟩,
  ⟨5,4,⟨0,19⟩⟩,
  ⟨31,5,⟨0,16⟩⟩,
  ⟨6,22,⟨0,58⟩⟩,
  ⟨86,1,⟨0,86⟩⟩,
  ⟨87,1,⟨0,87⟩⟩,
  ⟨91,1,⟨0,91⟩⟩,
  ⟨35,1,⟨0,35⟩⟩,
  ⟨32,1,⟨0,71⟩⟩,
  ⟨12,5,⟨0,19⟩⟩,
  ⟨37,6,⟨0,16⟩⟩,
  ⟨20,7,⟨0,16⟩⟩,
  ⟨13,25,⟨0,58⟩⟩,
  ⟨103,1,⟨0,103⟩⟩,
  ⟨77,1,⟨0,77⟩⟩,
  ⟨104,1,⟨0,104⟩⟩,
  ⟨94,1,⟨0,94⟩⟩,
  ⟨47,1,⟨0,47⟩⟩,
  ⟨41,1,⟨0,83⟩⟩,
  ⟨6,7,⟨0,19⟩⟩,
  ⟨54,8,⟨0,16⟩⟩,
  ⟨24,9,⟨0,16⟩⟩,
  ⟨2,28,⟨0,58⟩⟩,
  ⟨88,1,⟨0,88⟩⟩,
  ⟨96,1,⟨0,96⟩⟩,
  ⟨66,1,⟨0,66⟩⟩,
  ⟨62,1,⟨0,91⟩⟩,
  ⟨63,1,⟨0,35⟩⟩,
  ⟨13,9,⟨0,19⟩⟩,
  ⟨71,10,⟨0,16⟩⟩,
  ⟨9,12,⟨0,16⟩⟩,
  ⟨93,1,⟨0,93⟩⟩,
  ⟨78,1,⟨0,78⟩⟩,
  ⟨74,1,⟨0,94⟩⟩,
  ⟨75,1,⟨0,47⟩⟩,
  ⟨2,12,⟨0,19⟩⟩,
  ⟨83,0,⟨0,87⟩⟩,
  ⟨15,14,⟨0,16⟩⟩,
  ⟨26,1,⟨0,26⟩⟩,
  ⟨89,1,⟨0,89⟩⟩,
  ⟨86,1,⟨0,27⟩⟩,
  ⟨87,1,⟨0,66⟩⟩,
  ⟨91,2,⟨0,87⟩⟩,
  ⟨35,3,⟨0,87⟩⟩,
  ⟨34,1,⟨0,34⟩⟩,
  ⟨122,1,⟨0,122⟩⟩,
  ⟨103,1,⟨0,36⟩⟩,
  ⟨104,1,⟨0,78⟩⟩,
  ⟨47,4,⟨0,87⟩⟩,
  ⟨46,1,⟨0,46⟩⟩,
  ⟨97,1,⟨0,97⟩⟩,
  ⟨96,1,⟨0,89⟩⟩,
  ⟨66,5,⟨0,87⟩⟩,
  ⟨65,1,⟨0,65⟩⟩,
  ⟨94,1,⟨0,122⟩⟩,
  ⟨77,6,⟨0,87⟩⟩,
  ⟨78,7,⟨0,87⟩⟩,
  ⟨12,1,⟨0,97⟩⟩,
  ⟨88,8,⟨0,87⟩⟩,
  ⟨89,9,⟨0,87⟩⟩,
  ⟨93,10,⟨0,87⟩⟩,
  ⟨122,12,⟨0,87⟩⟩,
  ⟨97,14,⟨0,87⟩⟩,
  ⟨27,15,⟨0,87⟩⟩,
  ⟨36,17,⟨0,87⟩⟩,
  ⟨49,19,⟨0,87⟩⟩,
  ⟨68,21,⟨0,87⟩⟩,
  ⟨80,24,⟨0,87⟩⟩,
  ⟨90,26,⟨0,87⟩⟩,
  ⟨79,27,⟨0,87⟩⟩,
  ⟨45,29,⟨0,87⟩⟩,
  ⟨44,30,⟨0,87⟩⟩,
  ⟨64,31,⟨0,87⟩⟩]
def init : Row := ⟨1,0,⟨0,98⟩⟩
theorem checked : rows.all (rowOK d tick finish rows) = true := by decide +kernel
def stage (w : Bits) : Z0 := ⟨1,[z,o,o,o,o,z,o,o,o,o],w⟩
def good (c : Z0) : Prop := ∃ w, c=stage w ∧ d.ok (d.run 1 w)=true
theorem wrap (R : Bits) : run0 table 67 ⟨1,[o,o,o,o,z,o,o,o,o],[]++R⟩ = some (stage ([o,o,o]++R)) := rfl
theorem closed (c : Z0) (hc : good c) : ∃ k t, 0 < k ∧ good t ∧ run0 table k c = some t := by
  obtain ⟨w,rfl,hw⟩ := hc
  obtain ⟨v,out,hs,he,hskip,hacc⟩ := invariant d tick finish rows sem tick_sound finish_sound
    (by decide +kernel) (by decide +kernel) (by decide +kernel) checked init (by decide +kernel) w hw
  have he' : emit d ⟨0,d.run 1 [o,o,o]⟩ v = some out := he
  obtain ⟨tail,ht,hq⟩ := emit_n d 0 (d.run 1 [o,o,o]) v out he' hskip
  change v = []++tail at ht
  rw [ht] at hs
  have hg : d.ok (d.run 1 ([o,o,o]++tail)) = true := by rw [DFA.run_append,← hq]; exact hacc
  obtain ⟨n,hn⟩ := hs [o,o,o,o,z,o,o,o,o]
  exact ⟨n+67,stage ([o,o,o]++tail),by omega,⟨_,rfl,hg⟩,join0 hn (wrap tail)⟩
theorem first : run0 table 78 ⟨0,[],[]⟩ = some (stage [o,o,o,o,o]) := by decide +kernel
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_invariant table good 78 (stage [o,o,o,o,o]) first ⟨_,rfl,by decide +kernel⟩ closed m hm
#print axioms never
end BB6Coverage.Agent16.Raw44Scan678
