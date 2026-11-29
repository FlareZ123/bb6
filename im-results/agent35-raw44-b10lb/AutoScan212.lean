import ScanRules
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent35.AutoScan212
open BB6Coverage Agent31Pump ScanInvariant ScanRules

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
  | 5,false => some (some ⟨true,false,0⟩)
  | 5,true => some (some ⟨true,false,3⟩)
  | _,_ => none
theorem rule00 (w : Bits) : Scan table ([z,z]++w) ([o,o,o]++w) := by
  intro L; exact ⟨5,rfl⟩
theorem rule01 (w out : Bits) (h : Scan table ([o]++w) out) : Scan table ([z,o]++w) ([z]++out) :=
  recRule table [z,o] [o] [o] [z] 3 1 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule1100 (w out : Bits) (h : Scan table ([]++w) out) : Scan table ([o,o,z,z]++w) ([z,o,o,o]++out) :=
  recRule table [o,o,z,z] [] [o,o,z,o] [z,o,o,o] 4 8 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule1101 (w out : Bits) (h : Scan table ([z,z,z]++w) out) : Scan table ([o,o,z,o]++w) ([z]++out) :=
  recRule table [o,o,z,o] [z,z,z] [o] [z] 7 1 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule1110 (w out : Bits) (h : Scan table ([z,o,o]++w) out) : Scan table ([o,o,o,z]++w) ([z]++out) :=
  recRule table [o,o,o,z] [z,o,o] [o] [z] 9 1 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule1111 (w out : Bits) (h : Scan table ([z,o,o]++w) out) : Scan table ([o,o,o,o]++w) ([z]++out) :=
  recRule table [o,o,o,o] [z,o,o] [o] [z] 7 1 (by intro L R; rfl) (by intro L R; rfl) w out h
def buf : Nat → Bits
  | 0 => []
  | 2 => [z]
  | 3 => [o]
  | 4 => [o,o]
  | 5 => [o,o,z]
  | 6 => [o,o,o]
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
  | 6,false => some (4,[z,z])
  | 6,true => some (4,[z,z])
  | _,_ => none
def finishCore : Finish := fun s => match s with
  | 0 => some [o,o,o]
  | 1 => some []
  | 2 => some [o,o,o]
  | 4 => some [z,o,o,o,o,o,o]
  | 5 => some [z,o,o,o,o,o,o]
  | 6 => some [z,z,z,o,o,o,o,o,o]
  | _ => none
def tick : Tick := fun s b => if s < 7 then tickCore s b else none
def finish : Finish := fun s => if s < 7 then finishCore s else none
theorem tick_sound : ∀ s b t u w v, tick s b = some (t,u) → sem t w v → sem s (b::w) (u++v) := by
  intro s b t u w v h hs
  have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ 7 ≤ s := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|hlarge
  all_goals try (simp only [tick,show ¬s < 7 by omega,if_false] at h)
  all_goals cases b <;> simp [tick,tickCore] at h
  all_goals try (obtain ⟨rfl,rfl⟩ := h)
  · exact hs
  · exact hs
  · change v=w at hs; subst v; rfl
  · change v=w at hs; subst v; rfl
  · change v=w at hs; subst v; change Scan table ([z,z]++w) ([o,o,o]++w); exact rule00 ([]++w)
  · change Scan table ([o]++w) v at hs; change Scan table ([z,o]++w) ([z]++v); exact rule01 ([]++w) ([]++v) (by exact hs)
  · exact hs
  · exact hs
  · exact hs
  · change Scan table ([]++w) v at hs; change Scan table ([o,o,z,z]++w) ([z,o,o,o]++v); exact rule1100 ([]++w) ([]++v) (by exact hs)
  · change v=w at hs; subst v; change Scan table ([o,o,z,o]++w) ([z,o,o,o,z]++w); exact rule1101 ([]++w) ([o,o,o,z]++w) (rule00 ([z]++w))
  · change Scan table ([o,o]++w) v at hs; change Scan table ([o,o,o,z]++w) ([z,z]++v); exact rule1110 ([]++w) ([z]++v) (rule01 ([o]++w) ([]++v) (by exact hs))
  · change Scan table ([o,o]++w) v at hs; change Scan table ([o,o,o,o]++w) ([z,z]++v); exact rule1111 ([]++w) ([z]++v) (rule01 ([o]++w) ([]++v) (by exact hs))
theorem finish_sound : ∀ s v, finish s = some v → sem s [] v := by
  intro s v h
  have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ 7 ≤ s := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|hlarge
  all_goals try (simp only [finish,show ¬s < 7 by omega,if_false] at h)
  all_goals simp [finish,finishCore] at h
  all_goals subst v
  · intro L; exact ⟨5,rfl⟩
  · rfl
  · intro L; exact ⟨5,rfl⟩
  · intro L; exact ⟨17,rfl⟩
  · intro L; exact ⟨17,rfl⟩
  · intro L; exact ⟨31,rfl⟩
def d : DFA := ⟨#[(0,0),(2,102),(0,6),(0,4),(0,5),(0,2),(0,7),(0,0),(13,0),(0,14),(15,0),(0,16),(0,17),(18,0),(19,0),(20,0),(0,21),(0,22),(23,0),(24,0),(25,0),(26,27),(24,28),(0,3),(8,0),(29,0),(30,0),(0,31),(0,32),(33,0),(34,0),(0,35),(0,36),(37,38),(39,40),(41,0),(42,0),(46,0),(0,47),(48,0),(0,49),(50,0),(51,0),(24,52),(53,0),(0,54),(0,62),(0,63),(0,66),(0,67),(68,0),(73,0),(0,9),(10,11),(0,12),(76,0),(0,77),(78,0),(14,0),(79,0),(0,80),(81,0),(0,82),(0,83),(84,0),(85,0),(0,86),(87,88),(89,0),(0,90),(91,0),(92,93),(0,23),(80,0),(0,94),(95,96),(0,74),(0,75),(58,3),(55,56),(57,0),(70,0),(0,71),(0,72),(61,62),(97,0),(0,98),(99,0),(0,100),(64,38),(0,101),(58,0),(59,0),(0,60),(0,43),(44,0),(0,45),(135,0),(0,136),(137,0),(0,138),(0,139),(0,106),(65,66),(0,69),(73,62),(107,134),(108,3),(109,0),(110,0),(111,0),(112,0),(8,113),(0,114),(0,115),(116,128),(117,0),(118,0),(119,123),(120,0),(0,121),(0,122),(0,19),(0,124),(0,125),(95,126),(0,127),(0,120),(0,129),(0,13),(0,89),(103,0),(0,104),(105,0),(0,140),(64,0),(0,130),(131,40),(41,132),(133,38),(0,141),(3,142),(0,143),(0,144),(145,0),(146,0),(8,147),(0,148),(0,149),(150,128),(151,0),(152,0),(119,56)], #[false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]⟩
def rows : List Row := [⟨1,0,⟨1,106⟩⟩,⟨2,2,⟨1,106⟩⟩,⟨102,3,⟨1,106⟩⟩,⟨6,3,⟨0,106⟩⟩,⟨106,4,⟨1,106⟩⟩,⟨7,4,⟨0,106⟩⟩,⟨107,5,⟨1,106⟩⟩,⟨134,6,⟨1,106⟩⟩,⟨108,0,⟨0,141⟩⟩,⟨3,1,⟨0,3⟩⟩,⟨140,4,⟨0,107⟩⟩,⟨109,2,⟨0,141⟩⟩,⟨4,1,⟨0,4⟩⟩,⟨141,6,⟨0,107⟩⟩,⟨110,1,⟨0,144⟩⟩,⟨5,1,⟨0,5⟩⟩,⟨3,4,⟨0,109⟩⟩,⟨142,4,⟨0,109⟩⟩,⟨111,1,⟨0,145⟩⟩,⟨2,1,⟨0,2⟩⟩,⟨4,6,⟨0,109⟩⟩,⟨143,6,⟨0,109⟩⟩,⟨112,1,⟨0,146⟩⟩,⟨6,1,⟨0,6⟩⟩,⟨5,4,⟨0,111⟩⟩,⟨144,4,⟨0,111⟩⟩,⟨8,1,⟨0,8⟩⟩,⟨113,1,⟨0,147⟩⟩,⟨7,1,⟨0,7⟩⟩,⟨2,6,⟨0,111⟩⟩,⟨145,5,⟨0,111⟩⟩,⟨13,1,⟨0,13⟩⟩,⟨114,1,⟨0,148⟩⟩,⟨6,4,⟨0,8⟩⟩,⟨146,0,⟨0,115⟩⟩,⟨18,1,⟨0,18⟩⟩,⟨115,1,⟨0,149⟩⟩,⟨7,6,⟨0,8⟩⟩,⟨8,2,⟨0,115⟩⟩,⟨147,3,⟨0,115⟩⟩,⟨23,1,⟨0,23⟩⟩,⟨116,1,⟨0,150⟩⟩,⟨128,1,⟨0,128⟩⟩,⟨148,4,⟨0,115⟩⟩,⟨117,1,⟨0,151⟩⟩,⟨129,1,⟨0,129⟩⟩,⟨149,6,⟨0,115⟩⟩,⟨118,1,⟨0,152⟩⟩,⟨150,4,⟨0,117⟩⟩,⟨128,4,⟨0,117⟩⟩,⟨119,1,⟨0,119⟩⟩,⟨123,1,⟨0,56⟩⟩,⟨151,5,⟨0,117⟩⟩,⟨129,6,⟨0,117⟩⟩,⟨120,1,⟨0,120⟩⟩,⟨124,1,⟨0,77⟩⟩,⟨152,0,⟨0,125⟩⟩,⟨13,4,⟨0,119⟩⟩,⟨121,1,⟨0,121⟩⟩,⟨125,1,⟨0,75⟩⟩,⟨119,2,⟨0,125⟩⟩,⟨56,3,⟨0,125⟩⟩,⟨18,5,⟨0,119⟩⟩,⟨122,1,⟨0,122⟩⟩,⟨95,1,⟨0,95⟩⟩,⟨126,1,⟨0,96⟩⟩,⟨77,4,⟨0,125⟩⟩,⟨23,0,⟨0,19⟩⟩,⟨19,1,⟨0,19⟩⟩,⟨44,1,⟨0,44⟩⟩,⟨127,1,⟨0,45⟩⟩,⟨75,6,⟨0,125⟩⟩,⟨3,3,⟨0,19⟩⟩,⟨24,1,⟨0,24⟩⟩,⟨53,1,⟨0,53⟩⟩,⟨120,1,⟨0,54⟩⟩,⟨95,4,⟨0,44⟩⟩,⟨96,4,⟨0,44⟩⟩,⟨4,4,⟨0,19⟩⟩,⟨10,1,⟨0,10⟩⟩,⟨11,1,⟨0,11⟩⟩,⟨121,1,⟨0,12⟩⟩,⟨44,5,⟨0,44⟩⟩,⟨45,6,⟨0,44⟩⟩,⟨5,6,⟨0,19⟩⟩,⟨15,1,⟨0,15⟩⟩,⟨16,1,⟨0,16⟩⟩,⟨122,1,⟨0,17⟩⟩,⟨53,0,⟨0,21⟩⟩,⟨54,4,⟨0,10⟩⟩,⟨2,4,⟨0,8⟩⟩,⟨20,1,⟨0,20⟩⟩,⟨21,1,⟨0,21⟩⟩,⟨19,1,⟨0,22⟩⟩,⟨10,2,⟨0,21⟩⟩,⟨11,3,⟨0,21⟩⟩,⟨12,6,⟨0,10⟩⟩,⟨6,6,⟨0,8⟩⟩,⟨25,1,⟨0,25⟩⟩,⟨26,1,⟨0,26⟩⟩,⟨27,1,⟨0,27⟩⟩,⟨15,1,⟨0,35⟩⟩,⟨16,4,⟨0,21⟩⟩,⟨17,4,⟨0,20⟩⟩,⟨7,4,⟨0,18⟩⟩,⟨29,1,⟨0,29⟩⟩,⟨30,1,⟨0,30⟩⟩,⟨31,1,⟨0,31⟩⟩,⟨20,1,⟨0,41⟩⟩,⟨21,6,⟨0,21⟩⟩,⟨22,6,⟨0,20⟩⟩,⟨33,1,⟨0,33⟩⟩,⟨34,1,⟨0,34⟩⟩,⟨35,1,⟨0,35⟩⟩,⟨25,1,⟨0,50⟩⟩,⟨26,4,⟨0,30⟩⟩,⟨27,4,⟨0,30⟩⟩,⟨24,4,⟨0,29⟩⟩,⟨28,4,⟨0,29⟩⟩,⟨37,1,⟨0,37⟩⟩,⟨38,1,⟨0,38⟩⟩,⟨39,1,⟨0,39⟩⟩,⟨40,1,⟨0,40⟩⟩,⟨41,1,⟨0,41⟩⟩,⟨29,1,⟨0,68⟩⟩,⟨30,5,⟨0,30⟩⟩,⟨31,6,⟨0,30⟩⟩,⟨8,5,⟨0,29⟩⟩,⟨32,6,⟨0,29⟩⟩,⟨46,1,⟨0,46⟩⟩,⟨47,1,⟨0,47⟩⟩,⟨48,1,⟨0,48⟩⟩,⟨49,1,⟨0,49⟩⟩,⟨50,1,⟨0,50⟩⟩,⟨33,1,⟨0,89⟩⟩,⟨34,0,⟨0,67⟩⟩,⟨35,4,⟨0,39⟩⟩,⟨13,0,⟨0,63⟩⟩,⟨36,4,⟨0,37⟩⟩,⟨62,1,⟨0,62⟩⟩,⟨63,1,⟨0,63⟩⟩,⟨66,1,⟨0,66⟩⟩,⟨67,1,⟨0,67⟩⟩,⟨68,1,⟨0,68⟩⟩,⟨37,1,⟨0,64⟩⟩,⟨39,2,⟨0,67⟩⟩,⟨40,3,⟨0,67⟩⟩,⟨41,5,⟨0,39⟩⟩,⟨18,2,⟨0,63⟩⟩,⟨42,5,⟨0,37⟩⟩,⟨82,1,⟨0,82⟩⟩,⟨83,1,⟨0,83⟩⟩,⟨86,1,⟨0,86⟩⟩,⟨87,1,⟨0,87⟩⟩,⟨88,1,⟨0,88⟩⟩,⟨89,1,⟨0,89⟩⟩,⟨46,1,⟨0,84⟩⟩,⟨48,1,⟨0,138⟩⟩,⟨49,4,⟨0,67⟩⟩,⟨50,0,⟨0,98⟩⟩,⟨51,0,⟨0,71⟩⟩,⟨71,1,⟨0,71⟩⟩,⟨72,1,⟨0,72⟩⟩,⟨98,1,⟨0,98⟩⟩,⟨99,1,⟨0,99⟩⟩,⟨100,1,⟨0,100⟩⟩,⟨64,1,⟨0,64⟩⟩,⟨66,1,⟨0,132⟩⟩,⟨67,6,⟨0,67⟩⟩,⟨68,2,⟨0,98⟩⟩,⟨73,2,⟨0,71⟩⟩,⟨92,1,⟨0,92⟩⟩,⟨93,1,⟨0,93⟩⟩,⟨136,1,⟨0,136⟩⟩,⟨137,1,⟨0,137⟩⟩,⟨138,1,⟨0,138⟩⟩,⟨84,1,⟨0,84⟩⟩,⟨86,1,⟨0,104⟩⟩,⟨87,4,⟨0,99⟩⟩,⟨88,4,⟨0,99⟩⟩,⟨80,1,⟨0,80⟩⟩,⟨59,1,⟨0,59⟩⟩,⟨60,1,⟨0,60⟩⟩,⟨130,1,⟨0,130⟩⟩,⟨131,1,⟨0,131⟩⟩,⟨132,1,⟨0,132⟩⟩,⟨61,1,⟨0,61⟩⟩,⟨98,1,⟨0,69⟩⟩,⟨99,5,⟨0,99⟩⟩,⟨100,6,⟨0,99⟩⟩,⟨57,1,⟨0,57⟩⟩,⟨79,1,⟨0,79⟩⟩,⟨103,1,⟨0,103⟩⟩,⟨104,1,⟨0,104⟩⟩,⟨81,1,⟨0,81⟩⟩,⟨136,1,⟨0,90⟩⟩,⟨137,0,⟨0,67⟩⟩,⟨138,4,⟨0,131⟩⟩,⟨78,1,⟨0,78⟩⟩,⟨55,1,⟨0,55⟩⟩,⟨56,1,⟨0,56⟩⟩,⟨65,1,⟨0,65⟩⟩,⟨69,1,⟨0,69⟩⟩,⟨70,1,⟨0,70⟩⟩,⟨130,1,⟨0,101⟩⟩,⟨131,2,⟨0,67⟩⟩,⟨41,5,⟨0,131⟩⟩,⟨132,6,⟨0,131⟩⟩,⟨58,1,⟨0,58⟩⟩,⟨76,1,⟨0,76⟩⟩,⟨77,1,⟨0,77⟩⟩,⟨85,1,⟨0,85⟩⟩,⟨90,1,⟨0,90⟩⟩,⟨91,1,⟨0,91⟩⟩,⟨89,1,⟨0,139⟩⟩,⟨103,1,⟨0,138⟩⟩,⟨104,4,⟨0,65⟩⟩,⟨14,1,⟨0,14⟩⟩,⟨74,1,⟨0,74⟩⟩,⟨75,1,⟨0,75⟩⟩,⟨97,1,⟨0,97⟩⟩,⟨101,1,⟨0,101⟩⟩,⟨64,1,⟨0,133⟩⟩,⟨65,1,⟨0,41⟩⟩,⟨69,6,⟨0,65⟩⟩,⟨94,1,⟨0,94⟩⟩,⟨96,1,⟨0,96⟩⟩,⟨135,1,⟨0,135⟩⟩,⟨139,1,⟨0,139⟩⟩,⟨84,1,⟨0,105⟩⟩,⟨85,1,⟨0,50⟩⟩,⟨90,4,⟨0,97⟩⟩,⟨43,1,⟨0,43⟩⟩,⟨45,1,⟨0,45⟩⟩,⟨133,1,⟨0,133⟩⟩,⟨61,1,⟨0,73⟩⟩,⟨97,1,⟨0,68⟩⟩,⟨101,6,⟨0,97⟩⟩,⟨52,1,⟨0,52⟩⟩,⟨54,1,⟨0,54⟩⟩,⟨105,1,⟨0,105⟩⟩,⟨81,1,⟨0,80⟩⟩,⟨135,1,⟨0,89⟩⟩,⟨139,4,⟨0,64⟩⟩,⟨9,1,⟨0,9⟩⟩,⟨12,1,⟨0,12⟩⟩,⟨73,1,⟨0,73⟩⟩,⟨70,1,⟨0,57⟩⟩,⟨133,5,⟨0,64⟩⟩,⟨38,6,⟨0,64⟩⟩,⟨17,1,⟨0,17⟩⟩,⟨91,1,⟨0,78⟩⟩,⟨105,0,⟨0,71⟩⟩,⟨47,4,⟨0,61⟩⟩,⟨22,1,⟨0,22⟩⟩,⟨62,3,⟨0,71⟩⟩,⟨63,6,⟨0,61⟩⟩,⟨28,1,⟨0,28⟩⟩,⟨82,4,⟨0,71⟩⟩,⟨83,4,⟨0,70⟩⟩,⟨32,1,⟨0,32⟩⟩,⟨71,6,⟨0,71⟩⟩,⟨72,6,⟨0,70⟩⟩,⟨36,1,⟨0,36⟩⟩,⟨92,4,⟨0,59⟩⟩,⟨93,4,⟨0,59⟩⟩,⟨23,4,⟨0,58⟩⟩,⟨42,1,⟨0,42⟩⟩,⟨59,5,⟨0,59⟩⟩,⟨60,6,⟨0,59⟩⟩,⟨3,6,⟨0,58⟩⟩,⟨51,1,⟨0,51⟩⟩,⟨79,0,⟨0,75⟩⟩,⟨80,4,⟨0,55⟩⟩,⟨55,2,⟨0,75⟩⟩,⟨56,3,⟨0,75⟩⟩,⟨57,5,⟨0,55⟩⟩,⟨76,1,⟨0,54⟩⟩,⟨77,4,⟨0,75⟩⟩,⟨78,0,⟨0,43⟩⟩,⟨74,1,⟨0,12⟩⟩,⟨75,6,⟨0,75⟩⟩,⟨58,2,⟨0,43⟩⟩,⟨3,3,⟨0,43⟩⟩,⟨94,1,⟨0,17⟩⟩,⟨4,4,⟨0,43⟩⟩,⟨43,1,⟨0,22⟩⟩,⟨5,6,⟨0,43⟩⟩,⟨52,1,⟨0,28⟩⟩,⟨9,1,⟨0,32⟩⟩,⟨14,1,⟨0,36⟩⟩,⟨19,1,⟨0,42⟩⟩,⟨24,1,⟨0,51⟩⟩,⟨8,1,⟨0,73⟩⟩,⟨13,1,⟨0,80⟩⟩,⟨18,1,⟨0,57⟩⟩,⟨23,1,⟨0,78⟩⟩]
def init : Row := ⟨1,0,⟨1,106⟩⟩
theorem checked : rows.all (rowOK d tick finish rows) = true := by decide +kernel

def stage (w : Bits) : Z0 := ⟨1,[z,o,o],w⟩
def good (c : Z0) : Prop := ∃ w, c=stage w ∧ d.ok (d.run 1 w)=true

theorem wrap (R : Bits) : run0 table 19 ⟨1,[o,o],[z]++R⟩ = some (stage ([o,o]++R)) := rfl

theorem closed (c : Z0) (hc : good c) : ∃ k t, 0 < k ∧ good t ∧ run0 table k c = some t := by
  obtain ⟨w,rfl,hw⟩ := hc
  obtain ⟨v,out,hs,he,hskip,hacc⟩ := invariant d tick finish rows sem tick_sound finish_sound
    (by decide +kernel) (by decide +kernel) (by decide +kernel) checked init (by decide +kernel) w hw
  have he' : emit d ⟨1,d.run 1 [o,o]⟩ v = some out := he
  obtain ⟨tail,ht,hq⟩ := emit_n d 1 (d.run 1 [o,o]) v out he' hskip
  change v = [z]++tail at ht
  rw [ht] at hs
  have hg : d.ok (d.run 1 ([o,o]++tail)) = true := by rw [DFA.run_append,← hq]; exact hacc
  obtain ⟨n,hn⟩ := hs [o,o]
  exact ⟨n+19,stage ([o,o]++tail),by omega,⟨_,rfl,hg⟩,join0 hn (wrap tail)⟩

theorem first : run0 table 19 ⟨0,[],[]⟩ = some (stage [z,o,o]) := by decide +kernel

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_invariant table good 19 (stage [z,o,o]) first ⟨_,rfl,by decide +kernel⟩ closed m hm
#print axioms never
end BB6Coverage.Agent35.AutoScan212
