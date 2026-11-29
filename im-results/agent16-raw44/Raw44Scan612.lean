import ScanRules
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Scan612
open BB6Coverage Agent31Pump BB6Coverage.Agent35.ScanInvariant BB6Coverage.Agent35.ScanRules

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,3⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,true => some (some ⟨false,true,5⟩)
  | 5,false => some (some ⟨false,true,1⟩)
  | 5,true => some (some ⟨true,true,0⟩)
  | _,_ => none
theorem rule00 (w : Bits) : Scan table ([z,z]++w) ([o,o,o]++w) := by
  intro L; exact ⟨5,rfl⟩
theorem rule1111 (w out : Bits) (h : Scan table ([o,o]++w) out) : Scan table ([o,o,o,o]++w) ([z,z]++out) :=
  recRule table [o,o,o,o] [o,o] [o,o] [z,z] 6 2 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule11100 (w out : Bits) (h : Scan table ([]++w) out) : Scan table ([o,o,o,z,z]++w) ([z,z,o,o,o]++out) :=
  recRule table [o,o,o,z,z] [] [o,o,z,o,o] [z,z,o,o,o] 5 9 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule1100001 (w out : Bits) (h : Scan table ([o,o]++w) out) : Scan table ([o,o,z,z,z,z,o]++w) ([z,z,o,o,o]++out) :=
  recRule table [o,o,z,z,z,z,o] [o,o] [o,o,z,o,o] [z,z,o,o,o] 15 9 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule1100011111111 (w out : Bits) (h : Scan table ([o,o]++w) out) : Scan table ([o,o,z,z,z,o,o,o,o,o,o,o,o]++w) ([z,z,z,z,o,o,o,o,o,o,z]++out) :=
  recRule table [o,o,z,z,z,o,o,o,o,o,o,o,o] [o,o] [o,o,o,o,o,o,o,z,z,o,o] [z,z,z,z,o,o,o,o,o,o,z] 25 33 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule11001110000 (w out : Bits) (h : Scan table ([o,o,o,o,o,o,o,o,o]++w) out) : Scan table ([o,o,z,z,o,o,o,z,z,z,z]++w) ([z,z]++out) :=
  recRule table [o,o,z,z,o,o,o,z,z,z,z] [o,o,o,o,o,o,o,o,o] [o,o] [z,z] 28 2 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule01 (w out : Bits) (h : Scan table ([o]++w) out) : Scan table ([z,o]++w) ([z]++out) :=
  recRule table [z,o] [o] [o] [z] 3 1 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule11000000 (w out : Bits) (h : Scan table ([]++w) out) : Scan table ([o,o,z,z,z,z,z,z]++w) ([z,z,o,o,o,o,o,o]++out) :=
  recRule table [o,o,z,z,z,z,z,z] [] [o,o,z,o,o,z,o,o] [z,z,o,o,o,o,o,o] 14 16 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule110011111111 (w out : Bits) (h : Scan table ([o,o]++w) out) : Scan table ([o,o,z,z,o,o,o,o,o,o,o,o]++w) ([z,z,z,z,o,o,o,o,o,o]++out) :=
  recRule table [o,o,z,z,o,o,o,o,o,o,o,o] [o,o] [o,o,o,o,o,o,z,z,o,o] [z,z,z,z,o,o,o,o,o,o] 22 32 (by intro L R; rfl) (by intro L R; rfl) w out h
def buf : Nat → Bits
  | 0 => []
  | 2 => [z]
  | 3 => [o]
  | 4 => [o,o]
  | 5 => [o,o,z]
  | 6 => [o,o,o]
  | 7 => [o,o,z,z]
  | 8 => [o,o,o,z]
  | 9 => [o,o,z,z,z]
  | 10 => [o,o,z,z,o]
  | 11 => [o,o,z,z,z,z]
  | 12 => [o,o,z,z,z,o]
  | 13 => [o,o,z,z,o,o]
  | 14 => [o,o,z,z,z,z,z]
  | 15 => [o,o,z,z,z,o,o]
  | 16 => [o,o,z,z,o,o,o]
  | 17 => [o,o,z,z,z,o,o,o]
  | 18 => [o,o,z,z,o,o,o,z]
  | 19 => [o,o,z,z,o,o,o,o]
  | 20 => [o,o,z,z,z,o,o,o,o]
  | 21 => [o,o,z,z,o,o,o,z,z]
  | 22 => [o,o,z,z,o,o,o,o,o]
  | 23 => [o,o,z,z,z,o,o,o,o,o]
  | 24 => [o,o,z,z,o,o,o,z,z,z]
  | 25 => [o,o,z,z,o,o,o,o,o,o]
  | 26 => [o,o,z,z,z,o,o,o,o,o,o]
  | 27 => [o,o,z,z,o,o,o,o,o,o,o]
  | 28 => [o,o,z,z,z,o,o,o,o,o,o,o]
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
  | 5,false => some (7,[])
  | 6,false => some (8,[])
  | 6,true => some (4,[z,z])
  | 7,false => some (9,[])
  | 7,true => some (10,[])
  | 8,false => some (0,[z,z,o,o,o])
  | 9,false => some (11,[])
  | 9,true => some (12,[])
  | 10,true => some (13,[])
  | 11,false => some (14,[])
  | 11,true => some (4,[z,z,o,o,o])
  | 12,true => some (15,[])
  | 13,true => some (16,[])
  | 14,false => some (0,[z,z,o,o,o,o,o,o])
  | 15,true => some (17,[])
  | 16,false => some (18,[])
  | 16,true => some (19,[])
  | 17,true => some (20,[])
  | 18,false => some (21,[])
  | 19,true => some (22,[])
  | 20,true => some (23,[])
  | 21,false => some (24,[])
  | 22,true => some (25,[])
  | 23,true => some (26,[])
  | 24,false => some (6,[z,z,z,z,z,z,z,z])
  | 25,true => some (27,[])
  | 26,true => some (28,[])
  | 27,true => some (4,[z,z,z,z,o,o,o,o,o,o])
  | 28,true => some (4,[z,z,z,z,o,o,o,o,o,o,z])
  | _,_ => none
def finishCore : Finish := fun s => match s with
  | 1 => some []
  | 4 => some [z,z,o,o,o,o,o,o,o,o,o]
  | 6 => some [z,z,o,o,o,o,o,o]
  | _ => none
def tick : Tick := fun s b => if s < 29 then tickCore s b else none
def finish : Finish := fun s => if s < 29 then finishCore s else none
theorem tick_sound : ∀ s b t u w v, tick s b = some (t,u) → sem t w v → sem s (b::w) (u++v) := by
  intro s b t u w v h hs
  have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 ∨ s = 15 ∨ s = 16 ∨ s = 17 ∨ s = 18 ∨ s = 19 ∨ s = 20 ∨ s = 21 ∨ s = 22 ∨ s = 23 ∨ s = 24 ∨ s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 28 ∨ 29 ≤ s := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hlarge
  all_goals try (simp only [tick,show ¬s < 29 by omega,if_false] at h)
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
  · change Scan table ([o,o]++w) v at hs
    change Scan table ([o,o,o,o]++w) ([z,z]++v)
    exact rule1111 ([]++w) ([]++v) (by exact hs)
  · exact hs
  · exact hs
  · change Scan table ([]++w) v at hs
    change Scan table ([o,o,o,z,z]++w) ([z,z,o,o,o]++v)
    exact rule11100 ([]++w) ([]++v) (by exact hs)
  · exact hs
  · exact hs
  · exact hs
  · exact hs
  · change Scan table ([o,o]++w) v at hs
    change Scan table ([o,o,z,z,z,z,o]++w) ([z,z,o,o,o]++v)
    exact rule1100001 ([]++w) ([]++v) (by exact hs)
  · exact hs
  · exact hs
  · change Scan table ([]++w) v at hs
    change Scan table ([o,o,z,z,z,z,z,z]++w) ([z,z,o,o,o,o,o,o]++v)
    exact rule11000000 ([]++w) ([]++v) (by exact hs)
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
  · change Scan table ([o,o,o]++w) v at hs
    change Scan table ([o,o,z,z,o,o,o,z,z,z,z]++w) ([z,z,z,z,z,z,z,z]++v)
    exact rule11001110000 ([]++w) ([z,z,z,z,z,z]++v) (by exact rule1111 ([o,o,o,o,o]++w) ([z,z,z,z]++v) (by exact rule1111 ([o,o,o]++w) ([z,z]++v) (by exact rule1111 ([o]++w) ([]++v) (by exact hs))))
  · exact hs
  · exact hs
  · change Scan table ([o,o]++w) v at hs
    change Scan table ([o,o,z,z,o,o,o,o,o,o,o,o]++w) ([z,z,z,z,o,o,o,o,o,o]++v)
    exact rule110011111111 ([]++w) ([]++v) (by exact hs)
  · change Scan table ([o,o]++w) v at hs
    change Scan table ([o,o,z,z,z,o,o,o,o,o,o,o,o]++w) ([z,z,z,z,o,o,o,o,o,o,z]++v)
    exact rule1100011111111 ([]++w) ([]++v) (by exact hs)
theorem finish_sound : ∀ s v, finish s = some v → sem s [] v := by
  intro s v h
  have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 ∨ s = 15 ∨ s = 16 ∨ s = 17 ∨ s = 18 ∨ s = 19 ∨ s = 20 ∨ s = 21 ∨ s = 22 ∨ s = 23 ∨ s = 24 ∨ s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 28 ∨ 29 ≤ s := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hlarge
  all_goals try (simp only [finish,show ¬s < 29 by omega,if_false] at h)
  all_goals simp [finish,finishCore] at h
  all_goals subst v
  · rfl
  · intro L; exact ⟨35,rfl⟩
  · intro L; exact ⟨19,rfl⟩
def d : DFA := ⟨#[(0,0),(2,101),(3,0),(4,0),(5,0),(6,0),(0,14),(0,9),(0,3),(0,10),(0,11),(12,0),(13,0),(15,16),(0,17),(19,0),(0,20),(0,21),(22,0),(25,0),(0,26),(0,28),(29,0),(0,31),(32,0),(33,0),(34,0),(35,0),(0,36),(38,39),(0,41),(0,0),(0,42),(0,43),(44,0),(45,0),(0,37),(0,40),(46,0),(0,47),(0,23),(48,49),(0,50),(0,51),(52,53),(0,54),(55,0),(0,56),(57,0),(0,8),(0,61),(0,68),(69,0),(0,70),(0,73),(27,0),(83,0),(0,16),(0,80),(81,0),(82,0),(48,85),(0,84),(0,76),(77,0),(78,0),(0,79),(72,0),(74,75),(71,0),(0,86),(87,0),(88,0),(0,89),(90,0),(0,91),(0,92),(93,0),(0,94),(95,0),(0,96),(97,0),(2,98),(99,0),(100,0),(0,147),(34,174),(128,43),(124,0),(0,125),(126,0),(0,127),(0,120),(21,121),(0,122),(123,0),(0,116),(0,117),(0,118),(0,53),(119,0),(0,115),(7,0),(0,18),(24,0),(0,30),(58,0),(0,59),(60,0),(0,62),(63,0),(0,64),(65,0),(0,66),(67,54),(0,130),(102,49),(0,103),(0,104),(0,105),(106,0),(0,107),(0,108),(0,109),(110,0),(0,111),(112,0),(0,113),(114,0),(0,69),(131,49),(132,0),(133,148),(134,0),(135,0),(136,0),(137,0),(138,0),(0,139),(0,140),(0,141),(0,142),(0,143),(0,144),(145,0),(146,0),(21,0),(0,46),(0,149),(0,150),(151,182),(152,0),(153,160),(154,0),(155,0),(156,0),(0,157),(0,158),(0,159),(74,0),(0,161),(0,162),(163,180),(164,0),(165,171),(166,0),(167,0),(168,0),(169,0),(170,0),(67,0),(0,172),(0,173),(34,175),(0,129),(0,176),(0,177),(178,0),(179,0),(128,0),(0,181),(0,154),(0,183),(0,134)], #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]⟩
def rows : List Row := [
  ⟨1,0,⟨0,130⟩⟩,
  ⟨2,2,⟨0,130⟩⟩,
  ⟨101,3,⟨0,130⟩⟩,
  ⟨3,1,⟨0,3⟩⟩,
  ⟨115,4,⟨0,130⟩⟩,
  ⟨4,1,⟨0,4⟩⟩,
  ⟨130,6,⟨0,130⟩⟩,
  ⟨5,1,⟨0,5⟩⟩,
  ⟨131,8,⟨0,130⟩⟩,
  ⟨49,4,⟨0,132⟩⟩,
  ⟨6,1,⟨0,6⟩⟩,
  ⟨132,0,⟨0,150⟩⟩,
  ⟨8,6,⟨0,132⟩⟩,
  ⟨14,1,⟨0,14⟩⟩,
  ⟨133,2,⟨0,150⟩⟩,
  ⟨148,3,⟨0,150⟩⟩,
  ⟨3,4,⟨0,134⟩⟩,
  ⟨17,1,⟨0,17⟩⟩,
  ⟨134,1,⟨0,134⟩⟩,
  ⟨149,4,⟨0,150⟩⟩,
  ⟨4,5,⟨0,134⟩⟩,
  ⟨21,1,⟨0,21⟩⟩,
  ⟨135,1,⟨0,135⟩⟩,
  ⟨150,6,⟨0,150⟩⟩,
  ⟨5,7,⟨0,134⟩⟩,
  ⟨28,1,⟨0,28⟩⟩,
  ⟨136,1,⟨0,136⟩⟩,
  ⟨151,8,⟨0,150⟩⟩,
  ⟨182,4,⟨0,152⟩⟩,
  ⟨6,9,⟨0,134⟩⟩,
  ⟨36,1,⟨0,36⟩⟩,
  ⟨137,1,⟨0,137⟩⟩,
  ⟨152,0,⟨0,162⟩⟩,
  ⟨183,6,⟨0,152⟩⟩,
  ⟨14,12,⟨0,134⟩⟩,
  ⟨37,1,⟨0,37⟩⟩,
  ⟨138,1,⟨0,138⟩⟩,
  ⟨153,2,⟨0,162⟩⟩,
  ⟨160,3,⟨0,162⟩⟩,
  ⟨134,4,⟨0,154⟩⟩,
  ⟨17,15,⟨0,134⟩⟩,
  ⟨40,1,⟨0,40⟩⟩,
  ⟨139,1,⟨0,139⟩⟩,
  ⟨154,1,⟨0,154⟩⟩,
  ⟨161,4,⟨0,162⟩⟩,
  ⟨135,5,⟨0,154⟩⟩,
  ⟨21,17,⟨0,134⟩⟩,
  ⟨23,1,⟨0,23⟩⟩,
  ⟨140,1,⟨0,140⟩⟩,
  ⟨155,1,⟨0,155⟩⟩,
  ⟨162,6,⟨0,162⟩⟩,
  ⟨136,7,⟨0,154⟩⟩,
  ⟨28,20,⟨0,134⟩⟩,
  ⟨31,1,⟨0,31⟩⟩,
  ⟨141,1,⟨0,141⟩⟩,
  ⟨156,1,⟨0,156⟩⟩,
  ⟨163,8,⟨0,162⟩⟩,
  ⟨180,4,⟨0,164⟩⟩,
  ⟨137,9,⟨0,154⟩⟩,
  ⟨36,23,⟨0,134⟩⟩,
  ⟨142,1,⟨0,142⟩⟩,
  ⟨157,1,⟨0,157⟩⟩,
  ⟨164,0,⟨0,173⟩⟩,
  ⟨181,6,⟨0,164⟩⟩,
  ⟨138,11,⟨0,154⟩⟩,
  ⟨37,26,⟨0,134⟩⟩,
  ⟨143,1,⟨0,143⟩⟩,
  ⟨158,1,⟨0,158⟩⟩,
  ⟨165,2,⟨0,173⟩⟩,
  ⟨171,3,⟨0,173⟩⟩,
  ⟨154,4,⟨0,166⟩⟩,
  ⟨139,4,⟨0,159⟩⟩,
  ⟨40,28,⟨0,134⟩⟩,
  ⟨144,1,⟨0,144⟩⟩,
  ⟨159,1,⟨0,159⟩⟩,
  ⟨166,1,⟨0,177⟩⟩,
  ⟨172,4,⟨0,173⟩⟩,
  ⟨155,5,⟨0,166⟩⟩,
  ⟨140,6,⟨0,159⟩⟩,
  ⟨23,4,⟨0,145⟩⟩,
  ⟨145,1,⟨0,145⟩⟩,
  ⟨74,1,⟨0,74⟩⟩,
  ⟨167,1,⟨0,178⟩⟩,
  ⟨173,6,⟨0,173⟩⟩,
  ⟨156,7,⟨0,166⟩⟩,
  ⟨141,4,⟨0,90⟩⟩,
  ⟨31,6,⟨0,145⟩⟩,
  ⟨146,1,⟨0,146⟩⟩,
  ⟨90,1,⟨0,90⟩⟩,
  ⟨168,1,⟨0,179⟩⟩,
  ⟨34,8,⟨0,173⟩⟩,
  ⟨175,4,⟨0,44⟩⟩,
  ⟨157,10,⟨0,166⟩⟩,
  ⟨142,6,⟨0,90⟩⟩,
  ⟨126,1,⟨0,126⟩⟩,
  ⟨169,1,⟨0,128⟩⟩,
  ⟨44,0,⟨0,86⟩⟩,
  ⟨176,6,⟨0,44⟩⟩,
  ⟨158,13,⟨0,166⟩⟩,
  ⟨143,4,⟨0,112⟩⟩,
  ⟨112,1,⟨0,112⟩⟩,
  ⟨170,1,⟨0,114⟩⟩,
  ⟨52,2,⟨0,86⟩⟩,
  ⟨53,3,⟨0,86⟩⟩,
  ⟨177,4,⟨0,69⟩⟩,
  ⟨159,16,⟨0,166⟩⟩,
  ⟨144,6,⟨0,112⟩⟩,
  ⟨65,1,⟨0,65⟩⟩,
  ⟨67,1,⟨0,67⟩⟩,
  ⟨69,1,⟨0,69⟩⟩,
  ⟨70,4,⟨0,86⟩⟩,
  ⟨178,5,⟨0,69⟩⟩,
  ⟨74,18,⟨0,166⟩⟩,
  ⟨145,8,⟨0,112⟩⟩,
  ⟨78,1,⟨0,78⟩⟩,
  ⟨72,1,⟨0,72⟩⟩,
  ⟨71,1,⟨0,71⟩⟩,
  ⟨86,6,⟨0,86⟩⟩,
  ⟨179,7,⟨0,69⟩⟩,
  ⟨90,21,⟨0,166⟩⟩,
  ⟨146,0,⟨0,108⟩⟩,
  ⟨94,1,⟨0,94⟩⟩,
  ⟨88,1,⟨0,88⟩⟩,
  ⟨87,1,⟨0,87⟩⟩,
  ⟨34,8,⟨0,86⟩⟩,
  ⟨174,4,⟨0,44⟩⟩,
  ⟨128,9,⟨0,69⟩⟩,
  ⟨126,24,⟨0,166⟩⟩,
  ⟨21,2,⟨0,108⟩⟩,
  ⟨122,1,⟨0,122⟩⟩,
  ⟨124,1,⟨0,124⟩⟩,
  ⟨128,1,⟨0,128⟩⟩,
  ⟨43,1,⟨0,43⟩⟩,
  ⟨129,6,⟨0,44⟩⟩,
  ⟨114,11,⟨0,69⟩⟩,
  ⟨112,6,⟨0,124⟩⟩,
  ⟨28,3,⟨0,60⟩⟩,
  ⟨108,1,⟨0,108⟩⟩,
  ⟨110,1,⟨0,110⟩⟩,
  ⟨114,1,⟨0,114⟩⟩,
  ⟨51,1,⟨0,51⟩⟩,
  ⟨69,4,⟨0,69⟩⟩,
  ⟨67,14,⟨0,69⟩⟩,
  ⟨54,4,⟨0,68⟩⟩,
  ⟨65,8,⟨0,124⟩⟩,
  ⟨36,4,⟨0,60⟩⟩,
  ⟨60,1,⟨0,60⟩⟩,
  ⟨63,1,⟨0,63⟩⟩,
  ⟨54,1,⟨0,54⟩⟩,
  ⟨68,1,⟨0,68⟩⟩,
  ⟨71,5,⟨0,69⟩⟩,
  ⟨72,0,⟨0,127⟩⟩,
  ⟨73,6,⟨0,68⟩⟩,
  ⟨78,0,⟨0,120⟩⟩,
  ⟨37,6,⟨0,60⟩⟩,
  ⟨82,1,⟨0,82⟩⟩,
  ⟨76,1,⟨0,76⟩⟩,
  ⟨73,1,⟨0,73⟩⟩,
  ⟨75,1,⟨0,75⟩⟩,
  ⟨87,7,⟨0,69⟩⟩,
  ⟨88,2,⟨0,127⟩⟩,
  ⟨89,4,⟨0,90⟩⟩,
  ⟨94,3,⟨0,120⟩⟩,
  ⟨40,4,⟨0,2⟩⟩,
  ⟨2,1,⟨0,2⟩⟩,
  ⟨98,1,⟨0,98⟩⟩,
  ⟨92,1,⟨0,92⟩⟩,
  ⟨89,1,⟨0,89⟩⟩,
  ⟨91,1,⟨0,91⟩⟩,
  ⟨43,10,⟨0,69⟩⟩,
  ⟨124,1,⟨0,79⟩⟩,
  ⟨125,6,⟨0,90⟩⟩,
  ⟨122,4,⟨0,120⟩⟩,
  ⟨23,6,⟨0,2⟩⟩,
  ⟨118,1,⟨0,118⟩⟩,
  ⟨120,1,⟨0,120⟩⟩,
  ⟨125,1,⟨0,125⟩⟩,
  ⟨127,1,⟨0,127⟩⟩,
  ⟨51,13,⟨0,69⟩⟩,
  ⟨110,1,⟨0,95⟩⟩,
  ⟨111,4,⟨0,112⟩⟩,
  ⟨108,6,⟨0,120⟩⟩,
  ⟨31,4,⟨0,4⟩⟩,
  ⟨104,1,⟨0,104⟩⟩,
  ⟨106,1,⟨0,106⟩⟩,
  ⟨111,1,⟨0,111⟩⟩,
  ⟨113,1,⟨0,113⟩⟩,
  ⟨68,16,⟨0,69⟩⟩,
  ⟨63,1,⟨0,123⟩⟩,
  ⟨64,6,⟨0,112⟩⟩,
  ⟨60,8,⟨0,120⟩⟩,
  ⟨24,1,⟨0,24⟩⟩,
  ⟨58,1,⟨0,58⟩⟩,
  ⟨64,1,⟨0,64⟩⟩,
  ⟨66,1,⟨0,66⟩⟩,
  ⟨74,18,⟨0,69⟩⟩,
  ⟨75,19,⟨0,69⟩⟩,
  ⟨76,1,⟨0,109⟩⟩,
  ⟨77,8,⟨0,112⟩⟩,
  ⟨82,0,⟨0,116⟩⟩,
  ⟨32,1,⟨0,32⟩⟩,
  ⟨80,1,⟨0,80⟩⟩,
  ⟨77,1,⟨0,77⟩⟩,
  ⟨79,1,⟨0,79⟩⟩,
  ⟨90,21,⟨0,69⟩⟩,
  ⟨91,22,⟨0,69⟩⟩,
  ⟨92,1,⟨0,62⟩⟩,
  ⟨93,0,⟨0,108⟩⟩,
  ⟨2,2,⟨0,116⟩⟩,
  ⟨98,3,⟨0,116⟩⟩,
  ⟨42,1,⟨0,42⟩⟩,
  ⟨96,1,⟨0,96⟩⟩,
  ⟨93,1,⟨0,93⟩⟩,
  ⟨95,1,⟨0,95⟩⟩,
  ⟨126,24,⟨0,69⟩⟩,
  ⟨127,25,⟨0,69⟩⟩,
  ⟨120,1,⟨0,84⟩⟩,
  ⟨121,3,⟨0,108⟩⟩,
  ⟨118,4,⟨0,116⟩⟩,
  ⟨50,1,⟨0,50⟩⟩,
  ⟨116,1,⟨0,116⟩⟩,
  ⟨121,1,⟨0,121⟩⟩,
  ⟨123,1,⟨0,123⟩⟩,
  ⟨113,27,⟨0,69⟩⟩,
  ⟨106,1,⟨0,100⟩⟩,
  ⟨107,4,⟨0,108⟩⟩,
  ⟨104,6,⟨0,116⟩⟩,
  ⟨61,1,⟨0,61⟩⟩,
  ⟨102,1,⟨0,102⟩⟩,
  ⟨49,1,⟨0,49⟩⟩,
  ⟨107,1,⟨0,107⟩⟩,
  ⟨109,1,⟨0,109⟩⟩,
  ⟨66,4,⟨0,64⟩⟩,
  ⟨58,1,⟨0,119⟩⟩,
  ⟨59,6,⟨0,108⟩⟩,
  ⟨24,8,⟨0,116⟩⟩,
  ⟨48,1,⟨0,48⟩⟩,
  ⟨85,1,⟨0,85⟩⟩,
  ⟨7,1,⟨0,7⟩⟩,
  ⟨8,1,⟨0,8⟩⟩,
  ⟨59,1,⟨0,59⟩⟩,
  ⟨62,1,⟨0,62⟩⟩,
  ⟨79,6,⟨0,64⟩⟩,
  ⟨80,1,⟨0,105⟩⟩,
  ⟨81,8,⟨0,108⟩⟩,
  ⟨32,0,⟨0,11⟩⟩,
  ⟨57,1,⟨0,57⟩⟩,
  ⟨147,1,⟨0,147⟩⟩,
  ⟨9,1,⟨0,9⟩⟩,
  ⟨81,1,⟨0,81⟩⟩,
  ⟨84,1,⟨0,84⟩⟩,
  ⟨95,8,⟨0,64⟩⟩,
  ⟨96,1,⟨0,30⟩⟩,
  ⟨97,0,⟨0,104⟩⟩,
  ⟨42,3,⟨0,11⟩⟩,
  ⟨16,1,⟨0,16⟩⟩,
  ⟨46,1,⟨0,46⟩⟩,
  ⟨10,1,⟨0,10⟩⟩,
  ⟨97,1,⟨0,97⟩⟩,
  ⟨100,1,⟨0,100⟩⟩,
  ⟨123,0,⟨0,59⟩⟩,
  ⟨116,1,⟨0,41⟩⟩,
  ⟨117,3,⟨0,104⟩⟩,
  ⟨50,4,⟨0,11⟩⟩,
  ⟨20,1,⟨0,20⟩⟩,
  ⟨55,1,⟨0,55⟩⟩,
  ⟨11,1,⟨0,11⟩⟩,
  ⟨117,1,⟨0,117⟩⟩,
  ⟨119,1,⟨0,119⟩⟩,
  ⟨109,3,⟨0,59⟩⟩,
  ⟨102,1,⟨0,48⟩⟩,
  ⟨103,4,⟨0,104⟩⟩,
  ⟨61,6,⟨0,11⟩⟩,
  ⟨26,1,⟨0,26⟩⟩,
  ⟨27,1,⟨0,27⟩⟩,
  ⟨12,1,⟨0,12⟩⟩,
  ⟨103,1,⟨0,103⟩⟩,
  ⟨105,1,⟨0,105⟩⟩,
  ⟨62,4,⟨0,59⟩⟩,
  ⟨7,1,⟨0,57⟩⟩,
  ⟨18,6,⟨0,104⟩⟩,
  ⟨48,8,⟨0,11⟩⟩,
  ⟨85,4,⟨0,13⟩⟩,
  ⟨34,1,⟨0,34⟩⟩,
  ⟨35,1,⟨0,35⟩⟩,
  ⟨13,1,⟨0,13⟩⟩,
  ⟨18,1,⟨0,18⟩⟩,
  ⟨30,1,⟨0,30⟩⟩,
  ⟨84,6,⟨0,59⟩⟩,
  ⟨9,1,⟨0,16⟩⟩,
  ⟨22,8,⟨0,104⟩⟩,
  ⟨57,0,⟨0,26⟩⟩,
  ⟨147,6,⟨0,13⟩⟩,
  ⟨44,1,⟨0,44⟩⟩,
  ⟨45,1,⟨0,45⟩⟩,
  ⟨15,1,⟨0,15⟩⟩,
  ⟨22,1,⟨0,22⟩⟩,
  ⟨41,1,⟨0,41⟩⟩,
  ⟨100,8,⟨0,59⟩⟩,
  ⟨10,1,⟨0,20⟩⟩,
  ⟨29,0,⟨0,61⟩⟩,
  ⟨16,3,⟨0,26⟩⟩,
  ⟨46,4,⟨0,19⟩⟩,
  ⟨52,1,⟨0,52⟩⟩,
  ⟨53,1,⟨0,53⟩⟩,
  ⟨19,1,⟨0,19⟩⟩,
  ⟨29,1,⟨0,29⟩⟩,
  ⟨119,0,⟨0,18⟩⟩,
  ⟨11,1,⟨0,26⟩⟩,
  ⟨38,2,⟨0,61⟩⟩,
  ⟨39,3,⟨0,61⟩⟩,
  ⟨20,4,⟨0,26⟩⟩,
  ⟨55,5,⟨0,19⟩⟩,
  ⟨70,1,⟨0,70⟩⟩,
  ⟨25,1,⟨0,25⟩⟩,
  ⟨38,1,⟨0,38⟩⟩,
  ⟨39,1,⟨0,39⟩⟩,
  ⟨105,3,⟨0,18⟩⟩,
  ⟨12,1,⟨0,34⟩⟩,
  ⟨47,4,⟨0,61⟩⟩,
  ⟨26,6,⟨0,26⟩⟩,
  ⟨27,7,⟨0,19⟩⟩,
  ⟨86,1,⟨0,86⟩⟩,
  ⟨33,1,⟨0,33⟩⟩,
  ⟨47,1,⟨0,47⟩⟩,
  ⟨30,4,⟨0,18⟩⟩,
  ⟨13,1,⟨0,44⟩⟩,
  ⟨56,6,⟨0,61⟩⟩,
  ⟨34,8,⟨0,26⟩⟩,
  ⟨35,9,⟨0,19⟩⟩,
  ⟨174,1,⟨0,174⟩⟩,
  ⟨56,1,⟨0,56⟩⟩,
  ⟨41,6,⟨0,18⟩⟩,
  ⟨15,1,⟨0,52⟩⟩,
  ⟨16,1,⟨0,53⟩⟩,
  ⟨83,8,⟨0,61⟩⟩,
  ⟨45,11,⟨0,19⟩⟩,
  ⟨129,1,⟨0,129⟩⟩,
  ⟨83,1,⟨0,83⟩⟩,
  ⟨48,8,⟨0,18⟩⟩,
  ⟨49,4,⟨0,29⟩⟩,
  ⟨19,1,⟨0,69⟩⟩,
  ⟨20,1,⟨0,70⟩⟩,
  ⟨99,0,⟨0,26⟩⟩,
  ⟨99,1,⟨0,99⟩⟩,
  ⟨57,0,⟨0,56⟩⟩,
  ⟨8,6,⟨0,29⟩⟩,
  ⟨25,1,⟨0,71⟩⟩,
  ⟨26,1,⟨0,86⟩⟩,
  ⟨53,3,⟨0,26⟩⟩,
  ⟨16,3,⟨0,56⟩⟩,
  ⟨3,4,⟨0,46⟩⟩,
  ⟨33,1,⟨0,87⟩⟩,
  ⟨70,4,⟨0,26⟩⟩,
  ⟨20,4,⟨0,56⟩⟩,
  ⟨4,5,⟨0,46⟩⟩,
  ⟨86,6,⟨0,26⟩⟩,
  ⟨26,6,⟨0,56⟩⟩,
  ⟨5,7,⟨0,46⟩⟩,
  ⟨34,8,⟨0,56⟩⟩,
  ⟨6,9,⟨0,46⟩⟩,
  ⟨14,12,⟨0,46⟩⟩,
  ⟨17,15,⟨0,46⟩⟩,
  ⟨21,17,⟨0,46⟩⟩,
  ⟨28,20,⟨0,46⟩⟩,
  ⟨36,23,⟨0,46⟩⟩,
  ⟨37,26,⟨0,46⟩⟩,
  ⟨40,28,⟨0,46⟩⟩,
  ⟨23,4,⟨0,77⟩⟩,
  ⟨31,6,⟨0,77⟩⟩]
def init : Row := ⟨1,0,⟨0,130⟩⟩
theorem checked : rows.all (rowOK d tick finish rows) = true := by decide +kernel
def stage (w : Bits) : Z0 := ⟨1,[z,o,o,o,o,o,o],w⟩
def good (c : Z0) : Prop := ∃ w, c=stage w ∧ d.ok (d.run 1 w)=true
theorem wrap (R : Bits) : run0 table 53 ⟨1,[o,o,o,o,o,o],[]++R⟩ = some (stage ([o,o,o]++R)) := rfl
theorem closed (c : Z0) (hc : good c) : ∃ k t, 0 < k ∧ good t ∧ run0 table k c = some t := by
  obtain ⟨w,rfl,hw⟩ := hc
  obtain ⟨v,out,hs,he,hskip,hacc⟩ := invariant d tick finish rows sem tick_sound finish_sound
    (by decide +kernel) (by decide +kernel) (by decide +kernel) checked init (by decide +kernel) w hw
  have he' : emit d ⟨0,d.run 1 [o,o,o]⟩ v = some out := he
  obtain ⟨tail,ht,hq⟩ := emit_n d 0 (d.run 1 [o,o,o]) v out he' hskip
  change v = []++tail at ht
  rw [ht] at hs
  have hg : d.ok (d.run 1 ([o,o,o]++tail)) = true := by rw [DFA.run_append,← hq]; exact hacc
  obtain ⟨n,hn⟩ := hs [o,o,o,o,o,o]
  exact ⟨n+53,stage ([o,o,o]++tail),by omega,⟨_,rfl,hg⟩,join0 hn (wrap tail)⟩
theorem first : run0 table 119 ⟨0,[],[]⟩ = some (stage [z,z,z,z,z,o,o,o,o,o,o,o,o,o]) := by decide +kernel
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_invariant table good 119 (stage [z,z,z,z,z,o,o,o,o,o,o,o,o,o]) first ⟨_,rfl,by decide +kernel⟩ closed m hm
#print axioms never
end BB6Coverage.Agent16.Raw44Scan612
