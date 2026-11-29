import ScanRules
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Debt631
open BB6Coverage Agent31Pump BB6Coverage.Agent35.ScanInvariant BB6Coverage.Agent35.ScanRules

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,true => some (some ⟨false,true,5⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | 5,true => some (some ⟨true,true,0⟩)
  | _,_ => none
theorem condRec (p : PartialMachine) (x y a u v : Bits) (n m : Nat)
    (h₁ : ∀ L R : Bits, run0 p n ⟨1,z::L,x++R⟩ = some ⟨1,z::(a++L),y++R⟩)
    (h₂ : ∀ L R : Bits, run0 p m ⟨1,a++L,u++R⟩ = some ⟨1,L,v++R⟩)
    (w out : Bits) (h : Scan p (y++w) (u++out)) : Scan p (x++w) (v++out) := by
  intro L
  obtain ⟨k,hk⟩ := h (a++L)
  exact ⟨n+k+m,join0 (join0 (h₁ L w) hk) (h₂ L out)⟩
theorem rule00 (w : Bits) : Scan table ([z,z]++w) ([o,o,o]++w) := by
  intro L; exact ⟨5,rfl⟩
theorem rule01 (w out : Bits) (h : Scan table ([o]++w) ([]++out)) : Scan table ([z,o]++w) ([z]++out) :=
  condRec table [z,o] [o] [o] [] [z] 3 1 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule11101 (w out : Bits) (h : Scan table ([z,z,z]++w) ([]++out)) : Scan table ([o,o,o,z,o]++w) ([z,z]++out) :=
  condRec table [o,o,o,z,o] [z,z,z] [o,o] [] [z,z] 8 2 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule111111000 (w out : Bits) (h : Scan table ([]++w) ([]++out)) : Scan table ([o,o,o,o,o,o,z,z,z]++w) ([z,z,o,o,o,z,z,z,z]++out) :=
  condRec table [o,o,o,o,o,o,z,z,z] [] [o,o,o,o,o,o,z,o,o] [] [z,z,o,o,o,z,z,z,z] 9 13 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule11100 (w out : Bits) (h : Scan table ([]++w) ([]++out)) : Scan table ([o,o,o,z,z]++w) ([z,z,o,o,o]++out) :=
  condRec table [o,o,o,z,z] [] [o,o,z,o,o] [] [z,z,o,o,o] 5 9 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule111111001 (w out : Bits) (h : Scan table ([z,z,z,z,z,z,z]++w) ([]++out)) : Scan table ([o,o,o,o,o,o,z,z,o]++w) ([z,z]++out) :=
  condRec table [o,o,o,o,o,o,z,z,o] [z,z,z,z,z,z,z] [o,o] [] [z,z] 16 2 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule11111101100 (w out : Bits) (h : Scan table ([]++w) ([]++out)) : Scan table ([o,o,o,o,o,o,z,o,o,z,z]++w) ([z,z,o,o,o,z,z,z,z,z,z]++out) :=
  condRec table [o,o,o,o,o,o,z,o,o,z,z] [] [o,o,o,o,o,o,o,o,z,o,o] [] [z,z,o,o,o,z,z,z,z,z,z] 11 15 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule11111111101 (w out : Bits) (h : Scan table ([z,z,z,z,z,z,z,z,z]++w) ([]++out)) : Scan table ([o,o,o,o,o,o,o,o,o,z,o]++w) ([z,z]++out) :=
  condRec table [o,o,o,o,o,o,o,o,o,z,o] [z,z,z,z,z,z,z,z,z] [o,o] [] [z,z] 20 2 (by intro L R; rfl) (by intro L R; rfl) w out h
def sem (s : Nat) (w v : Bits) : Prop := match s with
  | 0 => Scan table ([]++w) ([]++v)
  | 1 => Scan table ([z]++w) ([]++v)
  | 2 => Scan table ([o]++w) ([]++v)
  | 3 => Scan table ([o,o]++w) ([]++v)
  | 4 => Scan table ([o,o,o]++w) ([]++v)
  | 5 => Scan table ([o,o,o,z]++w) ([]++v)
  | 6 => Scan table ([o,o,o,o]++w) ([]++v)
  | 7 => Scan table ([o,o,o,o,o]++w) ([]++v)
  | 8 => Scan table ([o,o,o,o,o,o]++w) ([]++v)
  | 9 => Scan table ([o,o,o,o,o,o,z]++w) ([]++v)
  | 10 => Scan table ([o,o,o,o,o,o,z,z]++w) ([]++v)
  | 11 => Scan table ([o,o,o,o,o,o,z,o]++w) ([]++v)
  | 12 => Scan table ([o,o,o,o,o,o,z,o,o]++w) ([]++v)
  | 13 => Scan table ([o,o,o,o,o,o,z,o,o,z]++w) ([]++v)
  | 14 => Scan table ([o,o,o,o,o,o,z,o,o,o]++w) ([]++v)
  | 15 => Scan table ([o,o,o,o,o,o,z,o,o,o,o]++w) ([]++v)
  | 16 => Scan table ([o,o,o,o,o,o,z,o,o,o,o,o]++w) ([]++v)
  | 17 => Scan table ([o,o,o,o,o,o,o]++w) ([]++v)
  | 18 => Scan table ([o,o,o,o,o,o,o,o]++w) ([]++v)
  | 19 => Scan table ([o,o,o,o,o,o,o,o,o]++w) ([]++v)
  | 20 => Scan table ([o,o,o,o,o,o,o,o,o,z]++w) ([]++v)
  | 21 => w = []++v
  | _ => False
def tickCore : Tick := fun s b => match s,b with
  | 0,false => some (1,[])
  | 0,true => some (2,[])
  | 1,false => some (21,[o,o,o])
  | 1,true => some (2,[z])
  | 2,true => some (3,[])
  | 3,true => some (4,[])
  | 4,false => some (5,[])
  | 4,true => some (6,[])
  | 5,false => some (0,[z,z,o,o,o])
  | 5,true => some (21,[z,z,o,o,o,z])
  | 6,true => some (7,[])
  | 7,true => some (8,[])
  | 8,false => some (9,[])
  | 8,true => some (17,[])
  | 9,false => some (10,[])
  | 9,true => some (11,[])
  | 10,false => some (0,[z,z,o,o,o,z,z,z,z])
  | 10,true => some (21,[z,z,o,o,o,z,z,z,z,z])
  | 11,true => some (12,[])
  | 12,false => some (13,[])
  | 12,true => some (14,[])
  | 13,false => some (0,[z,z,o,o,o,z,z,z,z,z,z])
  | 14,true => some (15,[])
  | 15,true => some (16,[])
  | 17,true => some (18,[])
  | 18,true => some (19,[])
  | 19,false => some (20,[])
  | 20,true => some (21,[z,z,o,o,o,z,z,z,z,z,z,z])
  | 21,false => some (21,[z])
  | 21,true => some (21,[o])
  | _,_ => none
def finishCore : Finish := fun s => match s with
  | 3 => some [z,z,o,o,o,o,o,o]
  | 4 => some [z,z,o,o,o,o,o,o]
  | 8 => some [z,z,o,o,o,z,z,z,z,o,o,o]
  | 14 => some [z,z,o,o,o,z,z,z,z,z,z,z,z,o,o,o]
  | 16 => some [z,z,o,o,o,z,z,z,z,z,z,z,z,z,z,o,o,o]
  | 21 => some []
  | _ => none
def tick : Tick := fun s b => if s < 22 then tickCore s b else none
def finish : Finish := fun s => if s < 22 then finishCore s else none
theorem tick_sound : ∀ s b t u w v, tick s b = some (t,u) → sem t w v → sem s (b::w) (u++v) := by
  intro s b t u w v h hs
  have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 ∨ s = 15 ∨ s = 16 ∨ s = 17 ∨ s = 18 ∨ s = 19 ∨ s = 20 ∨ s = 21 ∨ 22 ≤ s := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hlarge
  all_goals try (simp only [tick,show ¬s < 22 by omega,if_false] at h)
  all_goals cases b <;> simp [tick,tickCore] at h
  all_goals try (obtain ⟨rfl,rfl⟩ := h)
  · exact hs
  · exact hs
  · change w = []++v at hs
    subst w
    change Scan table ([z,z]++([]++v)) ([o,o,o]++v)
    exact rule00 ([]++([]++v))
  · change Scan table ([o]++w) ([]++v) at hs
    change Scan table ([z,o]++w) ([z]++v)
    exact rule01 ([]++w) ([]++v) (by exact hs)
  · exact hs
  · exact hs
  · exact hs
  · exact hs
  · change Scan table ([]++w) ([]++v) at hs
    change Scan table ([o,o,o,z,z]++w) ([z,z,o,o,o]++v)
    exact rule11100 ([]++w) ([]++v) (by exact hs)
  · change w = []++v at hs
    subst w
    change Scan table ([o,o,o,z,o]++([]++v)) ([z,z,o,o,o,z]++v)
    exact rule11101 ([]++([]++v)) ([o,o,o,z]++v) (by exact rule00 ([z]++([]++v)))
  · exact hs
  · exact hs
  · exact hs
  · exact hs
  · exact hs
  · exact hs
  · change Scan table ([]++w) ([]++v) at hs
    change Scan table ([o,o,o,o,o,o,z,z,z]++w) ([z,z,o,o,o,z,z,z,z]++v)
    exact rule111111000 ([]++w) ([]++v) (by exact hs)
  · change w = []++v at hs
    subst w
    change Scan table ([o,o,o,o,o,o,z,z,o]++([]++v)) ([z,z,o,o,o,z,z,z,z,z]++v)
    exact rule111111001 ([]++([]++v)) ([o,o,o,z,z,z,z,z]++v) (by exact rule00 ([z,z,z,z,z]++([]++v)))
  · exact hs
  · exact hs
  · exact hs
  · change Scan table ([]++w) ([]++v) at hs
    change Scan table ([o,o,o,o,o,o,z,o,o,z,z]++w) ([z,z,o,o,o,z,z,z,z,z,z]++v)
    exact rule11111101100 ([]++w) ([]++v) (by exact hs)
  · exact hs
  · exact hs
  · exact hs
  · exact hs
  · exact hs
  · change w = []++v at hs
    subst w
    change Scan table ([o,o,o,o,o,o,o,o,o,z,o]++([]++v)) ([z,z,o,o,o,z,z,z,z,z,z,z]++v)
    exact rule11111111101 ([]++([]++v)) ([o,o,o,z,z,z,z,z,z,z]++v) (by exact rule00 ([z,z,z,z,z,z,z]++([]++v)))
  · change w = []++v at hs
    change [z]++w = [z]++v
    rw [hs]; rfl
  · change w = []++v at hs
    change [o]++w = [o]++v
    rw [hs]; rfl
theorem finish_sound : ∀ s v, finish s = some v → sem s [] v := by
  intro s v h
  have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 ∨ s = 15 ∨ s = 16 ∨ s = 17 ∨ s = 18 ∨ s = 19 ∨ s = 20 ∨ s = 21 ∨ 22 ≤ s := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hlarge
  all_goals try (simp only [finish,show ¬s < 22 by omega,if_false] at h)
  all_goals simp [finish,finishCore] at h
  all_goals subst v
  · intro L; exact ⟨19,rfl⟩
  · intro L; exact ⟨19,rfl⟩
  · intro L; exact ⟨27,rfl⟩
  · intro L; exact ⟨35,rfl⟩
  · intro L; exact ⟨39,rfl⟩
  · rfl
def d : DFA := ⟨#[(0,0),(2,3),(4,5),(0,6),(7,8),(0,9),(0,10),(0,11),(0,12),(0,13),(7,14),(0,15),(0,16),(0,0),(0,17),(0,18),(19,0),(0,20),(0,5),(21,15),(22,0),(23,0),(24,15),(25,0),(26,0),(27,28),(29,0),(30,0),(0,31),(27,32),(33,0),(0,27),(0,34),(35,36),(0,37),(38,0),(0,39),(40,41),(18,0),(0,42),(43,0),(0,44),(45,41),(46,32),(0,47),(48,0),(47,0),(49,50),(51,36),(52,53),(0,54),(55,0),(56,57),(0,58),(0,38),(59,50),(60,61),(0,62),(63,64),(52,62),(38,5),(0,65),(0,66),(35,0),(0,9),(0,18),(63,5)], #[false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false]⟩
def rows : List Row := [
  ⟨1,0,⟨0,1⟩⟩,
  ⟨2,1,⟨0,1⟩⟩,
  ⟨3,2,⟨0,1⟩⟩,
  ⟨4,21,⟨0,10⟩⟩,
  ⟨5,2,⟨0,2⟩⟩,
  ⟨6,3,⟨0,1⟩⟩,
  ⟨7,21,⟨0,7⟩⟩,
  ⟨8,21,⟨0,14⟩⟩,
  ⟨9,3,⟨0,2⟩⟩,
  ⟨10,4,⟨0,1⟩⟩,
  ⟨11,21,⟨0,11⟩⟩,
  ⟨12,21,⟨0,17⟩⟩,
  ⟨13,4,⟨0,2⟩⟩,
  ⟨7,5,⟨0,1⟩⟩,
  ⟨14,6,⟨0,1⟩⟩,
  ⟨15,21,⟨0,15⟩⟩,
  ⟨16,21,⟨0,20⟩⟩,
  ⟨11,21,⟨0,19⟩⟩,
  ⟨17,7,⟨0,1⟩⟩,
  ⟨18,21,⟨0,18⟩⟩,
  ⟨19,21,⟨0,22⟩⟩,
  ⟨20,8,⟨0,1⟩⟩,
  ⟨5,21,⟨0,5⟩⟩,
  ⟨21,21,⟨0,24⟩⟩,
  ⟨22,9,⟨0,1⟩⟩,
  ⟨9,21,⟨0,9⟩⟩,
  ⟨23,21,⟨0,26⟩⟩,
  ⟨24,10,⟨0,1⟩⟩,
  ⟨15,11,⟨0,1⟩⟩,
  ⟨13,21,⟨0,13⟩⟩,
  ⟨25,21,⟨0,29⟩⟩,
  ⟨26,0,⟨0,25⟩⟩,
  ⟨18,12,⟨0,1⟩⟩,
  ⟨27,21,⟨0,27⟩⟩,
  ⟨28,21,⟨0,32⟩⟩,
  ⟨29,1,⟨0,25⟩⟩,
  ⟨5,14,⟨0,1⟩⟩,
  ⟨30,21,⟨0,30⟩⟩,
  ⟨31,21,⟨0,34⟩⟩,
  ⟨32,2,⟨0,27⟩⟩,
  ⟨9,15,⟨0,1⟩⟩,
  ⟨33,21,⟨0,33⟩⟩,
  ⟨27,21,⟨0,37⟩⟩,
  ⟨34,3,⟨0,27⟩⟩,
  ⟨13,16,⟨0,1⟩⟩,
  ⟨35,21,⟨0,35⟩⟩,
  ⟨36,21,⟨0,36⟩⟩,
  ⟨30,21,⟨0,40⟩⟩,
  ⟨37,4,⟨0,27⟩⟩,
  ⟨38,21,⟨0,38⟩⟩,
  ⟨39,21,⟨0,39⟩⟩,
  ⟨33,21,⟨0,43⟩⟩,
  ⟨40,5,⟨0,27⟩⟩,
  ⟨41,6,⟨0,27⟩⟩,
  ⟨42,21,⟨0,42⟩⟩,
  ⟨35,21,⟨0,46⟩⟩,
  ⟨36,21,⟨0,32⟩⟩,
  ⟨43,0,⟨0,42⟩⟩,
  ⟨44,7,⟨0,27⟩⟩,
  ⟨45,21,⟨0,45⟩⟩,
  ⟨41,21,⟨0,41⟩⟩,
  ⟨38,21,⟨0,47⟩⟩,
  ⟨39,21,⟨0,34⟩⟩,
  ⟨46,1,⟨0,42⟩⟩,
  ⟨32,2,⟨0,42⟩⟩,
  ⟨47,8,⟨0,27⟩⟩,
  ⟨48,21,⟨0,48⟩⟩,
  ⟨44,21,⟨0,44⟩⟩,
  ⟨18,21,⟨0,49⟩⟩,
  ⟨42,21,⟨0,37⟩⟩,
  ⟨47,21,⟨0,47⟩⟩,
  ⟨34,3,⟨0,42⟩⟩,
  ⟨49,9,⟨0,27⟩⟩,
  ⟨50,17,⟨0,27⟩⟩,
  ⟨51,21,⟨0,51⟩⟩,
  ⟨5,21,⟨0,53⟩⟩,
  ⟨45,21,⟨0,40⟩⟩,
  ⟨49,21,⟨0,49⟩⟩,
  ⟨50,21,⟨0,50⟩⟩,
  ⟨37,4,⟨0,42⟩⟩,
  ⟨52,10,⟨0,27⟩⟩,
  ⟨53,11,⟨0,27⟩⟩,
  ⟨54,18,⟨0,27⟩⟩,
  ⟨55,21,⟨0,55⟩⟩,
  ⟨9,21,⟨0,58⟩⟩,
  ⟨48,21,⟨0,43⟩⟩,
  ⟨52,21,⟨0,52⟩⟩,
  ⟨53,21,⟨0,53⟩⟩,
  ⟨54,21,⟨0,54⟩⟩,
  ⟨40,5,⟨0,42⟩⟩,
  ⟨41,6,⟨0,42⟩⟩,
  ⟨56,0,⟨0,55⟩⟩,
  ⟨57,21,⟨0,59⟩⟩,
  ⟨58,12,⟨0,27⟩⟩,
  ⟨38,19,⟨0,27⟩⟩,
  ⟨59,21,⟨0,59⟩⟩,
  ⟨13,21,⟨0,64⟩⟩,
  ⟨51,21,⟨0,46⟩⟩,
  ⟨56,21,⟨0,56⟩⟩,
  ⟨57,21,⟨0,57⟩⟩,
  ⟨58,21,⟨0,58⟩⟩,
  ⟨44,7,⟨0,42⟩⟩,
  ⟨60,1,⟨0,55⟩⟩,
  ⟨61,2,⟨0,55⟩⟩,
  ⟨62,21,⟨0,62⟩⟩,
  ⟨63,13,⟨0,27⟩⟩,
  ⟨64,14,⟨0,27⟩⟩,
  ⟨18,20,⟨0,27⟩⟩,
  ⟨55,21,⟨0,47⟩⟩,
  ⟨60,21,⟨0,60⟩⟩,
  ⟨61,21,⟨0,61⟩⟩,
  ⟨63,21,⟨0,63⟩⟩,
  ⟨64,21,⟨0,64⟩⟩,
  ⟨47,8,⟨0,42⟩⟩,
  ⟨5,2,⟨0,59⟩⟩,
  ⟨65,3,⟨0,55⟩⟩,
  ⟨66,21,⟨0,66⟩⟩,
  ⟨35,0,⟨0,52⟩⟩,
  ⟨9,15,⟨0,27⟩⟩,
  ⟨5,21,⟨0,56⟩⟩,
  ⟨59,21,⟨0,49⟩⟩,
  ⟨65,21,⟨0,65⟩⟩,
  ⟨49,9,⟨0,42⟩⟩,
  ⟨50,17,⟨0,42⟩⟩,
  ⟨9,3,⟨0,59⟩⟩,
  ⟨18,4,⟨0,55⟩⟩,
  ⟨38,1,⟨0,52⟩⟩,
  ⟨13,16,⟨0,27⟩⟩,
  ⟨9,21,⟨0,61⟩⟩,
  ⟨62,21,⟨0,53⟩⟩,
  ⟨52,10,⟨0,42⟩⟩,
  ⟨53,11,⟨0,42⟩⟩,
  ⟨54,18,⟨0,42⟩⟩,
  ⟨13,4,⟨0,59⟩⟩,
  ⟨5,6,⟨0,55⟩⟩,
  ⟨18,21,⟨0,66⟩⟩,
  ⟨13,21,⟨0,65⟩⟩,
  ⟨66,21,⟨0,58⟩⟩,
  ⟨58,12,⟨0,42⟩⟩,
  ⟨38,19,⟨0,42⟩⟩,
  ⟨9,7,⟨0,55⟩⟩,
  ⟨5,21,⟨0,64⟩⟩,
  ⟨63,13,⟨0,42⟩⟩,
  ⟨64,14,⟨0,42⟩⟩,
  ⟨18,20,⟨0,42⟩⟩,
  ⟨13,8,⟨0,55⟩⟩,
  ⟨9,15,⟨0,42⟩⟩,
  ⟨13,16,⟨0,42⟩⟩]
def init : Row := ⟨1,0,⟨0,1⟩⟩
theorem checked : rows.all (rowOK d tick finish rows) = true := by decide +kernel
def stage (w : Bits) : Z0 := ⟨1,[],w⟩
def good (c : Z0) : Prop := ∃ w, c=stage w ∧ d.ok (d.run 1 w)=true
theorem closed (c : Z0) (hc : good c) : ∃ k t, 0 < k ∧ good t ∧ run0 table k c = some t := by
  obtain ⟨w,rfl,hw⟩ := hc
  obtain ⟨v,out,hs,he,hskip,hacc⟩ := invariant d tick finish rows sem tick_sound finish_sound
    (by decide +kernel) (by decide +kernel) (by decide +kernel) checked init (by decide +kernel) w hw
  have he' : emit d ⟨0,1⟩ v = some out := he
  rw [emit_zero] at he'
  have ho := Option.some.inj he'
  subst out
  change Scan table w v at hs
  obtain ⟨n,hn⟩ := hs []
  cases n with
  | zero => simp [run0] at hn
  | succ n =>
    exact ⟨n+1,stage v,by omega,⟨_,rfl,hacc⟩,hn⟩
theorem first : run0 table 7 ⟨0,[],[]⟩ = some (stage [z,o,o,o]) := by decide +kernel
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_invariant table good 7 (stage [z,o,o,o]) first ⟨_,rfl,by decide +kernel⟩ closed m hm
#print axioms never
end BB6Coverage.Agent16.Raw44Debt631
