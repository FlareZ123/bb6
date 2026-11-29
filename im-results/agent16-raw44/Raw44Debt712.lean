import ScanRules
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Debt712
open BB6Coverage Agent31Pump BB6Coverage.Agent35.ScanInvariant BB6Coverage.Agent35.ScanRules

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,false => some (some ⟨true,false,1⟩)
  | 4,true => some (some ⟨true,true,5⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | 5,true => some (some ⟨false,true,2⟩)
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
theorem rule11101 (w out : Bits) (h : Scan table ([o]++w) ([z,z]++out)) : Scan table ([o,o,o,z,o]++w) ([z,z,z,o,o,o]++out) :=
  condRec table [o,o,o,z,o] [o] [z,o,o,o] [z,z] [z,z,z,o,o,o] 6 8 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule11100 (w : Bits) : Scan table ([o,o,o,z,z]++w) ([z,z,o,o,o,o]++w) := by
  intro L; exact ⟨11,rfl⟩
theorem rule11111110 (w out : Bits) (h : Scan table ([z,o]++w) ([]++out)) : Scan table ([o,o,o,o,o,o,o,z]++w) ([z,z,z,o,o,o]++out) :=
  condRec table [o,o,o,o,o,o,o,z] [z,o] [o,o,z,o,o,o] [] [z,z,z,o,o,o] 10 10 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule10 (w : Bits) : Scan table ([o,z]++w) ([z,z,o]++w) := by
  intro L; exact ⟨5,rfl⟩
theorem rule11111000 (w out : Bits) (h : Scan table ([]++w) ([]++out)) : Scan table ([o,o,o,o,o,z,z,z]++w) ([z,z,z,o,o,o,z,z]++out) :=
  condRec table [o,o,o,o,o,z,z,z] [] [o,o,o,o,z,o,o,o] [] [z,z,z,o,o,o,z,z] 8 12 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule11111001 (w out : Bits) (h : Scan table ([z,z,z,z,z]++w) ([]++out)) : Scan table ([o,o,o,o,o,z,z,o]++w) ([z,z,z]++out) :=
  condRec table [o,o,o,o,o,z,z,o] [z,z,z,z,z] [o,o,o] [] [z,z,z] 13 3 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule11000 (w out : Bits) (h : Scan table ([]++w) ([]++out)) : Scan table ([o,o,z,z,z]++w) ([z,z,z,z,z]++out) :=
  condRec table [o,o,z,z,z] [] [o,o,o,o,o] [] [z,z,z,z,z] 5 5 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule11001 (w : Bits) : Scan table ([o,o,z,z,o]++w) ([z,z,z,z,z,z]++w) := by
  intro L; exact ⟨11,rfl⟩
def sem (s : Nat) (w v : Bits) : Prop := match s with
  | 0 => Scan table ([]++w) ([]++v)
  | 1 => Scan table ([z]++w) ([]++v)
  | 2 => Scan table ([o]++w) ([]++v)
  | 3 => Scan table ([o]++w) ([z,z]++v)
  | 4 => Scan table ([o,o]++w) ([]++v)
  | 5 => Scan table ([o,o]++w) ([z,z]++v)
  | 6 => Scan table ([o,o,z]++w) ([]++v)
  | 7 => Scan table ([o,o,z,z]++w) ([]++v)
  | 8 => Scan table ([o,o,o]++w) ([]++v)
  | 9 => Scan table ([o,o,o]++w) ([z,z]++v)
  | 10 => Scan table ([o,o,o,z]++w) ([]++v)
  | 11 => Scan table ([o,o,o,z]++w) ([z,z]++v)
  | 12 => Scan table ([o,o,o,o]++w) ([]++v)
  | 13 => Scan table ([o,o,o,o]++w) ([z,z]++v)
  | 14 => Scan table ([o,o,o,o,o]++w) ([]++v)
  | 15 => Scan table ([o,o,o,o,o]++w) ([z,z]++v)
  | 16 => Scan table ([o,o,o,o,o,z]++w) ([]++v)
  | 17 => Scan table ([o,o,o,o,o,z,z]++w) ([]++v)
  | 18 => Scan table ([o,o,o,o,o,o]++w) ([z,z]++v)
  | 19 => Scan table ([o,o,o,o,o,o,o]++w) ([z,z]++v)
  | 20 => w = []++v
  | _ => False
def tickCore : Tick := fun s b => match s,b with
  | 0,false => some (1,[])
  | 0,true => some (2,[])
  | 1,false => some (20,[o,o,o])
  | 1,true => some (2,[z])
  | 2,false => some (20,[z,z,o])
  | 2,true => some (4,[])
  | 3,true => some (5,[])
  | 4,false => some (6,[])
  | 4,true => some (8,[])
  | 5,true => some (9,[])
  | 6,false => some (7,[])
  | 7,false => some (0,[z,z,z,z,z])
  | 7,true => some (20,[z,z,z,z,z,z])
  | 8,false => some (10,[])
  | 8,true => some (12,[])
  | 9,false => some (11,[])
  | 9,true => some (13,[])
  | 10,true => some (3,[z,z,z,o,o,o])
  | 11,false => some (20,[o,o,o,o])
  | 11,true => some (3,[z,o,o,o])
  | 12,true => some (14,[])
  | 13,true => some (15,[])
  | 14,false => some (16,[])
  | 15,true => some (18,[])
  | 16,false => some (17,[])
  | 17,false => some (0,[z,z,z,o,o,o,z,z])
  | 17,true => some (20,[z,z,z,o,o,o,z,z,z])
  | 18,true => some (19,[])
  | 19,false => some (2,[z,o,o,o,z])
  | 20,false => some (20,[z])
  | 20,true => some (20,[o])
  | _,_ => none
def finishCore : Finish := fun s => match s with
  | 4 => some [z,z,z,z,z,o,o,o]
  | 8 => some [z,z,o,o,o,o]
  | 13 => some [z,z,z,z,o]
  | 14 => some [z,z,z,o,o,o,z,z,o,o,o]
  | 20 => some []
  | _ => none
def tick : Tick := fun s b => if s < 21 then tickCore s b else none
def finish : Finish := fun s => if s < 21 then finishCore s else none
theorem tick_sound : ∀ s b t u w v, tick s b = some (t,u) → sem t w v → sem s (b::w) (u++v) := by
  intro s b t u w v h hs
  have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 ∨ s = 15 ∨ s = 16 ∨ s = 17 ∨ s = 18 ∨ s = 19 ∨ s = 20 ∨ 21 ≤ s := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hlarge
  all_goals try (simp only [tick,show ¬s < 21 by omega,if_false] at h)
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
  · change w = []++v at hs
    subst w
    change Scan table ([o,z]++([]++v)) ([z,z,o]++v)
    exact rule10 ([]++([]++v))
  · exact hs
  · exact hs
  · exact hs
  · exact hs
  · exact hs
  · exact hs
  · change Scan table ([]++w) ([]++v) at hs
    change Scan table ([o,o,z,z,z]++w) ([z,z,z,z,z]++v)
    exact rule11000 ([]++w) ([]++v) (by exact hs)
  · change w = []++v at hs
    subst w
    change Scan table ([o,o,z,z,o]++([]++v)) ([z,z,z,z,z,z]++v)
    exact rule11001 ([]++([]++v))
  · exact hs
  · exact hs
  · exact hs
  · exact hs
  · change Scan table ([o]++w) ([z,z]++v) at hs
    change Scan table ([o,o,o,z,o]++w) ([z,z,z,o,o,o]++v)
    exact rule11101 ([]++w) ([]++v) (by exact hs)
  · change w = []++v at hs
    subst w
    change Scan table ([o,o,o,z,z]++([]++v)) ([z,z,o,o,o,o]++v)
    exact rule11100 ([]++([]++v))
  · change Scan table ([o]++w) ([z,z]++v) at hs
    change Scan table ([o,o,o,z,o]++w) ([z,z,z,o,o,o]++v)
    exact rule11101 ([]++w) ([]++v) (by exact hs)
  · exact hs
  · exact hs
  · exact hs
  · exact hs
  · exact hs
  · change Scan table ([]++w) ([]++v) at hs
    change Scan table ([o,o,o,o,o,z,z,z]++w) ([z,z,z,o,o,o,z,z]++v)
    exact rule11111000 ([]++w) ([]++v) (by exact hs)
  · change w = []++v at hs
    subst w
    change Scan table ([o,o,o,o,o,z,z,o]++([]++v)) ([z,z,z,o,o,o,z,z,z]++v)
    exact rule11111001 ([]++([]++v)) ([o,o,o,z,z,z]++v) (by exact rule00 ([z,z,z]++([]++v)))
  · exact hs
  · change Scan table ([o]++w) ([]++v) at hs
    change Scan table ([o,o,o,o,o,o,o,z]++w) ([z,z,z,o,o,o,z]++v)
    exact rule11111110 ([]++w) ([z]++v) (by exact rule01 ([]++w) ([]++v) (by exact hs))
  · change w = []++v at hs
    change [z]++w = [z]++v
    rw [hs]; rfl
  · change w = []++v at hs
    change [o]++w = [o]++v
    rw [hs]; rfl
theorem finish_sound : ∀ s v, finish s = some v → sem s [] v := by
  intro s v h
  have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 ∨ s = 15 ∨ s = 16 ∨ s = 17 ∨ s = 18 ∨ s = 19 ∨ s = 20 ∨ 21 ≤ s := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hlarge
  all_goals try (simp only [finish,show ¬s < 21 by omega,if_false] at h)
  all_goals simp [finish,finishCore] at h
  all_goals subst v
  · intro L; exact ⟨15,rfl⟩
  · intro L; exact ⟨11,rfl⟩
  · intro L; exact ⟨19,rfl⟩
  · intro L; exact ⟨25,rfl⟩
  · rfl
def d : DFA := ⟨#[(0,0),(2,3),(4,5),(0,6),(7,0),(0,8),(0,9),(0,10),(0,11),(12,0),(0,13),(0,0),(0,14),(0,15),(0,16),(17,18),(0,19),(20,21),(0,22),(23,18),(24,0),(0,25),(0,26),(27,28),(8,0),(0,29),(0,27),(30,0),(0,31),(32,33),(34,35),(0,36),(37,38),(0,39),(0,40),(0,41),(42,33),(43,0),(0,44),(0,45),(0,46),(0,46),(47,48),(49,34),(0,50),(0,47),(0,51),(52,0),(0,53),(0,54),(55,56),(57,0),(35,34),(0,58),(0,59),(60,38),(0,61),(62,0),(63,56),(0,64),(65,0),(0,66),(67,41),(68,48),(57,0),(49,35),(0,68),(69,46),(70,0),(64,0),(35,35)], #[false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]⟩
def rows : List Row := [
  ⟨1,0,⟨0,1⟩⟩,
  ⟨2,1,⟨0,1⟩⟩,
  ⟨3,2,⟨0,1⟩⟩,
  ⟨4,20,⟨0,9⟩⟩,
  ⟨5,2,⟨0,2⟩⟩,
  ⟨6,4,⟨0,1⟩⟩,
  ⟨7,20,⟨0,12⟩⟩,
  ⟨8,4,⟨0,2⟩⟩,
  ⟨9,8,⟨0,1⟩⟩,
  ⟨10,20,⟨0,14⟩⟩,
  ⟨11,8,⟨0,2⟩⟩,
  ⟨12,10,⟨0,1⟩⟩,
  ⟨13,20,⟨0,16⟩⟩,
  ⟨14,3,⟨0,15⟩⟩,
  ⟨15,20,⟨0,19⟩⟩,
  ⟨16,5,⟨0,15⟩⟩,
  ⟨17,20,⟨0,23⟩⟩,
  ⟨18,20,⟨0,18⟩⟩,
  ⟨19,9,⟨0,15⟩⟩,
  ⟨20,20,⟨0,27⟩⟩,
  ⟨21,20,⟨0,28⟩⟩,
  ⟨22,20,⟨0,22⟩⟩,
  ⟨23,11,⟨0,15⟩⟩,
  ⟨18,13,⟨0,15⟩⟩,
  ⟨24,20,⟨0,30⟩⟩,
  ⟨25,20,⟨0,31⟩⟩,
  ⟨26,20,⟨0,26⟩⟩,
  ⟨27,20,⟨0,27⟩⟩,
  ⟨28,3,⟨0,29⟩⟩,
  ⟨22,15,⟨0,15⟩⟩,
  ⟨8,20,⟨0,34⟩⟩,
  ⟨29,20,⟨0,36⟩⟩,
  ⟨30,20,⟨0,30⟩⟩,
  ⟨31,5,⟨0,29⟩⟩,
  ⟨26,18,⟨0,15⟩⟩,
  ⟨11,20,⟨0,40⟩⟩,
  ⟨32,20,⟨0,42⟩⟩,
  ⟨33,20,⟨0,33⟩⟩,
  ⟨34,20,⟨0,34⟩⟩,
  ⟨35,20,⟨0,35⟩⟩,
  ⟨36,9,⟨0,29⟩⟩,
  ⟨27,19,⟨0,15⟩⟩,
  ⟨37,20,⟨0,47⟩⟩,
  ⟨38,20,⟨0,48⟩⟩,
  ⟨39,20,⟨0,39⟩⟩,
  ⟨40,20,⟨0,40⟩⟩,
  ⟨41,20,⟨0,41⟩⟩,
  ⟨42,11,⟨0,29⟩⟩,
  ⟨33,13,⟨0,29⟩⟩,
  ⟨30,2,⟨0,32⟩⟩,
  ⟨43,20,⟨0,52⟩⟩,
  ⟨44,20,⟨0,53⟩⟩,
  ⟨45,20,⟨0,45⟩⟩,
  ⟨46,20,⟨0,46⟩⟩,
  ⟨47,20,⟨0,47⟩⟩,
  ⟨48,3,⟨0,50⟩⟩,
  ⟨39,15,⟨0,29⟩⟩,
  ⟨35,4,⟨0,32⟩⟩,
  ⟨49,20,⟨0,35⟩⟩,
  ⟨50,20,⟨0,58⟩⟩,
  ⟨51,20,⟨0,51⟩⟩,
  ⟨52,20,⟨0,52⟩⟩,
  ⟨53,5,⟨0,50⟩⟩,
  ⟨45,18,⟨0,29⟩⟩,
  ⟨41,8,⟨0,32⟩⟩,
  ⟨54,20,⟨0,41⟩⟩,
  ⟨55,20,⟨0,63⟩⟩,
  ⟨56,20,⟨0,56⟩⟩,
  ⟨57,20,⟨0,57⟩⟩,
  ⟨58,9,⟨0,50⟩⟩,
  ⟨47,19,⟨0,29⟩⟩,
  ⟨46,12,⟨0,32⟩⟩,
  ⟨59,20,⟨0,46⟩⟩,
  ⟨60,20,⟨0,68⟩⟩,
  ⟨61,20,⟨0,61⟩⟩,
  ⟨62,20,⟨0,62⟩⟩,
  ⟨63,11,⟨0,50⟩⟩,
  ⟨56,13,⟨0,50⟩⟩,
  ⟨52,2,⟨0,55⟩⟩,
  ⟨51,14,⟨0,32⟩⟩,
  ⟨64,20,⟨0,51⟩⟩,
  ⟨65,20,⟨0,70⟩⟩,
  ⟨66,20,⟨0,66⟩⟩,
  ⟨67,20,⟨0,67⟩⟩,
  ⟨68,20,⟨0,68⟩⟩,
  ⟨61,15,⟨0,50⟩⟩,
  ⟨34,4,⟨0,55⟩⟩,
  ⟨57,16,⟨0,32⟩⟩,
  ⟨69,20,⟨0,69⟩⟩,
  ⟨70,20,⟨0,70⟩⟩,
  ⟨66,18,⟨0,50⟩⟩,
  ⟨40,8,⟨0,55⟩⟩,
  ⟨62,17,⟨0,32⟩⟩,
  ⟨64,20,⟨0,64⟩⟩,
  ⟨68,19,⟨0,50⟩⟩,
  ⟨46,12,⟨0,55⟩⟩,
  ⟨67,0,⟨0,62⟩⟩,
  ⟨41,20,⟨0,67⟩⟩,
  ⟨70,2,⟨0,55⟩⟩,
  ⟨51,14,⟨0,55⟩⟩,
  ⟨69,1,⟨0,62⟩⟩,
  ⟨46,2,⟨0,62⟩⟩,
  ⟨35,4,⟨0,55⟩⟩,
  ⟨57,16,⟨0,55⟩⟩,
  ⟨51,4,⟨0,62⟩⟩,
  ⟨41,8,⟨0,55⟩⟩,
  ⟨62,17,⟨0,55⟩⟩,
  ⟨57,6,⟨0,62⟩⟩,
  ⟨62,7,⟨0,62⟩⟩]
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
end BB6Coverage.Agent16.Raw44Debt712
