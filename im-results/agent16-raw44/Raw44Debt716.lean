import ScanRules
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Debt716
open BB6Coverage Agent31Pump BB6Coverage.Agent35.ScanInvariant BB6Coverage.Agent35.ScanRules

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,false => some (some ⟨true,true,3⟩)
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
theorem rule111111100 (w out : Bits) (h : Scan table ([z,o,o]++w) ([]++out)) : Scan table ([o,o,o,o,o,o,o,z,z]++w) ([z,z,z,o,o,o]++out) :=
  condRec table [o,o,o,o,o,o,o,z,z] [z,o,o] [o,o,z,o,o,o] [] [z,z,z,o,o,o] 12 10 (by intro L R; rfl) (by intro L R; rfl) w out h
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
  | 14 => Scan table ([o,o,o,o,o]++w) ([z,z]++v)
  | 15 => Scan table ([o,o,o,o,o,o]++w) ([z,z]++v)
  | 16 => Scan table ([o,o,o,o,o,o,o]++w) ([z,z]++v)
  | 17 => Scan table ([o,o,o,o,o,o,o,z]++w) ([z,z]++v)
  | 18 => w = []++v
  | _ => False
def tickCore : Tick := fun s b => match s,b with
  | 0,false => some (1,[])
  | 0,true => some (2,[])
  | 1,false => some (18,[o,o,o])
  | 1,true => some (2,[z])
  | 2,true => some (4,[])
  | 3,true => some (5,[])
  | 4,false => some (6,[])
  | 4,true => some (8,[])
  | 5,true => some (9,[])
  | 6,false => some (7,[])
  | 7,false => some (0,[z,z,z,z,z])
  | 7,true => some (18,[z,z,z,z,z,z])
  | 8,false => some (10,[])
  | 8,true => some (12,[])
  | 9,false => some (11,[])
  | 9,true => some (13,[])
  | 10,true => some (3,[z,z,z,o,o,o])
  | 11,false => some (18,[o,o,o,o])
  | 11,true => some (3,[z,o,o,o])
  | 13,true => some (14,[])
  | 14,true => some (15,[])
  | 15,true => some (16,[])
  | 16,false => some (17,[])
  | 17,false => some (4,[z,o,o,o,z])
  | 18,false => some (18,[z])
  | 18,true => some (18,[o])
  | _,_ => none
def finishCore : Finish := fun s => match s with
  | 4 => some [z,z,z,z,z,o,o,o]
  | 8 => some [z,z,o,o,o,o]
  | 12 => some [z,z,z,z,z,z,z,z,z,o,o,o]
  | 13 => some [z,z,z,z,z,z,z,o,o,o]
  | 18 => some []
  | _ => none
def tick : Tick := fun s b => if s < 19 then tickCore s b else none
def finish : Finish := fun s => if s < 19 then finishCore s else none
theorem tick_sound : ∀ s b t u w v, tick s b = some (t,u) → sem t w v → sem s (b::w) (u++v) := by
  intro s b t u w v h hs
  have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 ∨ s = 15 ∨ s = 16 ∨ s = 17 ∨ s = 18 ∨ 19 ≤ s := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hlarge
  all_goals try (simp only [tick,show ¬s < 19 by omega,if_false] at h)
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
  · change Scan table ([o,o]++w) ([]++v) at hs
    change Scan table ([o,o,o,o,o,o,o,z,z]++w) ([z,z,z,o,o,o,z]++v)
    exact rule111111100 ([]++w) ([z]++v) (by exact rule01 ([o]++w) ([]++v) (by exact hs))
  · change w = []++v at hs
    change [z]++w = [z]++v
    rw [hs]; rfl
  · change w = []++v at hs
    change [o]++w = [o]++v
    rw [hs]; rfl
theorem finish_sound : ∀ s v, finish s = some v → sem s [] v := by
  intro s v h
  have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 ∨ s = 15 ∨ s = 16 ∨ s = 17 ∨ s = 18 ∨ 19 ≤ s := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hlarge
  all_goals try (simp only [finish,show ¬s < 19 by omega,if_false] at h)
  all_goals simp [finish,finishCore] at h
  all_goals subst v
  · intro L; exact ⟨15,rfl⟩
  · intro L; exact ⟨11,rfl⟩
  · intro L; exact ⟨31,rfl⟩
  · intro L; exact ⟨31,rfl⟩
  · rfl
def d : DFA := ⟨#[(0,0),(2,3),(4,5),(0,6),(7,0),(0,8),(0,9),(0,10),(0,11),(12,0),(0,13),(0,0),(0,14),(0,15),(0,16),(17,18),(0,19),(20,21),(0,22),(23,18),(24,0),(0,25),(0,26),(27,28),(29,0),(0,30),(0,27),(31,0),(0,32),(33,0),(34,35),(36,0),(0,37),(38,0),(39,40),(0,41),(42,0),(43,35),(44,0),(45,0),(0,46),(0,47),(48,0),(49,50),(0,5),(51,0),(0,52),(0,49),(53,54),(55,0),(0,56),(57,0),(58,59),(60,61),(0,62),(63,0),(0,64),(65,0),(66,40),(0,67),(68,0),(0,69),(0,70),(71,0),(72,59),(73,74),(75,0),(0,76),(77,0),(77,11),(77,0),(78,0),(79,50),(80,62),(0,81),(82,0),(0,79),(83,0),(73,54),(60,0),(68,44),(0,68),(84,0),(85,54),(86,0),(60,62),(85,74)], #[false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]⟩
def rows : List Row := [
  ⟨1,0,⟨0,1⟩⟩,
  ⟨2,1,⟨0,1⟩⟩,
  ⟨3,2,⟨0,1⟩⟩,
  ⟨4,18,⟨0,9⟩⟩,
  ⟨5,2,⟨0,2⟩⟩,
  ⟨6,4,⟨0,1⟩⟩,
  ⟨7,18,⟨0,12⟩⟩,
  ⟨8,4,⟨0,2⟩⟩,
  ⟨9,8,⟨0,1⟩⟩,
  ⟨10,18,⟨0,14⟩⟩,
  ⟨11,8,⟨0,2⟩⟩,
  ⟨12,10,⟨0,1⟩⟩,
  ⟨13,18,⟨0,16⟩⟩,
  ⟨14,3,⟨0,15⟩⟩,
  ⟨15,18,⟨0,19⟩⟩,
  ⟨16,5,⟨0,15⟩⟩,
  ⟨17,18,⟨0,23⟩⟩,
  ⟨18,18,⟨0,18⟩⟩,
  ⟨19,9,⟨0,15⟩⟩,
  ⟨20,18,⟨0,27⟩⟩,
  ⟨21,18,⟨0,28⟩⟩,
  ⟨22,18,⟨0,22⟩⟩,
  ⟨23,11,⟨0,15⟩⟩,
  ⟨18,13,⟨0,15⟩⟩,
  ⟨24,18,⟨0,31⟩⟩,
  ⟨25,18,⟨0,32⟩⟩,
  ⟨26,18,⟨0,26⟩⟩,
  ⟨27,18,⟨0,27⟩⟩,
  ⟨28,3,⟨0,30⟩⟩,
  ⟨22,14,⟨0,15⟩⟩,
  ⟨29,18,⟨0,36⟩⟩,
  ⟨30,18,⟨0,37⟩⟩,
  ⟨31,18,⟨0,31⟩⟩,
  ⟨32,5,⟨0,30⟩⟩,
  ⟨26,15,⟨0,15⟩⟩,
  ⟨33,18,⟨0,42⟩⟩,
  ⟨34,18,⟨0,43⟩⟩,
  ⟨35,18,⟨0,35⟩⟩,
  ⟨36,18,⟨0,36⟩⟩,
  ⟨37,9,⟨0,30⟩⟩,
  ⟨27,16,⟨0,15⟩⟩,
  ⟨38,18,⟨0,48⟩⟩,
  ⟨39,18,⟨0,49⟩⟩,
  ⟨40,18,⟨0,50⟩⟩,
  ⟨41,18,⟨0,41⟩⟩,
  ⟨42,18,⟨0,42⟩⟩,
  ⟨43,11,⟨0,30⟩⟩,
  ⟨35,13,⟨0,30⟩⟩,
  ⟨31,17,⟨0,15⟩⟩,
  ⟨44,18,⟨0,53⟩⟩,
  ⟨45,18,⟨0,55⟩⟩,
  ⟨46,18,⟨0,56⟩⟩,
  ⟨47,18,⟨0,47⟩⟩,
  ⟨48,18,⟨0,48⟩⟩,
  ⟨49,18,⟨0,49⟩⟩,
  ⟨50,3,⟨0,52⟩⟩,
  ⟨41,14,⟨0,30⟩⟩,
  ⟨36,4,⟨0,34⟩⟩,
  ⟨5,18,⟨0,61⟩⟩,
  ⟨51,18,⟨0,63⟩⟩,
  ⟨52,18,⟨0,64⟩⟩,
  ⟨53,18,⟨0,53⟩⟩,
  ⟨54,18,⟨0,54⟩⟩,
  ⟨55,18,⟨0,55⟩⟩,
  ⟨56,5,⟨0,52⟩⟩,
  ⟨47,15,⟨0,30⟩⟩,
  ⟨42,6,⟨0,34⟩⟩,
  ⟨8,18,⟨0,69⟩⟩,
  ⟨57,18,⟨0,71⟩⟩,
  ⟨58,18,⟨0,72⟩⟩,
  ⟨59,18,⟨0,59⟩⟩,
  ⟨60,18,⟨0,60⟩⟩,
  ⟨61,18,⟨0,61⟩⟩,
  ⟨62,18,⟨0,62⟩⟩,
  ⟨63,18,⟨0,63⟩⟩,
  ⟨64,9,⟨0,52⟩⟩,
  ⟨49,16,⟨0,30⟩⟩,
  ⟨48,7,⟨0,34⟩⟩,
  ⟨11,18,⟨0,11⟩⟩,
  ⟨65,18,⟨0,78⟩⟩,
  ⟨66,18,⟨0,79⟩⟩,
  ⟨67,18,⟨0,67⟩⟩,
  ⟨68,18,⟨0,68⟩⟩,
  ⟨69,18,⟨0,69⟩⟩,
  ⟨70,18,⟨0,70⟩⟩,
  ⟨71,18,⟨0,71⟩⟩,
  ⟨72,11,⟨0,52⟩⟩,
  ⟨59,13,⟨0,52⟩⟩,
  ⟨55,17,⟨0,30⟩⟩,
  ⟨53,0,⟨0,65⟩⟩,
  ⟨54,18,⟨0,73⟩⟩,
  ⟨73,18,⟨0,73⟩⟩,
  ⟨74,18,⟨0,54⟩⟩,
  ⟨75,18,⟨0,60⟩⟩,
  ⟨76,18,⟨0,76⟩⟩,
  ⟨77,18,⟨0,77⟩⟩,
  ⟨78,18,⟨0,78⟩⟩,
  ⟨79,18,⟨0,79⟩⟩,
  ⟨67,14,⟨0,52⟩⟩,
  ⟨63,4,⟨0,58⟩⟩,
  ⟨60,1,⟨0,65⟩⟩,
  ⟨61,2,⟨0,65⟩⟩,
  ⟨80,18,⟨0,80⟩⟩,
  ⟨81,18,⟨0,62⟩⟩,
  ⟨82,18,⟨0,68⟩⟩,
  ⟨83,18,⟨0,83⟩⟩,
  ⟨76,15,⟨0,52⟩⟩,
  ⟨71,6,⟨0,58⟩⟩,
  ⟨69,4,⟨0,65⟩⟩,
  ⟨44,18,⟨0,44⟩⟩,
  ⟨68,18,⟨0,70⟩⟩,
  ⟨84,18,⟨0,77⟩⟩,
  ⟨85,18,⟨0,85⟩⟩,
  ⟨79,16,⟨0,52⟩⟩,
  ⟨78,7,⟨0,58⟩⟩,
  ⟨77,6,⟨0,65⟩⟩,
  ⟨11,8,⟨0,65⟩⟩,
  ⟨5,18,⟨0,5⟩⟩,
  ⟨86,18,⟨0,83⟩⟩,
  ⟨60,17,⟨0,52⟩⟩,
  ⟨73,0,⟨0,86⟩⟩,
  ⟨54,18,⟨0,85⟩⟩,
  ⟨83,7,⟨0,65⟩⟩,
  ⟨8,18,⟨0,8⟩⟩,
  ⟨68,4,⟨0,58⟩⟩,
  ⟨80,1,⟨0,86⟩⟩,
  ⟨62,2,⟨0,86⟩⟩,
  ⟨85,0,⟨0,83⟩⟩,
  ⟨77,6,⟨0,58⟩⟩,
  ⟨44,2,⟨0,85⟩⟩,
  ⟨70,4,⟨0,86⟩⟩,
  ⟨60,1,⟨0,83⟩⟩,
  ⟨62,2,⟨0,83⟩⟩,
  ⟨83,7,⟨0,58⟩⟩,
  ⟨5,4,⟨0,85⟩⟩,
  ⟨77,6,⟨0,86⟩⟩,
  ⟨70,4,⟨0,83⟩⟩,
  ⟨85,0,⟨0,86⟩⟩,
  ⟨8,8,⟨0,85⟩⟩,
  ⟨83,7,⟨0,86⟩⟩,
  ⟨77,6,⟨0,83⟩⟩,
  ⟨60,1,⟨0,86⟩⟩,
  ⟨11,12,⟨0,85⟩⟩,
  ⟨83,7,⟨0,83⟩⟩]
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
end BB6Coverage.Agent16.Raw44Debt716
