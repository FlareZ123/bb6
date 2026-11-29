import ScanRules
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Debt653
open BB6Coverage Agent31Pump BB6Coverage.Agent35.ScanInvariant BB6Coverage.Agent35.ScanRules

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,2⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,false => some (some ⟨false,true,5⟩)
  | 4,true => some (some ⟨true,true,0⟩)
  | 5,false => some (some ⟨false,false,3⟩)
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
theorem rule111111100 (w out : Bits) (h : Scan table ([o,o,z]++w) ([]++out)) : Scan table ([o,o,o,o,o,o,o,z,z]++w) ([z,z,z,o,o,o]++out) :=
  condRec table [o,o,o,o,o,o,o,z,z] [o,o,z] [o,o,z,o,o,o] [] [z,z,z,o,o,o] 12 10 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule1100 (w out : Bits) (h : Scan table ([]++w) ([]++out)) : Scan table ([o,o,z,z]++w) ([z,z,z,z]++out) :=
  condRec table [o,o,z,z] [] [o,o,o,o] [] [z,z,z,z] 4 4 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule1101 (w : Bits) : Scan table ([o,o,z,o]++w) ([z,z,z,z,z]++w) := by
  intro L; exact ⟨9,rfl⟩
def sem (s : Nat) (w v : Bits) : Prop := match s with
  | 0 => Scan table ([]++w) ([]++v)
  | 1 => Scan table ([z]++w) ([]++v)
  | 2 => Scan table ([o]++w) ([]++v)
  | 3 => Scan table ([o]++w) ([z,z]++v)
  | 4 => Scan table ([o,o]++w) ([]++v)
  | 5 => Scan table ([o,o]++w) ([z,z]++v)
  | 6 => Scan table ([o,o,z]++w) ([]++v)
  | 7 => Scan table ([o,o,o]++w) ([]++v)
  | 8 => Scan table ([o,o,o]++w) ([z,z]++v)
  | 9 => Scan table ([o,o,o,z]++w) ([]++v)
  | 10 => Scan table ([o,o,o,z]++w) ([z,z]++v)
  | 11 => Scan table ([o,o,o,o]++w) ([]++v)
  | 12 => Scan table ([o,o,o,o]++w) ([z,z]++v)
  | 13 => Scan table ([o,o,o,o,o]++w) ([z,z]++v)
  | 14 => Scan table ([o,o,o,o,o,o]++w) ([z,z]++v)
  | 15 => Scan table ([o,o,o,o,o,o,o]++w) ([z,z]++v)
  | 16 => Scan table ([o,o,o,o,o,o,o,z]++w) ([z,z]++v)
  | 17 => w = []++v
  | _ => False
def tickCore : Tick := fun s b => match s,b with
  | 0,false => some (1,[])
  | 0,true => some (2,[])
  | 1,false => some (17,[o,o,o])
  | 1,true => some (2,[z])
  | 2,true => some (4,[])
  | 3,true => some (5,[])
  | 4,false => some (6,[])
  | 4,true => some (7,[])
  | 5,true => some (8,[])
  | 6,false => some (0,[z,z,z,z])
  | 6,true => some (17,[z,z,z,z,z])
  | 7,false => some (9,[])
  | 7,true => some (11,[])
  | 8,false => some (10,[])
  | 8,true => some (12,[])
  | 9,true => some (3,[z,z,z,o,o,o])
  | 10,false => some (17,[o,o,o,o])
  | 10,true => some (3,[z,o,o,o])
  | 12,true => some (13,[])
  | 13,true => some (14,[])
  | 14,true => some (15,[])
  | 15,false => some (16,[])
  | 16,false => some (6,[z,o,o,o])
  | 17,false => some (17,[z])
  | 17,true => some (17,[o])
  | _,_ => none
def finishCore : Finish := fun s => match s with
  | 4 => some [z,z,z,z,o,o,o]
  | 7 => some [z,z,o,o,o,o]
  | 11 => some [z,z,z,z,z,z,z,o,o,o]
  | 12 => some [z,z,z,z,z,o,o,o]
  | 17 => some []
  | _ => none
def tick : Tick := fun s b => if s < 18 then tickCore s b else none
def finish : Finish := fun s => if s < 18 then finishCore s else none
theorem tick_sound : ∀ s b t u w v, tick s b = some (t,u) → sem t w v → sem s (b::w) (u++v) := by
  intro s b t u w v h hs
  have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 ∨ s = 15 ∨ s = 16 ∨ s = 17 ∨ 18 ≤ s := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hlarge
  all_goals try (simp only [tick,show ¬s < 18 by omega,if_false] at h)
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
  · change Scan table ([]++w) ([]++v) at hs
    change Scan table ([o,o,z,z]++w) ([z,z,z,z]++v)
    exact rule1100 ([]++w) ([]++v) (by exact hs)
  · change w = []++v at hs
    subst w
    change Scan table ([o,o,z,o]++([]++v)) ([z,z,z,z,z]++v)
    exact rule1101 ([]++([]++v))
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
  · change Scan table ([o,o,z]++w) ([]++v) at hs
    change Scan table ([o,o,o,o,o,o,o,z,z]++w) ([z,z,z,o,o,o]++v)
    exact rule111111100 ([]++w) ([]++v) (by exact hs)
  · change w = []++v at hs
    change [z]++w = [z]++v
    rw [hs]; rfl
  · change w = []++v at hs
    change [o]++w = [o]++v
    rw [hs]; rfl
theorem finish_sound : ∀ s v, finish s = some v → sem s [] v := by
  intro s v h
  have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 ∨ s = 15 ∨ s = 16 ∨ s = 17 ∨ 18 ≤ s := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hlarge
  all_goals try (simp only [finish,show ¬s < 18 by omega,if_false] at h)
  all_goals simp [finish,finishCore] at h
  all_goals subst v
  · intro L; exact ⟨13,rfl⟩
  · intro L; exact ⟨11,rfl⟩
  · intro L; exact ⟨25,rfl⟩
  · intro L; exact ⟨25,rfl⟩
  · rfl
def d : DFA := ⟨#[(0,0),(2,3),(4,5),(0,6),(7,0),(0,8),(0,9),(0,10),(0,11),(12,0),(0,13),(0,0),(0,14),(0,15),(0,16),(17,18),(0,19),(20,21),(0,22),(23,18),(24,0),(0,25),(0,26),(27,28),(29,0),(0,30),(0,27),(31,0),(0,32),(33,0),(34,35),(36,0),(0,37),(0,5),(38,39),(0,40),(41,42),(43,35),(44,0),(0,45),(0,46),(47,48),(0,49),(50,51),(52,0),(0,53),(0,50),(54,0),(0,55),(0,56),(57,0),(0,58),(59,60),(61,62),(63,0),(63,11),(63,0),(64,0),(0,65),(66,49),(0,67),(68,39),(0,69),(70,42),(59,42),(71,62),(54,33),(0,54),(72,0),(0,73),(47,49),(47,51),(74,0),(0,47),(70,60)], #[false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]⟩
def rows : List Row := [
  ⟨1,0,⟨0,1⟩⟩,
  ⟨2,1,⟨0,1⟩⟩,
  ⟨3,2,⟨0,1⟩⟩,
  ⟨4,17,⟨0,9⟩⟩,
  ⟨5,2,⟨0,2⟩⟩,
  ⟨6,4,⟨0,1⟩⟩,
  ⟨7,17,⟨0,12⟩⟩,
  ⟨8,4,⟨0,2⟩⟩,
  ⟨9,7,⟨0,1⟩⟩,
  ⟨10,17,⟨0,14⟩⟩,
  ⟨11,7,⟨0,2⟩⟩,
  ⟨12,9,⟨0,1⟩⟩,
  ⟨13,17,⟨0,16⟩⟩,
  ⟨14,3,⟨0,15⟩⟩,
  ⟨15,17,⟨0,19⟩⟩,
  ⟨16,5,⟨0,15⟩⟩,
  ⟨17,17,⟨0,23⟩⟩,
  ⟨18,17,⟨0,18⟩⟩,
  ⟨19,8,⟨0,15⟩⟩,
  ⟨20,17,⟨0,27⟩⟩,
  ⟨21,17,⟨0,28⟩⟩,
  ⟨22,17,⟨0,22⟩⟩,
  ⟨23,10,⟨0,15⟩⟩,
  ⟨18,12,⟨0,15⟩⟩,
  ⟨24,17,⟨0,31⟩⟩,
  ⟨25,17,⟨0,32⟩⟩,
  ⟨26,17,⟨0,26⟩⟩,
  ⟨27,17,⟨0,27⟩⟩,
  ⟨28,3,⟨0,30⟩⟩,
  ⟨22,13,⟨0,15⟩⟩,
  ⟨29,17,⟨0,36⟩⟩,
  ⟨30,17,⟨0,37⟩⟩,
  ⟨31,17,⟨0,31⟩⟩,
  ⟨32,5,⟨0,30⟩⟩,
  ⟨26,14,⟨0,15⟩⟩,
  ⟨33,17,⟨0,41⟩⟩,
  ⟨34,17,⟨0,43⟩⟩,
  ⟨35,17,⟨0,35⟩⟩,
  ⟨36,17,⟨0,36⟩⟩,
  ⟨37,8,⟨0,30⟩⟩,
  ⟨27,15,⟨0,15⟩⟩,
  ⟨5,17,⟨0,48⟩⟩,
  ⟨38,17,⟨0,50⟩⟩,
  ⟨39,17,⟨0,51⟩⟩,
  ⟨40,17,⟨0,40⟩⟩,
  ⟨41,17,⟨0,41⟩⟩,
  ⟨42,17,⟨0,42⟩⟩,
  ⟨43,10,⟨0,30⟩⟩,
  ⟨35,12,⟨0,30⟩⟩,
  ⟨31,16,⟨0,15⟩⟩,
  ⟨8,17,⟨0,55⟩⟩,
  ⟨44,17,⟨0,57⟩⟩,
  ⟨45,17,⟨0,58⟩⟩,
  ⟨46,17,⟨0,46⟩⟩,
  ⟨47,17,⟨0,47⟩⟩,
  ⟨48,17,⟨0,48⟩⟩,
  ⟨49,17,⟨0,49⟩⟩,
  ⟨50,17,⟨0,50⟩⟩,
  ⟨51,3,⟨0,53⟩⟩,
  ⟨40,13,⟨0,30⟩⟩,
  ⟨36,6,⟨0,30⟩⟩,
  ⟨11,17,⟨0,11⟩⟩,
  ⟨52,17,⟨0,64⟩⟩,
  ⟨53,17,⟨0,65⟩⟩,
  ⟨54,17,⟨0,54⟩⟩,
  ⟨55,17,⟨0,55⟩⟩,
  ⟨56,17,⟨0,56⟩⟩,
  ⟨57,17,⟨0,57⟩⟩,
  ⟨58,5,⟨0,53⟩⟩,
  ⟨46,14,⟨0,30⟩⟩,
  ⟨41,0,⟨0,52⟩⟩,
  ⟨42,17,⟨0,59⟩⟩,
  ⟨59,17,⟨0,59⟩⟩,
  ⟨60,17,⟨0,42⟩⟩,
  ⟨61,17,⟨0,71⟩⟩,
  ⟨62,17,⟨0,62⟩⟩,
  ⟨63,17,⟨0,63⟩⟩,
  ⟨64,17,⟨0,64⟩⟩,
  ⟨65,8,⟨0,53⟩⟩,
  ⟨50,15,⟨0,30⟩⟩,
  ⟨47,1,⟨0,52⟩⟩,
  ⟨48,2,⟨0,52⟩⟩,
  ⟨66,17,⟨0,66⟩⟩,
  ⟨67,17,⟨0,49⟩⟩,
  ⟨68,17,⟨0,47⟩⟩,
  ⟨69,17,⟨0,69⟩⟩,
  ⟨70,17,⟨0,70⟩⟩,
  ⟨71,10,⟨0,53⟩⟩,
  ⟨62,12,⟨0,53⟩⟩,
  ⟨57,16,⟨0,30⟩⟩,
  ⟨55,4,⟨0,52⟩⟩,
  ⟨33,17,⟨0,33⟩⟩,
  ⟨54,17,⟨0,56⟩⟩,
  ⟨72,17,⟨0,54⟩⟩,
  ⟨73,17,⟨0,73⟩⟩,
  ⟨69,13,⟨0,53⟩⟩,
  ⟨64,6,⟨0,53⟩⟩,
  ⟨63,6,⟨0,52⟩⟩,
  ⟨11,7,⟨0,52⟩⟩,
  ⟨5,17,⟨0,5⟩⟩,
  ⟨74,17,⟨0,63⟩⟩,
  ⟨73,14,⟨0,53⟩⟩,
  ⟨59,0,⟨0,74⟩⟩,
  ⟨42,17,⟨0,70⟩⟩,
  ⟨70,0,⟨0,63⟩⟩,
  ⟨8,17,⟨0,8⟩⟩,
  ⟨47,15,⟨0,53⟩⟩,
  ⟨66,1,⟨0,74⟩⟩,
  ⟨49,2,⟨0,74⟩⟩,
  ⟨47,1,⟨0,63⟩⟩,
  ⟨49,2,⟨0,63⟩⟩,
  ⟨54,16,⟨0,53⟩⟩,
  ⟨33,2,⟨0,70⟩⟩,
  ⟨56,4,⟨0,74⟩⟩,
  ⟨56,4,⟨0,63⟩⟩,
  ⟨63,6,⟨0,53⟩⟩,
  ⟨5,4,⟨0,70⟩⟩,
  ⟨63,6,⟨0,74⟩⟩,
  ⟨63,6,⟨0,63⟩⟩,
  ⟨70,0,⟨0,74⟩⟩,
  ⟨8,7,⟨0,70⟩⟩,
  ⟨47,1,⟨0,74⟩⟩,
  ⟨11,11,⟨0,70⟩⟩]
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
end BB6Coverage.Agent16.Raw44Debt653
