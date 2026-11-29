import ScanRules
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Debt665
open BB6Coverage Agent31Pump BB6Coverage.Agent35.ScanInvariant BB6Coverage.Agent35.ScanRules

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,true => some (some ⟨true,true,0⟩)
  | 5,false => some (some ⟨false,true,3⟩)
  | 5,true => some (some ⟨false,true,1⟩)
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
theorem rule11111 (w out : Bits) (h : Scan table ([z]++w) ([z,z]++out)) : Scan table ([o,o,o,o,o]++w) ([z,z,z,o,o,o]++out) :=
  condRec table [o,o,o,o,o] [z] [z,o,o,o] [z,z] [z,z,z,o,o,o] 6 8 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule1100 (w out : Bits) (h : Scan table ([]++w) ([]++out)) : Scan table ([o,o,z,z]++w) ([z,z,z,z]++out) :=
  condRec table [o,o,z,z] [] [o,o,o,o] [] [z,z,z,z] 4 4 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule1101 (w : Bits) : Scan table ([o,o,z,o]++w) ([z,z,z,z,z]++w) := by
  intro L; exact ⟨9,rfl⟩
def sem (s : Nat) (w v : Bits) : Prop := match s with
  | 0 => Scan table ([]++w) ([]++v)
  | 1 => Scan table ([z]++w) ([]++v)
  | 2 => Scan table ([z]++w) ([z,z]++v)
  | 3 => Scan table ([o]++w) ([]++v)
  | 4 => Scan table ([o]++w) ([z]++v)
  | 5 => Scan table ([o]++w) ([z,z]++v)
  | 6 => Scan table ([o,o]++w) ([]++v)
  | 7 => Scan table ([o,o]++w) ([z]++v)
  | 8 => Scan table ([o,o]++w) ([z,z]++v)
  | 9 => Scan table ([o,o,z]++w) ([]++v)
  | 10 => Scan table ([o,o,z]++w) ([z]++v)
  | 11 => Scan table ([o,o,o]++w) ([]++v)
  | 12 => Scan table ([o,o,o]++w) ([z,z]++v)
  | 13 => Scan table ([o,o,o,z]++w) ([]++v)
  | 14 => Scan table ([o,o,o,z]++w) ([z,z]++v)
  | 15 => Scan table ([o,o,o,o]++w) ([z,z]++v)
  | 16 => w = []++v
  | _ => False
def tickCore : Tick := fun s b => match s,b with
  | 0,false => some (1,[])
  | 0,true => some (3,[])
  | 1,false => some (16,[o,o,o])
  | 1,true => some (3,[z])
  | 2,true => some (4,[])
  | 3,true => some (6,[])
  | 4,true => some (7,[])
  | 5,true => some (8,[])
  | 6,false => some (9,[])
  | 6,true => some (11,[])
  | 7,false => some (10,[])
  | 8,true => some (12,[])
  | 9,false => some (0,[z,z,z,z])
  | 9,true => some (16,[z,z,z,z,z])
  | 10,false => some (0,[z,z,z])
  | 10,true => some (16,[z,z,z,z])
  | 11,false => some (13,[])
  | 12,false => some (14,[])
  | 12,true => some (15,[])
  | 13,true => some (5,[z,z,z,o,o,o])
  | 14,false => some (16,[o,o,o,o])
  | 14,true => some (5,[z,o,o,o])
  | 15,true => some (2,[z,o,o,o])
  | 16,false => some (16,[z])
  | 16,true => some (16,[o])
  | _,_ => none
def finishCore : Finish := fun s => match s with
  | 6 => some [z,z,z,z,o,o,o]
  | 7 => some [z,z,z,o,o,o]
  | 11 => some [z,z,o,o,o,o]
  | 15 => some [z,o,o,o,o,o,o,o]
  | 16 => some []
  | _ => none
def tick : Tick := fun s b => if s < 17 then tickCore s b else none
def finish : Finish := fun s => if s < 17 then finishCore s else none
theorem tick_sound : ∀ s b t u w v, tick s b = some (t,u) → sem t w v → sem s (b::w) (u++v) := by
  intro s b t u w v h hs
  have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 ∨ s = 15 ∨ s = 16 ∨ 17 ≤ s := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hlarge
  all_goals try (simp only [tick,show ¬s < 17 by omega,if_false] at h)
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
  · change Scan table ([o]++w) ([z]++v) at hs
    change Scan table ([z,o]++w) ([z,z]++v)
    exact rule01 ([]++w) ([z]++v) (by exact hs)
  · exact hs
  · exact hs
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
  · change Scan table ([z]++w) ([z,z]++v) at hs
    change Scan table ([o,o,o,o,o]++w) ([z,z,z,o,o,o]++v)
    exact rule11111 ([]++w) ([]++v) (by exact hs)
  · change w = []++v at hs
    change [z]++w = [z]++v
    rw [hs]; rfl
  · change w = []++v at hs
    change [o]++w = [o]++v
    rw [hs]; rfl
theorem finish_sound : ∀ s v, finish s = some v → sem s [] v := by
  intro s v h
  have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 ∨ s = 15 ∨ s = 16 ∨ 17 ≤ s := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hlarge
  all_goals try (simp only [finish,show ¬s < 17 by omega,if_false] at h)
  all_goals simp [finish,finishCore] at h
  all_goals subst v
  · intro L; exact ⟨13,rfl⟩
  · intro L; exact ⟨13,rfl⟩
  · intro L; exact ⟨11,rfl⟩
  · intro L; exact ⟨29,rfl⟩
  · rfl
def d : DFA := ⟨#[(0,0),(2,3),(4,5),(0,6),(7,0),(0,8),(0,9),(0,10),(0,11),(12,0),(0,13),(0,0),(0,14),(0,15),(0,16),(17,18),(0,19),(0,20),(0,21),(22,18),(0,23),(0,24),(25,26),(0,27),(0,25),(28,0),(0,29),(30,31),(32,33),(0,34),(35,36),(0,33),(37,38),(0,38),(39,31),(40,0),(0,41),(25,0),(0,42),(25,43),(32,21),(0,44),(28,0),(0,45),(46,47),(0,48),(25,49),(0,21),(39,47),(0,50),(0,51),(52,47),(35,49)], #[false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false]⟩
def rows : List Row := [
  ⟨1,0,⟨0,1⟩⟩,
  ⟨2,1,⟨0,1⟩⟩,
  ⟨3,3,⟨0,1⟩⟩,
  ⟨4,16,⟨0,9⟩⟩,
  ⟨5,3,⟨0,2⟩⟩,
  ⟨6,6,⟨0,1⟩⟩,
  ⟨7,16,⟨0,12⟩⟩,
  ⟨8,6,⟨0,2⟩⟩,
  ⟨9,11,⟨0,1⟩⟩,
  ⟨10,16,⟨0,14⟩⟩,
  ⟨11,11,⟨0,2⟩⟩,
  ⟨12,13,⟨0,1⟩⟩,
  ⟨13,16,⟨0,16⟩⟩,
  ⟨14,5,⟨0,15⟩⟩,
  ⟨15,16,⟨0,19⟩⟩,
  ⟨16,8,⟨0,15⟩⟩,
  ⟨17,16,⟨0,22⟩⟩,
  ⟨18,16,⟨0,18⟩⟩,
  ⟨19,12,⟨0,15⟩⟩,
  ⟨20,16,⟨0,26⟩⟩,
  ⟨21,16,⟨0,21⟩⟩,
  ⟨22,14,⟨0,15⟩⟩,
  ⟨18,15,⟨0,15⟩⟩,
  ⟨23,16,⟨0,29⟩⟩,
  ⟨24,16,⟨0,24⟩⟩,
  ⟨25,16,⟨0,25⟩⟩,
  ⟨26,5,⟨0,27⟩⟩,
  ⟨21,2,⟨0,27⟩⟩,
  ⟨27,16,⟨0,34⟩⟩,
  ⟨28,16,⟨0,28⟩⟩,
  ⟨29,8,⟨0,27⟩⟩,
  ⟨24,4,⟨0,27⟩⟩,
  ⟨30,16,⟨0,39⟩⟩,
  ⟨31,16,⟨0,31⟩⟩,
  ⟨32,16,⟨0,32⟩⟩,
  ⟨33,16,⟨0,33⟩⟩,
  ⟨34,12,⟨0,27⟩⟩,
  ⟨25,7,⟨0,27⟩⟩,
  ⟨35,16,⟨0,25⟩⟩,
  ⟨36,16,⟨0,43⟩⟩,
  ⟨37,16,⟨0,37⟩⟩,
  ⟨38,16,⟨0,38⟩⟩,
  ⟨39,14,⟨0,27⟩⟩,
  ⟨31,15,⟨0,27⟩⟩,
  ⟨28,10,⟨0,27⟩⟩,
  ⟨40,16,⟨0,28⟩⟩,
  ⟨41,16,⟨0,45⟩⟩,
  ⟨42,16,⟨0,42⟩⟩,
  ⟨25,16,⟨0,42⟩⟩,
  ⟨43,5,⟨0,44⟩⟩,
  ⟨33,2,⟨0,44⟩⟩,
  ⟨32,0,⟨0,40⟩⟩,
  ⟨33,16,⟨0,32⟩⟩,
  ⟨21,16,⟨0,33⟩⟩,
  ⟨44,16,⟨0,48⟩⟩,
  ⟨45,8,⟨0,44⟩⟩,
  ⟨38,4,⟨0,44⟩⟩,
  ⟨37,1,⟨0,40⟩⟩,
  ⟨38,3,⟨0,40⟩⟩,
  ⟨24,16,⟨0,38⟩⟩,
  ⟨46,16,⟨0,39⟩⟩,
  ⟨47,16,⟨0,47⟩⟩,
  ⟨48,12,⟨0,44⟩⟩,
  ⟨42,7,⟨0,44⟩⟩,
  ⟨42,6,⟨0,40⟩⟩,
  ⟨49,16,⟨0,43⟩⟩,
  ⟨39,14,⟨0,44⟩⟩,
  ⟨47,15,⟨0,44⟩⟩,
  ⟨28,10,⟨0,44⟩⟩,
  ⟨28,9,⟨0,40⟩⟩,
  ⟨50,16,⟨0,45⟩⟩,
  ⟨43,5,⟨0,51⟩⟩,
  ⟨21,2,⟨0,51⟩⟩,
  ⟨32,0,⟨0,28⟩⟩,
  ⟨51,16,⟨0,48⟩⟩,
  ⟨45,8,⟨0,51⟩⟩,
  ⟨24,4,⟨0,51⟩⟩,
  ⟨37,1,⟨0,28⟩⟩,
  ⟨38,3,⟨0,28⟩⟩,
  ⟨52,16,⟨0,39⟩⟩,
  ⟨48,12,⟨0,51⟩⟩,
  ⟨25,7,⟨0,51⟩⟩,
  ⟨42,6,⟨0,28⟩⟩,
  ⟨39,14,⟨0,51⟩⟩,
  ⟨47,15,⟨0,51⟩⟩,
  ⟨28,10,⟨0,51⟩⟩,
  ⟨28,9,⟨0,28⟩⟩]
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
end BB6Coverage.Agent16.Raw44Debt665
