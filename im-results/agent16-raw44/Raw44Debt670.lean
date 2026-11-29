import ScanRules
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Debt670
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
  | 4,true => some (some ⟨true,true,0⟩)
  | 5,false => some (some ⟨false,true,2⟩)
  | 5,true => some (some ⟨false,true,3⟩)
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
theorem rule111001 (w out : Bits) (h : Scan table ([o]++w) ([z,z]++out)) : Scan table ([o,o,o,z,z,o]++w) ([z,z,z,z,o,o,o]++out) :=
  condRec table [o,o,o,z,z,o] [o] [z,o,o,o,o] [z,z] [z,z,z,z,o,o,o] 7 9 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule11111 (w out : Bits) (h : Scan table ([o]++w) ([]++out)) : Scan table ([o,o,o,o,o]++w) ([z,z,z,z]++out) :=
  condRec table [o,o,o,o,o] [o] [o,o,o,o] [] [z,z,z,z] 6 4 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule111000 (w : Bits) : Scan table ([o,o,o,z,z,z]++w) ([z,z,z,o,o,o,o]++w) := by
  intro L; exact ⟨13,rfl⟩
theorem rule1100 (w out : Bits) (h : Scan table ([]++w) ([]++out)) : Scan table ([o,o,z,z]++w) ([z,z,z,z]++out) :=
  condRec table [o,o,z,z] [] [o,o,o,o] [] [z,z,z,z] 4 4 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule1101 (w : Bits) : Scan table ([o,o,z,o]++w) ([z,z,z,z,z]++w) := by
  intro L; exact ⟨9,rfl⟩
theorem rule111011110 (w out : Bits) (h : Scan table ([z,z,o,o,o]++w) ([]++out)) : Scan table ([o,o,o,z,o,o,o,o,z]++w) ([z,z,z,z]++out) :=
  condRec table [o,o,o,z,o,o,o,o,z] [z,z,o,o,o] [o,o,o,o] [] [z,z,z,z] 14 4 (by intro L R; rfl) (by intro L R; rfl) w out h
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
  | 11 => Scan table ([o,o,o,z,z]++w) ([]++v)
  | 12 => Scan table ([o,o,o,z,z]++w) ([z,z]++v)
  | 13 => Scan table ([o,o,o,z,o]++w) ([z,z]++v)
  | 14 => Scan table ([o,o,o,z,o,o]++w) ([z,z]++v)
  | 15 => Scan table ([o,o,o,z,o,o,o]++w) ([z,z]++v)
  | 16 => Scan table ([o,o,o,z,o,o,o,o]++w) ([z,z]++v)
  | 17 => Scan table ([o,o,o,o]++w) ([z,z]++v)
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
  | 4,true => some (7,[])
  | 5,true => some (8,[])
  | 6,false => some (0,[z,z,z,z])
  | 6,true => some (18,[z,z,z,z,z])
  | 7,false => some (9,[])
  | 8,false => some (10,[])
  | 8,true => some (17,[])
  | 9,false => some (11,[])
  | 10,false => some (12,[])
  | 10,true => some (13,[])
  | 11,true => some (3,[z,z,z,z,o,o,o])
  | 12,false => some (18,[z,o,o,o,o])
  | 12,true => some (3,[z,z,o,o,o])
  | 13,true => some (14,[])
  | 14,true => some (15,[])
  | 15,true => some (16,[])
  | 16,false => some (18,[z,z,o,o,o,o,o,o])
  | 17,true => some (2,[z,z])
  | 18,false => some (18,[z])
  | 18,true => some (18,[o])
  | _,_ => none
def finishCore : Finish := fun s => match s with
  | 7 => some [z,z,z,o,o,o,o]
  | 15 => some [z,z,o,o,o,o,o,o,o]
  | 17 => some [z,o,o,o]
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
  · exact hs
  · exact hs
  · change Scan table ([o]++w) ([z,z]++v) at hs
    change Scan table ([o,o,o,z,z,o]++w) ([z,z,z,z,o,o,o]++v)
    exact rule111001 ([]++w) ([]++v) (by exact hs)
  · change w = []++v at hs
    subst w
    change Scan table ([o,o,o,z,z,z]++([]++v)) ([z,z,z,o,o,o,o]++v)
    exact rule111000 ([]++([]++v))
  · change Scan table ([o]++w) ([z,z]++v) at hs
    change Scan table ([o,o,o,z,z,o]++w) ([z,z,z,z,o,o,o]++v)
    exact rule111001 ([]++w) ([]++v) (by exact hs)
  · exact hs
  · exact hs
  · exact hs
  · change w = []++v at hs
    subst w
    change Scan table ([o,o,o,z,o,o,o,o,z]++([]++v)) ([z,z,z,z,o,o,o,o,o,o]++v)
    exact rule111011110 ([]++([]++v)) ([o,o,o,o,o,o]++v) (by exact rule00 ([o,o,o]++([]++v)))
  · change Scan table ([o]++w) ([]++v) at hs
    change Scan table ([o,o,o,o,o]++w) ([z,z,z,z]++v)
    exact rule11111 ([]++w) ([]++v) (by exact hs)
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
  · intro L; exact ⟨13,rfl⟩
  · intro L; exact ⟨25,rfl⟩
  · intro L; exact ⟨11,rfl⟩
  · rfl
def d : DFA := ⟨#[(0,0),(2,46),(3,22),(4,0),(5,0),(0,24),(8,9),(0,10),(11,0),(0,12),(0,13),(14,0),(0,15),(0,8),(16,17),(18,19),(20,21),(0,22),(6,7),(0,23),(29,22),(0,30),(0,31),(0,36),(0,25),(0,26),(27,37),(28,22),(0,32),(38,0),(0,39),(0,37),(0,33),(0,34),(18,35),(0,23),(14,37),(0,0),(40,0),(41,0),(0,42),(43,0),(0,45),(0,9),(18,37),(0,44),(0,47),(0,3)], #[false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false]⟩
def rows : List Row := [
  ⟨1,0,⟨0,1⟩⟩,
  ⟨2,1,⟨0,1⟩⟩,
  ⟨46,2,⟨0,1⟩⟩,
  ⟨3,18,⟨0,3⟩⟩,
  ⟨22,2,⟨0,2⟩⟩,
  ⟨47,4,⟨0,1⟩⟩,
  ⟨4,18,⟨0,4⟩⟩,
  ⟨31,4,⟨0,2⟩⟩,
  ⟨3,7,⟨0,1⟩⟩,
  ⟨5,18,⟨0,5⟩⟩,
  ⟨37,7,⟨0,2⟩⟩,
  ⟨4,9,⟨0,1⟩⟩,
  ⟨24,18,⟨0,24⟩⟩,
  ⟨5,11,⟨0,1⟩⟩,
  ⟨25,18,⟨0,25⟩⟩,
  ⟨24,3,⟨0,26⟩⟩,
  ⟨26,18,⟨0,26⟩⟩,
  ⟨25,5,⟨0,26⟩⟩,
  ⟨27,18,⟨0,27⟩⟩,
  ⟨37,18,⟨0,37⟩⟩,
  ⟨26,8,⟨0,26⟩⟩,
  ⟨28,18,⟨0,28⟩⟩,
  ⟨22,18,⟨0,22⟩⟩,
  ⟨27,10,⟨0,26⟩⟩,
  ⟨37,17,⟨0,26⟩⟩,
  ⟨32,18,⟨0,32⟩⟩,
  ⟨31,18,⟨0,31⟩⟩,
  ⟨28,12,⟨0,26⟩⟩,
  ⟨22,13,⟨0,26⟩⟩,
  ⟨33,18,⟨0,33⟩⟩,
  ⟨32,3,⟨0,34⟩⟩,
  ⟨31,14,⟨0,26⟩⟩,
  ⟨34,18,⟨0,34⟩⟩,
  ⟨33,5,⟨0,34⟩⟩,
  ⟨37,15,⟨0,26⟩⟩,
  ⟨18,18,⟨0,18⟩⟩,
  ⟨35,18,⟨0,35⟩⟩,
  ⟨34,8,⟨0,34⟩⟩,
  ⟨6,18,⟨0,6⟩⟩,
  ⟨7,18,⟨0,7⟩⟩,
  ⟨23,18,⟨0,23⟩⟩,
  ⟨18,10,⟨0,34⟩⟩,
  ⟨35,17,⟨0,34⟩⟩,
  ⟨8,18,⟨0,8⟩⟩,
  ⟨9,18,⟨0,9⟩⟩,
  ⟨10,18,⟨0,10⟩⟩,
  ⟨36,18,⟨0,36⟩⟩,
  ⟨6,12,⟨0,34⟩⟩,
  ⟨7,13,⟨0,34⟩⟩,
  ⟨23,2,⟨0,6⟩⟩,
  ⟨11,18,⟨0,11⟩⟩,
  ⟨12,18,⟨0,12⟩⟩,
  ⟨13,18,⟨0,13⟩⟩,
  ⟨14,18,⟨0,14⟩⟩,
  ⟨9,3,⟨0,15⟩⟩,
  ⟨10,14,⟨0,34⟩⟩,
  ⟨36,4,⟨0,6⟩⟩,
  ⟨15,18,⟨0,15⟩⟩,
  ⟨16,18,⟨0,16⟩⟩,
  ⟨17,18,⟨0,17⟩⟩,
  ⟨12,5,⟨0,15⟩⟩,
  ⟨13,15,⟨0,34⟩⟩,
  ⟨14,6,⟨0,6⟩⟩,
  ⟨37,7,⟨0,6⟩⟩,
  ⟨19,18,⟨0,19⟩⟩,
  ⟨20,18,⟨0,20⟩⟩,
  ⟨21,18,⟨0,21⟩⟩,
  ⟨15,8,⟨0,15⟩⟩,
  ⟨8,16,⟨0,34⟩⟩,
  ⟨16,0,⟨0,16⟩⟩,
  ⟨17,18,⟨0,20⟩⟩,
  ⟨29,18,⟨0,29⟩⟩,
  ⟨30,18,⟨0,30⟩⟩,
  ⟨18,10,⟨0,15⟩⟩,
  ⟨19,17,⟨0,15⟩⟩,
  ⟨11,18,⟨0,36⟩⟩,
  ⟨20,1,⟨0,16⟩⟩,
  ⟨21,2,⟨0,16⟩⟩,
  ⟨38,18,⟨0,38⟩⟩,
  ⟨39,18,⟨0,39⟩⟩,
  ⟨6,12,⟨0,15⟩⟩,
  ⟨7,13,⟨0,15⟩⟩,
  ⟨29,18,⟨0,39⟩⟩,
  ⟨22,2,⟨0,20⟩⟩,
  ⟨30,4,⟨0,16⟩⟩,
  ⟨40,18,⟨0,40⟩⟩,
  ⟨41,18,⟨0,41⟩⟩,
  ⟨10,14,⟨0,15⟩⟩,
  ⟨38,18,⟨0,41⟩⟩,
  ⟨31,4,⟨0,20⟩⟩,
  ⟨39,7,⟨0,16⟩⟩,
  ⟨42,18,⟨0,42⟩⟩,
  ⟨43,18,⟨0,43⟩⟩,
  ⟨13,15,⟨0,15⟩⟩,
  ⟨40,18,⟨0,43⟩⟩,
  ⟨37,7,⟨0,20⟩⟩,
  ⟨41,9,⟨0,16⟩⟩,
  ⟨45,18,⟨0,45⟩⟩,
  ⟨8,16,⟨0,15⟩⟩,
  ⟨42,18,⟨0,9⟩⟩,
  ⟨43,11,⟨0,16⟩⟩,
  ⟨44,18,⟨0,44⟩⟩,
  ⟨45,18,⟨0,12⟩⟩,
  ⟨9,3,⟨0,44⟩⟩,
  ⟨44,18,⟨0,15⟩⟩,
  ⟨12,5,⟨0,44⟩⟩,
  ⟨37,18,⟨0,19⟩⟩,
  ⟨15,8,⟨0,44⟩⟩,
  ⟨18,10,⟨0,44⟩⟩,
  ⟨19,17,⟨0,44⟩⟩,
  ⟨6,12,⟨0,44⟩⟩,
  ⟨7,13,⟨0,44⟩⟩,
  ⟨10,14,⟨0,44⟩⟩,
  ⟨13,15,⟨0,44⟩⟩,
  ⟨8,16,⟨0,44⟩⟩]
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
end BB6Coverage.Agent16.Raw44Debt670
