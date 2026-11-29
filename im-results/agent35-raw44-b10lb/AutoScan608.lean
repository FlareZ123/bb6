import ScanRules
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent35.AutoScan608
open BB6Coverage Agent31Pump ScanInvariant ScanRules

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
  | 5,false => some (some ⟨false,false,1⟩)
  | 5,true => some (some ⟨true,true,0⟩)
  | _,_ => none
theorem rule00 (w : Bits) : Scan table ([z,z]++w) ([o,o,o]++w) := by
  intro L; exact ⟨5,rfl⟩
theorem rule01 (w out : Bits) (h : Scan table ([o]++w) out) : Scan table ([z,o]++w) ([z]++out) :=
  recRule table [z,o] [o] [o] [z] 3 1 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule110 (w out : Bits) (h : Scan table ([z]++w) out) : Scan table ([o,o,z]++w) ([z,z]++out) :=
  recRule table [o,o,z] [z] [o,o] [z,z] 4 2 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule1111 (w out : Bits) (h : Scan table ([o,o]++w) out) : Scan table ([o,o,o,o]++w) ([z,z]++out) :=
  recRule table [o,o,o,o] [o,o] [o,o] [z,z] 6 2 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule11100 (w out : Bits) (h : Scan table ([]++w) out) : Scan table ([o,o,o,z,z]++w) ([z,z,o,o,o]++out) :=
  recRule table [o,o,o,z,z] [] [o,o,z,o,o] [z,z,o,o,o] 5 9 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule11101 (w out : Bits) (h : Scan table ([z,z,z]++w) out) : Scan table ([o,o,o,z,o]++w) ([z,z]++out) :=
  recRule table [o,o,o,z,o] [z,z,z] [o,o] [z,z] 8 2 (by intro L R; rfl) (by intro L R; rfl) w out h
def buf : Nat → Bits
  | 0 => []
  | 2 => [z]
  | 3 => [o]
  | 4 => [o,o]
  | 5 => [o,o,o]
  | 6 => [o,o,o,z]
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
  | 4,false => some (2,[z,z])
  | 4,true => some (5,[])
  | 5,false => some (6,[])
  | 5,true => some (4,[z,z])
  | 6,false => some (0,[z,z,o,o,o])
  | 6,true => some (1,[z,z,o,o,o,z])
  | _,_ => none
def finishCore : Finish := fun s => match s with
  | 0 => some [o,o,o]
  | 1 => some []
  | 2 => some [o,o,o]
  | 4 => some [z,z,o,o,o]
  | 5 => some [z,z,o,o,o,o,o,o]
  | 6 => some [z,z,o,o,o,o,o,o]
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
  · change Scan table ([z]++w) v at hs; change Scan table ([o,o,z]++w) ([z,z]++v); exact rule110 ([]++w) ([]++v) (by exact hs)
  · exact hs
  · exact hs
  · change Scan table ([o,o]++w) v at hs; change Scan table ([o,o,o,o]++w) ([z,z]++v); exact rule1111 ([]++w) ([]++v) (by exact hs)
  · change Scan table ([]++w) v at hs; change Scan table ([o,o,o,z,z]++w) ([z,z,o,o,o]++v); exact rule11100 ([]++w) ([]++v) (by exact hs)
  · change v=w at hs; subst v; change Scan table ([o,o,o,z,o]++w) ([z,z,o,o,o,z]++w); exact rule11101 ([]++w) ([o,o,o,z]++w) (rule00 ([z]++w))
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
  · intro L; exact ⟨11,rfl⟩
  · intro L; exact ⟨19,rfl⟩
  · intro L; exact ⟨19,rfl⟩
def d : DFA := ⟨#[(0,0),(2,38),(0,29),(0,4),(0,0),(11,0),(0,9),(0,12),(13,6),(0,7),(14,15),(16,6),(0,3),(17,0),(18,6),(0,19),(20,0),(5,6),(8,0),(0,21),(22,6),(14,28),(31,0),(0,27),(32,0),(33,34),(8,35),(0,36),(0,37),(0,30),(0,12),(56,12),(0,35),(65,0),(0,66),(0,46),(14,45),(0,71),(0,44),(0,10),(14,23),(24,0),(0,25),(26,0),(0,50),(0,39),(0,40),(41,0),(0,42),(43,0),(51,0),(52,0),(53,57),(54,0),(55,0),(0,2),(30,0),(0,58),(0,59),(60,67),(61,0),(62,48),(63,0),(64,0),(5,0),(47,48),(0,49),(0,68),(0,69),(70,0),(0,6),(14,71)], #[false,false,false,false,true,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]⟩
def rows : List Row := [⟨1,0,⟨0,50⟩⟩,⟨2,2,⟨0,50⟩⟩,⟨38,3,⟨0,50⟩⟩,⟨29,3,⟨0,51⟩⟩,⟨44,4,⟨0,50⟩⟩,⟨30,4,⟨0,51⟩⟩,⟨50,5,⟨0,50⟩⟩,⟨12,5,⟨0,51⟩⟩,⟨51,6,⟨0,50⟩⟩,⟨3,4,⟨0,53⟩⟩,⟨52,0,⟨0,59⟩⟩,⟨4,5,⟨0,53⟩⟩,⟨53,2,⟨0,59⟩⟩,⟨57,3,⟨0,59⟩⟩,⟨54,1,⟨0,69⟩⟩,⟨58,4,⟨0,59⟩⟩,⟨55,1,⟨0,70⟩⟩,⟨59,5,⟨0,59⟩⟩,⟨2,1,⟨0,6⟩⟩,⟨60,6,⟨0,59⟩⟩,⟨67,4,⟨0,61⟩⟩,⟨29,1,⟨0,9⟩⟩,⟨61,0,⟨0,25⟩⟩,⟨68,5,⟨0,61⟩⟩,⟨30,1,⟨0,7⟩⟩,⟨62,2,⟨0,25⟩⟩,⟨48,3,⟨0,25⟩⟩,⟨69,4,⟨0,63⟩⟩,⟨12,1,⟨0,12⟩⟩,⟨63,1,⟨0,49⟩⟩,⟨42,4,⟨0,25⟩⟩,⟨70,2,⟨0,5⟩⟩,⟨3,1,⟨0,3⟩⟩,⟨64,1,⟨0,43⟩⟩,⟨25,5,⟨0,25⟩⟩,⟨6,3,⟨0,11⟩⟩,⟨4,1,⟨0,4⟩⟩,⟨5,1,⟨0,26⟩⟩,⟨33,6,⟨0,25⟩⟩,⟨34,4,⟨0,65⟩⟩,⟨9,4,⟨0,11⟩⟩,⟨11,1,⟨0,8⟩⟩,⟨65,0,⟨0,25⟩⟩,⟨66,5,⟨0,65⟩⟩,⟨7,5,⟨0,11⟩⟩,⟨16,1,⟨0,13⟩⟩,⟨6,1,⟨0,6⟩⟩,⟨47,2,⟨0,25⟩⟩,⟨49,4,⟨0,41⟩⟩,⟨12,4,⟨0,20⟩⟩,⟨20,1,⟨0,17⟩⟩,⟨9,1,⟨0,9⟩⟩,⟨41,1,⟨0,49⟩⟩,⟨43,2,⟨0,32⟩⟩,⟨3,5,⟨0,20⟩⟩,⟨22,1,⟨0,5⟩⟩,⟨7,1,⟨0,7⟩⟩,⟨24,1,⟨0,43⟩⟩,⟨26,1,⟨0,40⟩⟩,⟨4,4,⟨0,31⟩⟩,⟨31,1,⟨0,11⟩⟩,⟨32,1,⟨0,26⟩⟩,⟨8,1,⟨0,14⟩⟩,⟨35,1,⟨0,23⟩⟩,⟨56,1,⟨0,16⟩⟩,⟨12,1,⟨0,6⟩⟩,⟨35,1,⟨0,35⟩⟩,⟨13,1,⟨0,18⟩⟩,⟨46,1,⟨0,27⟩⟩,⟨30,1,⟨0,20⟩⟩,⟨3,1,⟨0,9⟩⟩,⟨46,1,⟨0,46⟩⟩,⟨17,1,⟨0,8⟩⟩,⟨40,1,⟨0,36⟩⟩,⟨4,1,⟨0,7⟩⟩,⟨40,1,⟨0,40⟩⟩,⟨5,1,⟨0,13⟩⟩,⟨14,1,⟨0,14⟩⟩,⟨23,1,⟨0,45⟩⟩,⟨23,1,⟨0,23⟩⟩,⟨11,1,⟨0,17⟩⟩,⟨18,1,⟨0,18⟩⟩,⟨27,1,⟨0,39⟩⟩,⟨27,1,⟨0,27⟩⟩,⟨16,1,⟨0,5⟩⟩,⟨8,1,⟨0,8⟩⟩,⟨36,1,⟨0,10⟩⟩,⟨36,1,⟨0,36⟩⟩,⟨20,1,⟨0,11⟩⟩,⟨13,1,⟨0,13⟩⟩,⟨45,1,⟨0,15⟩⟩,⟨45,1,⟨0,45⟩⟩,⟨22,1,⟨0,16⟩⟩,⟨17,1,⟨0,17⟩⟩,⟨39,1,⟨0,19⟩⟩,⟨39,1,⟨0,39⟩⟩,⟨31,1,⟨0,20⟩⟩,⟨5,1,⟨0,5⟩⟩,⟨10,1,⟨0,21⟩⟩,⟨10,1,⟨0,10⟩⟩,⟨56,1,⟨0,22⟩⟩,⟨11,1,⟨0,11⟩⟩,⟨15,1,⟨0,28⟩⟩,⟨15,1,⟨0,15⟩⟩,⟨30,1,⟨0,31⟩⟩,⟨16,1,⟨0,16⟩⟩,⟨19,1,⟨0,37⟩⟩,⟨19,1,⟨0,19⟩⟩,⟨20,1,⟨0,20⟩⟩,⟨21,1,⟨0,71⟩⟩,⟨21,1,⟨0,21⟩⟩,⟨22,1,⟨0,22⟩⟩,⟨28,1,⟨0,71⟩⟩,⟨28,1,⟨0,28⟩⟩,⟨31,1,⟨0,31⟩⟩,⟨37,1,⟨0,71⟩⟩,⟨37,1,⟨0,37⟩⟩,⟨56,1,⟨0,56⟩⟩,⟨71,1,⟨0,71⟩⟩,⟨30,1,⟨0,30⟩⟩]
def init : Row := ⟨1,0,⟨0,50⟩⟩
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

theorem first : run0 table 71 ⟨0,[],[]⟩ = some (stage [z,o,o,o,o,o]) := by decide +kernel

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_invariant table good 71 (stage [z,o,o,o,o,o]) first ⟨_,rfl,by decide +kernel⟩ closed m hm
#print axioms never
end BB6Coverage.Agent35.AutoScan608
