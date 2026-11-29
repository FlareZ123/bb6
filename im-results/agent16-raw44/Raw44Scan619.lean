import ScanRules
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Scan619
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
  | 5,false => some (some ⟨true,true,1⟩)
  | 5,true => some (some ⟨true,true,0⟩)
  | _,_ => none
theorem rule00 (w : Bits) : Scan table ([z,z]++w) ([o,o,o]++w) := by
  intro L; exact ⟨5,rfl⟩
theorem rule1111 (w out : Bits) (h : Scan table ([o,o]++w) out) : Scan table ([o,o,o,o]++w) ([z,z]++out) :=
  recRule table [o,o,o,o] [o,o] [o,o] [z,z] 6 2 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule11100 (w out : Bits) (h : Scan table ([]++w) out) : Scan table ([o,o,o,z,z]++w) ([z,z,o,o,o]++out) :=
  recRule table [o,o,o,z,z] [] [o,o,z,o,o] [z,z,o,o,o] 5 9 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule110000 (w out : Bits) (h : Scan table ([z,o,o,o]++w) out) : Scan table ([o,o,z,z,z,z]++w) ([z,z]++out) :=
  recRule table [o,o,z,z,z,z] [z,o,o,o] [o,o] [z,z] 10 2 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule01 (w out : Bits) (h : Scan table ([o]++w) out) : Scan table ([z,o]++w) ([z]++out) :=
  recRule table [z,o] [o] [o] [z] 3 1 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule11101 (w out : Bits) (h : Scan table ([z,z,z]++w) out) : Scan table ([o,o,o,z,o]++w) ([z,z]++out) :=
  recRule table [o,o,o,z,o] [z,z,z] [o,o] [z,z] 8 2 (by intro L R; rfl) (by intro L R; rfl) w out h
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
  | _ => []
def sem (s : Nat) (w v : Bits) : Prop := if s = 1 then v = w else Scan table (buf s++w) v
def tickCore : Tick := fun s b => match s,b with
  | 0,false => some (2,[])
  | 0,true => some (3,[])
  | 1,false => some (1,[z])
  | 1,true => some (1,[o])
  | 2,false => some (1,[o,o,o])
  | 3,true => some (4,[])
  | 4,false => some (5,[])
  | 4,true => some (6,[])
  | 5,false => some (7,[])
  | 6,false => some (8,[])
  | 6,true => some (4,[z,z])
  | 7,false => some (9,[])
  | 8,false => some (0,[z,z,o,o,o])
  | 8,true => some (1,[z,z,o,o,o,z])
  | 9,false => some (6,[z,z,z])
  | _,_ => none
def finishCore : Finish := fun s => match s with
  | 1 => some []
  | 4 => some [z,z,z,z,z,o,o,o,o,o,o]
  | _ => none
def tick : Tick := fun s b => if s < 10 then tickCore s b else none
def finish : Finish := fun s => if s < 10 then finishCore s else none
theorem tick_sound : ∀ s b t u w v, tick s b = some (t,u) → sem t w v → sem s (b::w) (u++v) := by
  intro s b t u w v h hs
  have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ 10 ≤ s := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hlarge
  all_goals try (simp only [tick,show ¬s < 10 by omega,if_false] at h)
  all_goals cases b <;> simp [tick,tickCore] at h
  all_goals try (obtain ⟨rfl,rfl⟩ := h)
  · exact hs
  · exact hs
  · change v=w at hs; subst v; rfl
  · change v=w at hs; subst v; rfl
  · change v=w at hs; subst v
    change Scan table ([z,z]++w) ([o,o,o]++w)
    exact rule00 ([]++w)
  · exact hs
  · exact hs
  · exact hs
  · exact hs
  · exact hs
  · change Scan table ([o,o]++w) v at hs
    change Scan table ([o,o,o,o]++w) ([z,z]++v)
    exact rule1111 ([]++w) ([]++v) (by exact hs)
  · exact hs
  · change Scan table ([]++w) v at hs
    change Scan table ([o,o,o,z,z]++w) ([z,z,o,o,o]++v)
    exact rule11100 ([]++w) ([]++v) (by exact hs)
  · change v=w at hs; subst v
    change Scan table ([o,o,o,z,o]++w) ([z,z,o,o,o,z]++w)
    exact rule11101 ([]++w) ([o,o,o,z]++w) (by exact rule00 ([z]++w))
  · change Scan table ([o,o,o]++w) v at hs
    change Scan table ([o,o,z,z,z,z]++w) ([z,z,z]++v)
    exact rule110000 ([]++w) ([z]++v) (by exact rule01 ([o,o]++w) ([]++v) (by exact hs))
theorem finish_sound : ∀ s v, finish s = some v → sem s [] v := by
  intro s v h
  have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ 10 ≤ s := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hlarge
  all_goals try (simp only [finish,show ¬s < 10 by omega,if_false] at h)
  all_goals simp [finish,finishCore] at h
  all_goals subst v
  · rfl
  · intro L; exact ⟨35,rfl⟩
def d : DFA := ⟨#[(0,0),(2,28),(3,0),(0,15),(0,5),(0,6),(0,7),(0,9),(0,10),(0,11),(0,12),(0,13),(8,9),(14,0),(0,8),(0,16),(0,17),(0,22),(14,0),(24,0),(0,25),(26,0),(0,0),(27,8),(51,0),(0,50),(52,0),(30,0),(0,34),(4,0),(18,0),(19,20),(0,21),(23,0),(0,39),(29,0),(31,0),(0,32),(33,0),(40,53),(41,0),(42,20),(43,0),(44,0),(45,0),(46,0),(47,0),(48,0),(49,0),(35,0),(36,37),(27,0),(38,0),(0,54),(0,3)], #[false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]⟩
def rows : List Row := [
  ⟨1,0,⟨0,39⟩⟩,
  ⟨2,2,⟨0,39⟩⟩,
  ⟨28,3,⟨0,39⟩⟩,
  ⟨3,1,⟨0,3⟩⟩,
  ⟨34,4,⟨0,39⟩⟩,
  ⟨15,1,⟨0,15⟩⟩,
  ⟨39,6,⟨0,39⟩⟩,
  ⟨16,1,⟨0,16⟩⟩,
  ⟨40,8,⟨0,39⟩⟩,
  ⟨53,4,⟨0,41⟩⟩,
  ⟨17,1,⟨0,17⟩⟩,
  ⟨41,0,⟨0,50⟩⟩,
  ⟨54,6,⟨0,41⟩⟩,
  ⟨22,1,⟨0,22⟩⟩,
  ⟨42,2,⟨0,50⟩⟩,
  ⟨20,3,⟨0,50⟩⟩,
  ⟨3,4,⟨0,43⟩⟩,
  ⟨43,1,⟨0,21⟩⟩,
  ⟨25,4,⟨0,50⟩⟩,
  ⟨15,6,⟨0,43⟩⟩,
  ⟨44,1,⟨0,26⟩⟩,
  ⟨50,6,⟨0,50⟩⟩,
  ⟨16,4,⟨0,45⟩⟩,
  ⟨45,1,⟨0,52⟩⟩,
  ⟨36,8,⟨0,50⟩⟩,
  ⟨37,4,⟨0,31⟩⟩,
  ⟨17,6,⟨0,45⟩⟩,
  ⟨46,1,⟨0,38⟩⟩,
  ⟨31,0,⟨0,50⟩⟩,
  ⟨32,6,⟨0,31⟩⟩,
  ⟨22,4,⟨0,47⟩⟩,
  ⟨47,1,⟨0,33⟩⟩,
  ⟨19,2,⟨0,50⟩⟩,
  ⟨21,4,⟨0,24⟩⟩,
  ⟨48,1,⟨0,23⟩⟩,
  ⟨24,1,⟨0,21⟩⟩,
  ⟨26,5,⟨0,24⟩⟩,
  ⟨49,1,⟨0,27⟩⟩,
  ⟨51,1,⟨0,26⟩⟩,
  ⟨52,7,⟨0,24⟩⟩,
  ⟨35,1,⟨0,30⟩⟩,
  ⟨27,1,⟨0,52⟩⟩,
  ⟨38,9,⟨0,24⟩⟩,
  ⟨29,1,⟨0,18⟩⟩,
  ⟨30,1,⟨0,38⟩⟩,
  ⟨33,6,⟨0,30⟩⟩,
  ⟨4,1,⟨0,14⟩⟩,
  ⟨18,1,⟨0,33⟩⟩,
  ⟨23,8,⟨0,30⟩⟩,
  ⟨5,1,⟨0,8⟩⟩,
  ⟨14,1,⟨0,23⟩⟩,
  ⟨27,0,⟨0,12⟩⟩,
  ⟨8,1,⟨0,8⟩⟩,
  ⟨6,1,⟨0,10⟩⟩,
  ⟨30,2,⟨0,12⟩⟩,
  ⟨10,1,⟨0,10⟩⟩,
  ⟨7,1,⟨0,12⟩⟩,
  ⟨18,1,⟨0,13⟩⟩,
  ⟨12,1,⟨0,12⟩⟩,
  ⟨9,1,⟨0,9⟩⟩,
  ⟨14,1,⟨0,14⟩⟩,
  ⟨11,1,⟨0,11⟩⟩,
  ⟨13,1,⟨0,13⟩⟩]
def init : Row := ⟨1,0,⟨0,39⟩⟩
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
theorem first : run0 table 73 ⟨0,[],[]⟩ = some (stage [z,z,o,o,o,o]) := by decide +kernel
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_invariant table good 73 (stage [z,z,o,o,o,o]) first ⟨_,rfl,by decide +kernel⟩ closed m hm
#print axioms never
end BB6Coverage.Agent16.Raw44Scan619
