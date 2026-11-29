import ScanRules
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent16.Raw44Debt589
open BB6Coverage Agent31Pump BB6Coverage.Agent35.ScanInvariant BB6Coverage.Agent35.ScanRules

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,false => some (some ⟨false,true,3⟩)
  | 4,true => some (some ⟨false,true,5⟩)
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
theorem rule11111 (w out : Bits) (h : Scan table ([z]++w) ([z]++out)) : Scan table ([o,o,o,o,o]++w) ([z,z,o,o,o]++out) :=
  condRec table [o,o,o,o,o] [z] [o,z,o,o] [z] [z,z,o,o,o] 6 8 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule01 (w out : Bits) (h : Scan table ([o]++w) ([]++out)) : Scan table ([z,o]++w) ([z]++out) :=
  condRec table [z,o] [o] [o] [] [z] 3 1 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule100 (w : Bits) : Scan table ([o,z,z]++w) ([z,o,o,o]++w) := by
  intro L; exact ⟨7,rfl⟩
theorem rule101 (w out : Bits) (h : Scan table ([o]++w) ([]++out)) : Scan table ([o,z,o]++w) ([z,z]++out) :=
  condRec table [o,z,o] [o] [o,o] [] [z,z] 4 2 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule11100 (w out : Bits) (h : Scan table ([]++w) ([]++out)) : Scan table ([o,o,o,z,z]++w) ([z,z,o,o,o]++out) :=
  condRec table [o,o,o,z,z] [] [o,o,z,o,o] [] [z,z,o,o,o] 5 9 (by intro L R; rfl) (by intro L R; rfl) w out h
theorem rule11101 (w out : Bits) (h : Scan table ([z,z,z]++w) ([]++out)) : Scan table ([o,o,o,z,o]++w) ([z,z]++out) :=
  condRec table [o,o,o,z,o] [z,z,z] [o,o] [] [z,z] 8 2 (by intro L R; rfl) (by intro L R; rfl) w out h
def sem (s : Nat) (w v : Bits) : Prop := match s with
  | 0 => Scan table ([]++w) ([]++v)
  | 1 => Scan table ([z]++w) ([]++v)
  | 2 => Scan table ([z]++w) ([z]++v)
  | 3 => Scan table ([o]++w) ([]++v)
  | 4 => Scan table ([o,z]++w) ([]++v)
  | 5 => Scan table ([o,o]++w) ([]++v)
  | 6 => Scan table ([o,o,o]++w) ([]++v)
  | 7 => Scan table ([o,o,o,z]++w) ([]++v)
  | 8 => Scan table ([o,o,o,o]++w) ([]++v)
  | 9 => w = []++v
  | _ => False
def tickCore : Tick := fun s b => match s,b with
  | 0,false => some (1,[])
  | 0,true => some (3,[])
  | 1,false => some (9,[o,o,o])
  | 2,true => some (3,[])
  | 3,false => some (4,[])
  | 3,true => some (5,[])
  | 4,false => some (9,[z,o,o,o])
  | 4,true => some (3,[z,z])
  | 5,true => some (6,[])
  | 6,false => some (7,[])
  | 6,true => some (8,[])
  | 7,false => some (0,[z,z,o,o,o])
  | 7,true => some (9,[z,z,o,o,o,z])
  | 8,true => some (2,[z,z,o,o,o])
  | 9,false => some (9,[z])
  | 9,true => some (9,[o])
  | _,_ => none
def finishCore : Finish := fun s => match s with
  | 3 => some [z,o,o,o]
  | 7 => some [z,z,o,o,o,o,o,o]
  | 9 => some []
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
  · change w = []++v at hs
    subst w
    change Scan table ([z,z]++([]++v)) ([o,o,o]++v)
    exact rule00 ([]++([]++v))
  · change Scan table ([o]++w) ([]++v) at hs
    change Scan table ([z,o]++w) ([z]++v)
    exact rule01 ([]++w) ([]++v) (by exact hs)
  · exact hs
  · exact hs
  · change w = []++v at hs
    subst w
    change Scan table ([o,z,z]++([]++v)) ([z,o,o,o]++v)
    exact rule100 ([]++([]++v))
  · change Scan table ([o]++w) ([]++v) at hs
    change Scan table ([o,z,o]++w) ([z,z]++v)
    exact rule101 ([]++w) ([]++v) (by exact hs)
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
  · change Scan table ([z]++w) ([z]++v) at hs
    change Scan table ([o,o,o,o,o]++w) ([z,z,o,o,o]++v)
    exact rule11111 ([]++w) ([]++v) (by exact hs)
  · change w = []++v at hs
    change [z]++w = [z]++v
    rw [hs]; rfl
  · change w = []++v at hs
    change [o]++w = [o]++v
    rw [hs]; rfl
theorem finish_sound : ∀ s v, finish s = some v → sem s [] v := by
  intro s v h
  have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ 10 ≤ s := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hlarge
  all_goals try (simp only [finish,show ¬s < 10 by omega,if_false] at h)
  all_goals simp [finish,finishCore] at h
  all_goals subst v
  · intro L; exact ⟨7,rfl⟩
  · intro L; exact ⟨19,rfl⟩
  · rfl
def d : DFA := ⟨#[(0,0),(2,3),(4,0),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(12,0),(0,13),(14,15),(16,0),(17,0),(0,18),(14,19),(20,0),(0,14),(0,21),(0,19),(0,22),(23,24),(20,25),(0,26),(0,27),(0,28),(0,28),(0,0)], #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false,true,true]⟩
def rows : List Row := [
  ⟨1,0,⟨0,1⟩⟩,
  ⟨2,1,⟨0,1⟩⟩,
  ⟨3,3,⟨0,1⟩⟩,
  ⟨4,9,⟨0,7⟩⟩,
  ⟨5,5,⟨0,1⟩⟩,
  ⟨6,9,⟨0,9⟩⟩,
  ⟨7,6,⟨0,1⟩⟩,
  ⟨8,9,⟨0,11⟩⟩,
  ⟨9,8,⟨0,1⟩⟩,
  ⟨10,9,⟨0,13⟩⟩,
  ⟨11,2,⟨0,10⟩⟩,
  ⟨12,9,⟨0,16⟩⟩,
  ⟨13,3,⟨0,10⟩⟩,
  ⟨14,9,⟨0,14⟩⟩,
  ⟨15,9,⟨0,19⟩⟩,
  ⟨16,4,⟨0,10⟩⟩,
  ⟨17,9,⟨0,17⟩⟩,
  ⟨18,9,⟨0,21⟩⟩,
  ⟨19,3,⟨0,14⟩⟩,
  ⟨20,9,⟨0,20⟩⟩,
  ⟨14,9,⟨0,22⟩⟩,
  ⟨21,5,⟨0,14⟩⟩,
  ⟨19,9,⟨0,19⟩⟩,
  ⟨17,9,⟨0,23⟩⟩,
  ⟨22,6,⟨0,14⟩⟩,
  ⟨21,9,⟨0,21⟩⟩,
  ⟨23,7,⟨0,14⟩⟩,
  ⟨24,8,⟨0,14⟩⟩,
  ⟨22,9,⟨0,22⟩⟩,
  ⟨20,0,⟨0,22⟩⟩,
  ⟨25,9,⟨0,23⟩⟩,
  ⟨26,2,⟨0,22⟩⟩,
  ⟨23,9,⟨0,23⟩⟩,
  ⟨24,9,⟨0,24⟩⟩,
  ⟨19,3,⟨0,22⟩⟩,
  ⟨27,9,⟨0,25⟩⟩,
  ⟨28,3,⟨0,22⟩⟩,
  ⟨25,9,⟨0,25⟩⟩,
  ⟨26,9,⟨0,26⟩⟩,
  ⟨21,5,⟨0,22⟩⟩,
  ⟨28,9,⟨0,27⟩⟩,
  ⟨27,9,⟨0,27⟩⟩,
  ⟨28,9,⟨0,28⟩⟩,
  ⟨22,6,⟨0,22⟩⟩,
  ⟨23,7,⟨0,22⟩⟩,
  ⟨24,8,⟨0,22⟩⟩]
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
theorem first : run0 table 10297 ⟨0,[],[]⟩ = some (stage [o,o,o,o,o,o,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,o,o,o]) := by decide +kernel
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_invariant table good 10297 (stage [o,o,o,o,o,o,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,z,z,o,o,o,o,o,o]) first ⟨_,rfl,by decide +kernel⟩ closed m hm
#print axioms never
end BB6Coverage.Agent16.Raw44Debt589
