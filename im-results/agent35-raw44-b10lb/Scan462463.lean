import ScanInvariant
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6Coverage.Agent35.Scan462463
open BB6Coverage Agent31Pump ScanInvariant
abbrev z := false
abbrev o := true

/-- The F1 target distinguishes leaves 462 and 463. -/
def table (variant : Bool) : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,0⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,true => some (some ⟨false,true,5⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | 5,true => some (some ⟨true,false,if variant then 2 else 1⟩)
  | _,_ => none

def Scan (variant : Bool) (w out : Bits) : Prop :=
  ∀ L : Bits, ∃ k, run0 (table variant) k ⟨1,z::L,w⟩ = some ⟨1,L,out⟩

/-- Enter a smaller scan with an arbitrary additional left frame, then
    pop that frame into the output after the recursive scan finishes. -/
theorem recRule (variant : Bool) (x y pre post : Bits) (a b : Nat)
    (h₁ : ∀ L R : Bits, run0 (table variant) a ⟨1,z::L,x++R⟩ = some ⟨1,z::(pre++L),y++R⟩)
    (h₂ : ∀ L R : Bits, run0 (table variant) b ⟨1,pre++L,R⟩ = some ⟨1,L,post++R⟩)
    (w out : Bits) (h : Scan variant (y++w) out) : Scan variant (x++w) (post++out) := by
  intro L
  obtain ⟨k,hk⟩ := h (pre++L)
  exact ⟨a+k+b,join0 (join0 (h₁ L w) hk) (h₂ L out)⟩

theorem stop00 (variant : Bool) (w : Bits) : Scan variant ([z,z]++w) ([o,o,o]++w) := by
  intro L; exact ⟨5,by cases variant <;> rfl⟩
theorem stop101 (variant : Bool) (w : Bits) : Scan variant ([o,z,o]++w) ([z,z,z,z]++w) := by
  intro L; exact ⟨7,by cases variant <;> rfl⟩

theorem rec01 (variant : Bool) (w out : Bits) (h : Scan variant ([o]++w) out) :
    Scan variant ([z,o]++w) ([z]++out) :=
  recRule variant [z,o] [o] [o] [z] 3 1 (by intro L R; cases variant <;> rfl)
    (by intro L R; cases variant <;> rfl) w out h

theorem rec100 (variant : Bool) (w out : Bits) (h : Scan variant w out) :
    Scan variant ([o,z,z]++w) ([z,z,z]++out) :=
  recRule variant [o,z,z] [] [o,o,o] [z,z,z] 3 3 (by intro L R; cases variant <;> rfl)
    (by intro L R; cases variant <;> rfl) w out h

theorem rec1111 (variant : Bool) (w out : Bits) (h : Scan variant ([o]++w) out) :
    Scan variant ([o,o,o,o]++w) ([z,z,z]++out) :=
  recRule variant [o,o,o,o] [o] [o,o,o] [z,z,z] (if variant then 7 else 5) 3
    (by intro L R; cases variant <;> rfl) (by intro L R; cases variant <;> rfl) w out h

theorem rec111000 (variant : Bool) (w out : Bits) (h : Scan variant w out) :
    Scan variant ([o,o,o,z,z,z]++w) ([z,z,z,o,o,o]++out) :=
  recRule variant [o,o,o,z,z,z] [] [o,o,z,o,o,o] [z,z,z,o,o,o] 6 10
    (by intro L R; cases variant <;> rfl) (by intro L R; cases variant <;> rfl) w out h

theorem rec111001 (variant : Bool) (w out : Bits) (h : Scan variant ([z,z,z]++w) out) :
    Scan variant ([o,o,o,z,z,o]++w) ([z,z,z]++out) :=
  recRule variant [o,o,o,z,z,o] [z,z,z] [o,o,o] [z,z,z] 9 3
    (by intro L R; cases variant <;> rfl) (by intro L R; cases variant <;> rfl) w out h

theorem rec1110111 (variant : Bool) (w out : Bits) (h : Scan variant ([o]++w) out) :
    Scan variant ([o,o,o,z,o,o,o]++w) ([z,z,z,o,o,o]++out) :=
  recRule variant [o,o,o,z,o,o,o] [o] [o,o,z,o,o,o] [z,z,z,o,o,o] (if variant then 10 else 8) 10
    (by intro L R; cases variant <;> rfl) (by intro L R; cases variant <;> rfl) w out h

def buf : Nat → Bits
  | 0 => []
  | 1 => [z]
  | 2 => [o]
  | 4 => [o,z]
  | 5 => [o,o]
  | 6 => [o,o,o]
  | 7 => [o,o,o,z]
  | 8 => [o,o,o,z,z]
  | 9 => [o,o,o,z,o]
  | 10 => [o,o,o,z,o,o]
  | _ => []

def sem (variant : Bool) (s : Nat) (w v : Bits) : Prop :=
  if s = 3 then v = w else Scan variant (buf s++w) v

def tickCore : Tick := fun s b => match s,b with
  | 0,false => some (1,[])
  | 0,true => some (2,[])
  | 1,false => some (3,[o,o,o])
  | 1,true => some (2,[z])
  | 2,false => some (4,[])
  | 2,true => some (5,[])
  | 3,false => some (3,[z])
  | 3,true => some (3,[o])
  | 4,false => some (0,[z,z,z])
  | 4,true => some (3,[z,z,z,z])
  | 5,true => some (6,[])
  | 6,false => some (7,[])
  | 6,true => some (2,[z,z,z])
  | 7,false => some (8,[])
  | 7,true => some (9,[])
  | 8,false => some (0,[z,z,z,o,o,o])
  | 8,true => some (3,[z,z,z,o,o,o,z])
  | 9,true => some (10,[])
  | 10,true => some (2,[z,z,z,o,o,o])
  | _,_ => none

def finishCore : Finish := fun s => match s with
  | 0 => some [o,o,o]
  | 1 => some [o,o,o]
  | 2 => some [z,z,z,o,o,o]
  | 3 => some []
  | 4 => some [z,z,z,o,o,o]
  | 6 => some [z,z,z,o,o,o,o,o,o]
  | 7 => some [z,z,z,o,o,o,o,o,o]
  | 8 => some [z,z,z,o,o,o,o,o,o]
  | 10 => some [z,z,z,o,o,o,o,o,o,o,o,o]
  | _ => none

def tick : Tick := fun s b => if s < 11 then tickCore s b else none
def finish : Finish := fun s => if s < 11 then finishCore s else none

theorem tick_sound (variant : Bool) : ∀ s b t u w v,
    tick s b = some (t,u) → sem variant t w v → sem variant s (b::w) (u++v) := by
  intro s b t u w v h hs
  have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ 11 ≤ s := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hlarge
  all_goals try (simp only [tick,show ¬s < 11 by omega,if_false] at h)
  all_goals cases b <;> simp [tick,tickCore] at h
  all_goals try (obtain ⟨rfl,rfl⟩ := h)
  -- one goal per valid edge, in state/bit order
  · exact hs
  · exact hs
  · change v=w at hs; subst v; exact stop00 variant w
  · exact rec01 variant w v hs
  · exact hs
  · exact hs
  · change v=w at hs; subst v; rfl
  · change v=w at hs; subst v; rfl
  · exact rec100 variant w v hs
  · change v=w at hs; subst v; exact stop101 variant w
  · exact hs
  · exact hs
  · exact rec1111 variant w v hs
  · exact hs
  · exact hs
  · exact rec111000 variant w v hs
  · change v=w at hs; subst v
    exact rec111001 variant w ([o,o,o,z]++w) (stop00 variant (z::w))
  · exact hs
  · exact rec1110111 variant w v hs

theorem finish_sound (variant : Bool) : ∀ s v, finish s = some v → sem variant s [] v := by
  intro s v h
  have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ 11 ≤ s := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hlarge
  all_goals try (simp only [finish,show ¬s < 11 by omega,if_false] at h)
  all_goals simp [finish,finishCore] at h
  all_goals subst v
  · intro L; exact ⟨5,by cases variant <;> rfl⟩
  · intro L; exact ⟨5,by cases variant <;> rfl⟩
  · intro L; exact ⟨11,by cases variant <;> rfl⟩
  · rfl
  · intro L; exact ⟨11,by cases variant <;> rfl⟩
  · intro L; exact ⟨21,by cases variant <;> rfl⟩
  · intro L; exact ⟨21,by cases variant <;> rfl⟩
  · intro L; exact ⟨21,by cases variant <;> rfl⟩
  · intro L; exact ⟨31,by cases variant <;> rfl⟩

end BB6Coverage.Agent35.Scan462463
