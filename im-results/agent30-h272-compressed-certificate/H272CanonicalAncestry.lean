import H272ResetSweep

namespace H272CanonicalAncestry
open H272Region

/-- Low-side paired dynamics, with deviation e=3b-S. -/
def dev (p : Point) : Int := 3*p.b-p.s
def cycle (p : Point) : Point := ⟨p.s+24,16*p.b-5*p.s-112⟩

theorem ud (s b : Int) (hs : s%4=3) (hb : b%4=1)
    (hS : 100≤s) (he : 3*b-s≤24) (h : 57≤s+4*(3*b-s)) :
    Rch ⟨s,b⟩ ⟨s+10,4*b-s-18⟩ := by
  have hu : Rch (⟨s,b⟩:Point) (Letter.U.map.app ⟨s,b⟩) := by
    apply letter_sound
    · simp [Letter.need,Lin.val]; omega
    · simp [Letter.mods,Cong.Holds,Lin.val]; omega
  have hd : Rch (Letter.U.map.app ⟨s,b⟩) (Letter.D.map.app (Letter.U.map.app ⟨s,b⟩)) := by
    apply letter_sound
    · simp [Letter.need,Lin.val,Letter.map,Tr.app]; omega
    · simp [Letter.mods]
  have hr := rch_trans hu hd
  have eq : Letter.D.map.app (Letter.U.map.app ⟨s,b⟩) = ⟨s+10,4*b-s-18⟩ := by
    simp [Letter.map,Tr.app]; constructor <;> omega
  rwa [eq] at hr

theorem vd (s b : Int) (hs : s%4=1) (hb : b%4=3)
    (hS : 100≤s) (he : 3*b-s≤32) (h : 93≤s+4*(3*b-s)) :
    Rch ⟨s,b⟩ ⟨s+14,4*b-s-30⟩ := by
  have hu : Rch (⟨s,b⟩:Point) (Letter.V.map.app ⟨s,b⟩) := by
    apply letter_sound
    · simp [Letter.need,Lin.val]; omega
    · simp [Letter.mods,Cong.Holds,Lin.val]; omega
  have hd : Rch (Letter.V.map.app ⟨s,b⟩) (Letter.D.map.app (Letter.V.map.app ⟨s,b⟩)) := by
    apply letter_sound
    · simp [Letter.need,Lin.val,Letter.map,Tr.app]; omega
    · simp [Letter.mods]
  have hr := rch_trans hu hd
  have eq : Letter.D.map.app (Letter.V.map.app ⟨s,b⟩) = ⟨s+14,4*b-s-30⟩ := by
    simp [Letter.map,Tr.app]; constructor <;> omega
  rwa [eq] at hr

theorem vx (s b : Int) (hs : s%4=1) (hb : b%4=3)
    (hS : 100≤s) (he : 3*b-s≤32) (hlo : 15≤s+(3*b-s))
    (hhi : s+4*(3*b-s)≤87) :
    Rch ⟨s,b⟩ (resetPoint 22 (s+31)) := by
  have hv : Rch (⟨s,b⟩:Point) (Letter.V.map.app ⟨s,b⟩) := by
    apply letter_sound
    · simp [Letter.need,Lin.val]; omega
    · simp [Letter.mods,Cong.Holds,Lin.val]; omega
  have hx : Rch (Letter.V.map.app ⟨s,b⟩) (Letter.X.map.app (Letter.V.map.app ⟨s,b⟩)) := by
    apply letter_sound
    · simp [Letter.need,Lin.val,Letter.map,Tr.app]; omega
    · simp [Letter.mods,Cong.Holds,Lin.val,Letter.map,Tr.app]; omega
  have hr := rch_trans hv hx
  have eq : Letter.X.map.app (Letter.V.map.app ⟨s,b⟩) = resetPoint 22 (s+31) := by
    simp [Letter.map,Tr.app,resetPoint]; constructor <;> omega
  rwa [eq] at hr

theorem cycle_sound (p : Point) (hs : p.s%4=3) (hb : p.b%4=1)
    (hS : 100≤p.s) (he : dev p≤24) (h : 339≤p.s+16*dev p) :
    Rch p (cycle p) := by
  rcases p with ⟨s,b⟩
  simp [dev] at hs hb hS he h
  have hu := ud s b hs hb hS he (by omega)
  have hv := vd (s+10) (4*b-s-18) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have hr := rch_trans hu hv
  have eq : (⟨s+10+14,4*(4*b-s-18)-(s+10)-30⟩:Point) = cycle ⟨s,b⟩ := by
    simp [cycle]; constructor <;> omega
  rwa [eq] at hr

theorem tail_sound (p : Point) (hs : p.s%4=3) (hb : p.b%4=1)
    (hS : 100≤p.s) (he : dev p≤24)
    (hlo : 69≤p.s+4*dev p) (hhi : p.s+16*dev p≤333) :
    Rch p (resetPoint 22 (p.s+41)) := by
  rcases p with ⟨s,b⟩
  simp [dev] at hs hb hS he hlo hhi
  have hu := ud s b hs hb hS he (by omega)
  have hx := vx (s+10) (4*b-s-18) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  have hr := rch_trans hu hx
  simpa [show s+10+31=s+41 by omega] using hr

/-- The exact UDVD iteration, with a closed deviation formula. -/
def cyPoint (p : Point) : Nat → Point
  | 0 => p
  | j+1 => cycle (cyPoint p j)

@[simp] theorem cyPoint_zero (p : Point) : cyPoint p 0=p := rfl
theorem cyPoint_succ (p : Point) (j : Nat) :
    cyPoint p (j+1)=cycle (cyPoint p j) := rfl

theorem cycle_dev (p : Point) : dev (cycle p)=16*dev p-360 := by
  simp [cycle,dev]; omega

theorem cyPoint_dev (p : Point) (j : Nat) :
    dev (cyPoint p j) = 24+(16:Int)^j*(dev p-24) := by
  induction j with
  | zero => simp; omega
  | succ j ih =>
    rw [cyPoint_succ,cycle_dev,ih,Int.pow_succ]
    simp [Int.mul_add,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    omega

theorem cyPoint_s (p : Point) (j : Nat) : (cyPoint p j).s=p.s+24*(j:Int) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [cyPoint_succ]
    simp [cycle,ih,Int.natCast_add,Int.mul_add]
    omega

theorem cyPoint_mod (p : Point) (hs : p.s%4=3) (hb : p.b%4=1) (j : Nat) :
    (cyPoint p j).s%4=3 ∧ (cyPoint p j).b%4=1 := by
  induction j with
  | zero => simpa using And.intro hs hb
  | succ j ih =>
    rw [cyPoint_succ]
    simp [cycle]
    omega

theorem cyPoint_dev_le22 (p : Point) (h : dev p≤22) (j : Nat) :
    dev (cyPoint p j)≤22 := by
  induction j with
  | zero => simpa using h
  | succ j ih => rw [cyPoint_succ,cycle_dev]; omega

/-- The last-cycle guard implies every earlier guard. -/
theorem cyPoint_guard_back (p : Point) (h : dev p≤22) (j : Nat)
    (hg : 339≤(cyPoint p (j+1)).s+16*dev (cyPoint p (j+1))) :
    339≤(cyPoint p j).s+16*dev (cyPoint p j) := by
  have he := cyPoint_dev_le22 p h j
  rw [cyPoint_succ,cycle_dev] at hg
  simp [cycle] at hg
  omega

theorem cyPoint_path (p : Point) (hs : p.s%4=3) (hb : p.b%4=1)
    (hS : 100≤p.s) (he : dev p≤22) (j : Nat)
    (hg : j≠0 → 339≤(cyPoint p (j-1)).s+16*dev (cyPoint p (j-1))) :
    Rch p (cyPoint p j) := by
  induction j with
  | zero => simpa using rch_refl p
  | succ j ih =>
    have hg' : 339≤(cyPoint p j).s+16*dev (cyPoint p j) := by simpa using hg (by omega)
    have hr := ih (fun hj => by
      apply cyPoint_guard_back p he (j-1)
      rw [show j-1+1=j by omega]
      exact hg')
    obtain ⟨hs',hb'⟩ := cyPoint_mod p hs hb j
    have hS' : 100≤(cyPoint p j).s := by rw [cyPoint_s]; omega
    have he' : dev (cyPoint p j)≤24 := by have h := cyPoint_dev_le22 p he j; omega
    rw [cyPoint_succ]
    exact rch_trans hr (cycle_sound _ hs' hb' hS' he' hg')

#print axioms cycle_sound
#print axioms tail_sound
#print axioms cyPoint_path
end H272CanonicalAncestry
