import F301Phase

namespace BB6.Agent21F301
open BB6.RosterMerge
set_option maxHeartbeats 1000000

/-- Each natural counts the ones before the next zero.  The unrepresented
    infinite suffix consists of zero gaps. -/
def gapBits : List Nat → List Bool
  | [] => []
  | a::s => List.replicate a true ++ false :: gapBits s

theorem gapBits_nonempty (a : Nat) (s : List Nat) : gapBits (a::s) ≠ [] := by
  simp [gapBits]

theorem splitOnes_gap (a : Nat) (s : List Nat) :
    splitOnes (gapBits (a::s)) = (a,false::gapBits s) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    change splitOnes (true :: gapBits (a::s)) = _
    rw [splitOnes,ih]

/-- The odd pop which writes 01 increments precisely the first gap;
    it introduces one new zero gap, and changes no later digit. -/
theorem prepend01_gap301 (a : Nat) (s : List Nat) :
    false :: true :: gapBits (a::s) = gapBits (0::(a+1)::s) := by
  simp [gapBits,List.replicate_succ]

/-- The other two odd pops introduce two or three zero gaps. -/
theorem prepend00_gap301 (a : Nat) (s : List Nat) :
    push false (push false (gapBits (a::s))) = gapBits (0::0::a::s) := by
  simp [push,gapBits]

theorem prepend000_gap301 (a : Nat) (s : List Nat) :
    push false (push false (push false (gapBits (a::s)))) = gapBits (0::0::0::a::s) := by
  simp [push,gapBits]

/-- Right sweep reads the first gap, without inspecting any later run. -/
theorem sweep_gap301 (l : List Bool) (m : Nat) (s : List Nat) :
    runR machine (m+2) (phaseCfg false l (gapBits (m::s))) =
      cfg 1 (clearPush (m+1) (push true l)) (false::gapBits s) := by
  have h := even_sweep_run l (gapBits (m::s))
  simpa [evenSweepClock,evenLeft,evenSuffix,splitOnes_gap] using h

def swept (m : Nat) (l : List Bool) := clearPush (m+1) (push true l)

/-- E: the next gap is zero. Two gaps disappear, and the machine changes to
    the odd phase. The entire unread suffix is arbitrary. -/
theorem e_gap301 (l : List Bool) (m : Nat) (s : List Nat) :
    runR machine (m+4) (phaseCfg false l (gapBits (m::0::s))) =
      phaseCfg true (swept m l) (gapBits s) := by
  rw [show m+4 = (m+2)+2 by omega,runR_add,sweep_gap301]
  rfl

/-- F: the next gap is one. Two gaps disappear, and the machine stays even. -/
theorem f_gap301 (l : List Bool) (m : Nat) (s : List Nat) :
    runR machine (m+5) (phaseCfg false l (gapBits (m::1::s))) =
      phaseCfg false (push true (swept m l)) (gapBits s) := by
  rw [show m+5 = (m+2)+3 by omega,runR_add,sweep_gap301]
  rfl

/-- G: a second gap of two followed by zero. Three gaps disappear. -/
theorem g_gap301 (l : List Bool) (m : Nat) (s : List Nat) :
    runR machine (m+9) (phaseCfg false l (gapBits (m::2::0::s))) =
      phaseCfg false (push false (push false (push true (swept m l)))) (gapBits s) := by
  rw [show m+9 = (m+2)+7 by omega,runR_add,sweep_gap301]
  have h := rightCase_run (swept m l) (false::gapBits (2::0::s)) (by rfl)
  simpa [rightCase,gapBits,RosterMerge.get,push,swept,phaseCfg] using h

/-- H: a second gap of two followed by a positive gap. The first two gaps
    disappear; the next is decremented and prefixed with three zero gaps. -/
theorem h_gap301 (l : List Bool) (m a : Nat) (s : List Nat) :
    runR machine (m+10) (phaseCfg false l (gapBits (m::2::(a+1)::s))) =
      phaseCfg true (swept m l) (gapBits (0::0::0::a::s)) := by
  rw [show m+10 = (m+2)+8 by omega,runR_add,sweep_gap301]
  have h := rightCase_run (swept m l) (false::gapBits (2::(a+1)::s)) (by rfl)
  simpa [rightCase,gapBits,List.replicate_succ,RosterMerge.get,push,swept,phaseCfg] using h

/-- The only fatal case has second gap at least three.  Its clock includes
    the fatal primitive transition, regardless of the sizes of both gaps. -/
theorem fatal_gap301 (l : List Bool) (m a : Nat) (s : List Nat) :
    RHalt machine (phaseCfg false l (gapBits (m::(a+3)::s))) (m+6) := by
  have h : runR machine (m+5) (phaseCfg false l (gapBits (m::(a+3)::s))) =
    cfg 4 (push false (push false (push true (swept m l))))
      (true :: List.replicate a true ++ false :: gapBits s) := by
    rw [show m+5 = (m+2)+3 by omega,runR_add,sweep_gap301]
    rfl
  constructor
  · rw [show m+6 = (m+5)+1 by omega,runR_add,h]
    rfl
  · intro k hk
    exact prefix_live _ _ _ _ _ h (by omega)

#print axioms prepend01_gap301
#print axioms prepend00_gap301
#print axioms prepend000_gap301
#print axioms sweep_gap301
#print axioms e_gap301
#print axioms f_gap301
#print axioms g_gap301
#print axioms h_gap301
#print axioms fatal_gap301
end BB6.Agent21F301
