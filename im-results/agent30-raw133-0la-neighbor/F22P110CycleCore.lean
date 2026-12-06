import F22P110MacroCore

namespace BB6.Agent10F22P110Cycle
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump BB6.CorrelatedMacro BB6.TernaryCounter BB6.BinaryGrowth
open BB6.Agent10F22P110Macro
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Add an arbitrary left suffix behind the finite working stack. -/
def appendLeft (z : Z0) (L : W) : Z0 := ⟨z.q,z.l++L,z.r⟩

/-- While the current left list is nonempty, no transition can read
the extra left suffix. The next step may pop its last local cell;
the guard is checked again before the following step. -/
theorem step_append (p : PartialMachine) (z : Z0) (L : W)
    (h : z.l ≠ []) :
    step0 p (appendLeft z L) = (step0 p z).map (fun c => appendLeft c L) := by
  obtain ⟨q,l,r⟩ := z
  cases l with
  | nil => exact False.elim (h rfl)
  | cons b l =>
    simp only [appendLeft,List.cons_append,step0,List.headD_cons]
    cases he : (p (q,b)).bind id with
    | none => rfl
    | some mv =>
      simp only [Option.map_some]
      cases hd : mv.right <;> simp [move0,hd,List.cons_append]

/-- A finite replay that refuses to execute a step with an empty
local left list, so it is valid with every appended left context. -/
def guardedRun (p : PartialMachine) : Nat → Z0 → Option Z0
  | 0,z => some z
  | n+1,z => if z.l.isEmpty then none else (step0 p z).bind (guardedRun p n)

theorem guarded_sound (p : PartialMachine) (n : Nat) (z z' : Z0) (L : W)
    (h : guardedRun p n z = some z') :
    run0 p n (appendLeft z L) = some (appendLeft z' L) := by
  induction n generalizing z with
  | zero =>
    simp only [guardedRun,Option.some.injEq] at h
    subst z'
    rfl
  | succ n ih =>
    by_cases hz : z.l = []
    · simp [guardedRun,hz] at h
    · have hne : z.l.isEmpty = false := by cases hl : z.l <;> simp_all
      simp only [guardedRun,hne,Bool.false_eq_true,ite_false] at h
      cases he : step0 p z with
      | none => simp [he] at h
      | some c =>
        simp [he] at h
        rw [run0,step_append p z L hz,he]
        simpa using ih c h

theorem rep_append (w : W) (a b : Nat) :
    rep w (a+b) = rep w a ++ rep w b := by
  induction a with
  | zero => simp [rep]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [rep,ih,List.append_assoc]

def cfg (n : Nat) (w : W) : Z0 := B (rep P n) (true::false::w)

def Row := Nat × Nat × Nat × W
-- cost, additional outer blocks, trailing blank cells, next core
def rowCost (r : Row) : Nat := r.1
def rowInc (r : Row) : Nat := r.2.1
def rowPad (r : Row) : Nat := r.2.2.1
def rowNext (r : Row) : W := r.2.2.2
def rowOut (r : Row) : W := rep Q (rowInc r) ++ rowNext r ++ List.replicate (rowPad r) false

def checkRow (w : W) (r : Row) : Bool :=
  (decide (0 < rowCost r)) &&
  (guardedRun parent (rowCost r) (B [] (true::false::w)) == some (A [] (rowOut r)))

theorem row_sound (w : W) (r : Row) (h : checkRow w r = true) (n : Nat) :
    Live parent (cfg n w) (cfg (n+rowInc r) (rowNext r)) := by
  obtain ⟨ht,hr⟩ := Bool.and_eq_true_iff.mp h
  have he : guardedRun parent (rowCost r) (B [] (true::false::w)) =
      some (A [] (rowOut r)) := eq_of_beq hr
  have h1 := guarded_sound parent (rowCost r) _ _ (rep P n) he
  have h1' : run0 parent (rowCost r) (cfg n w) =
      some (A (rep P n) (rowOut r)) := by simpa [appendLeft,cfg,A,B,raw] using h1
  have h2 := outerTransport n (rowOut r)
  have h3 := pushN (rowInc r) (rep P n) (rowNext r ++ List.replicate (rowPad r) false)
  have h3' : run0 parent (5*rowInc r) (B (rep P n) (true::false::rowOut r)) =
      some (B (rep P (n+rowInc r)) (true::false::(rowNext r ++ List.replicate (rowPad r) false))) := by
    rw [Nat.add_comm n (rowInc r),rep_append]
    simpa [rowOut,List.append_assoc] using h3
  have hh := join0 (join0 h1' h2) h3'
  refine ⟨_,_,by omega,hh,?_⟩
  exact ⟨rfl,stack_refl _,stack_symm (stack_pad _ _)⟩

def checkChain (w : W) : List Row → Bool
  | [] => true
  | r::rs => checkRow w r && checkChain (rowNext r) rs

def growth : List Row → Nat
  | [] => 0
  | r::rs => rowInc r + growth rs

def finalWord (w : W) : List Row → W
  | [] => w
  | r::rs => finalWord (rowNext r) rs

theorem chain_live (w : W) (r : Row) (rs : List Row)
    (h : checkChain w (r::rs) = true) (n : Nat) :
    Live parent (cfg n w) (cfg (n+growth (r::rs)) (finalWord w (r::rs))) := by
  induction rs generalizing n w r with
  | nil =>
    have h1 : checkRow w r = true := (Bool.and_eq_true_iff.mp h).1
    simpa [growth,finalWord] using row_sound w r h1 n
  | cons r' rs ih =>
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
    have hh := live_trans parent (row_sound w r h1 n) (ih (rowNext r) r' h2 (n+rowInc r))
    simpa [growth,finalWord,Nat.add_assoc] using hh

#print axioms guarded_sound
#print axioms row_sound
#print axioms chain_live

end BB6.Agent10F22P110Cycle
