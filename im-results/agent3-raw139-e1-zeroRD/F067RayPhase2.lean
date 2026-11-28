/- Exact weighted composition of the middle phase of F067. -/
import F067RayParts
import F067Phase2Cost
open BB6BlockFAR
namespace BB6.Agent3F067
open F067Cost BB6.Agent3F067Phase2Cost
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def runOpenSubCalls : Nat → Nat → RLEStack → Option (Nat × RLEStack)
  | 0, _, s => some (0,s)
  | n+1, fuel, s =>
    match runSubSim fuel true true s with
    | .stepped c s' => (runOpenSubCalls n fuel s').map (fun (d,t) => (c+d,t))
    | _ => none

theorem shift_zero_f067 (ks : List Nat) : shift 0 ks = ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [shift,ih]

theorem runOpenSubCalls_sound (n fuel : Nat) (s t : RLEStack) (c : Nat)
    (h : runOpenSubCalls n fuel s = some (c,t)) (U ks : List Nat)
    (hne : ks ≠ []) :
    TopStep (c+overhead n ks) (TowerA3 ks (evalRLE s ++ U))
      (TowerA3 (shift (2*n) ks) (evalRLE t ++ U)) := by
  induction n generalizing s t c ks with
  | zero =>
    simp only [runOpenSubCalls,Option.some.injEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    simp only [Nat.mul_zero,shift_zero_f067,overhead,Nat.add_zero]
    rfl
  | succ n ih =>
    unfold runOpenSubCalls at h
    cases hs : runSubSim fuel true true s with
    | abort => rw [hs] at h; contradiction
    | halted => rw [hs] at h; contradiction
    | stepped d s' =>
      rw [hs] at h
      dsimp only at h
      cases hr : runOpenSubCalls n fuel s' with
      | none => rw [hr] at h; contradiction
      | some p =>
        rcases p with ⟨e,t'⟩
        rw [hr] at h
        simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩
        have h1 := towerStep ks hne (runSubSim_sound_open U hs)
        rw [shift_eq] at h1
        have h2 := ih s' t' e hr (shift 2 ks) (shift_ne_nil 2 hne)
        rw [shift_add,show 2*n+2=2*(n+1) by omega] at h2
        simp only [overhead,tick]
        exact_counted (ReachesIn.trans h1 h2)

def calls1to10ZeroIn : RLEStack := [(0,1),(3,1),(0,9),(6,1)]
def calls1to10ZeroOut : RLEStack :=
  [(0,1),(3,2),(0,2),(12,1),(3,1),(0,1),(3,1),(9,1)]
def calls1to10PosIn : RLEStack := [(0,1),(3,1),(0,10)]
def calls1to10PosOut : RLEStack :=
  [(0,1),(3,2),(0,2),(12,1),(3,1),(0,1),(3,2)]

theorem calls1to10Zero : runOpenSubCalls 10 50 calls1to10ZeroIn =
    some (920,calls1to10ZeroOut) := by decide +kernel
theorem calls1to10Pos : runOpenSubCalls 10 50 calls1to10PosIn =
    some (920,calls1to10PosOut) := by decide +kernel

theorem calls1to10_topStep (m : Nat) (U ks : List Nat) (hne : ks ≠ []) :
    TopStep (920+overhead 10 ks)
      (TowerA3 ks (0::3::(List.replicate (8*m+9) 0 ++ 6::U)))
      (TowerA3 (shift 20 ks) (B3 3 (headForA m U))) := by
  cases m with
  | zero =>
    have h := runOpenSubCalls_sound 10 50 _ _ 920 calls1to10Zero U ks hne
    simpa [calls1to10ZeroIn,calls1to10ZeroOut,evalRLE,B3,headForA] using h
  | succ m =>
    let V := List.replicate (8*m+7) 0 ++ 6::U
    have he : 8*(m+1)+9 = 10+(8*m+7) := by omega
    rw [he,List.replicate_add,List.append_assoc]
    have h := runOpenSubCalls_sound 10 50 _ _ 920 calls1to10Pos V ks hne
    simpa [calls1to10PosIn,calls1to10PosOut,evalRLE,B3,headForA,V] using h

theorem body_cycle_step (m k : Nat) (ks : List Nat) (hne : ks ≠ []) :
    TopStep (cycleWeight m k (summarize ks))
      (TowerA3 ks (bodyStack (8*m+9) (3*(k+1))))
      (TowerA3 (cycleDigits ks) (bodyStack (8*m+1) (3*(k+2)))) := by
  have h1 := calls1to10_topStep m (midPrefix ++ [3*(k+1),2]) ks hne
  change TopStep _ (TowerA3 ks (bodyStack (8*m+9) (3*(k+1)))) _ at h1
  have h2 := towerStep (shift 20 ks) (shift_ne_nil 20 hne) (call11_subStep m k)
  rw [shift_eq,shift_add] at h2
  have h3 := F067Cost.tower_absorb countedAlgebra 4 (shift 22 ks)
      (bodyStack (8*m+1) (3*(k+2)))
  simp only [← tower_eq] at h3
  change TopStep _ _ (TowerA3 (cycleDigits ks) _) at h3
  have h12 := ReachesIn.trans h1 h2
  have h123 := ReachesIn.trans h12 h3
  rw [overhead_ten,show (20:Nat)=2*10 by decide,g_shift,absorb_after_eleven ks hne] at h123
  change TopStep (13*g ks+78*d ks+160*m+28*k+1283154) _ _
  exact_counted h123

theorem body_cycles_all (n m k : Nat) (ks : List Nat) (hne : ks ≠ []) :
    TopStep (foldWeight n m k ks)
      (TowerA3 ks (bodyStack (8*(m+n)+1) (3*(k+1))))
      (TowerA3 (foldDigits n ks) (bodyStack (8*m+1) (3*(k+n+1)))) := by
  induction n generalizing k ks with
  | zero =>
    simp only [foldWeight,foldDigits,Nat.add_zero]
    rfl
  | succ n ih =>
    rw [show 8*(m+(n+1))+1=8*(m+n)+9 by omega]
    have h1 := body_cycle_step (m+n) k ks hne
    have h2 := ih (k+1) (cycleDigits ks) (cycleDigits_ne_nil ks)
    rw [show (k+1)+n+1=k+(n+1)+1 by omega] at h2
    exact ReachesIn.trans h1 h2

#print axioms runOpenSubCalls_sound
#print axioms body_cycle_step
#print axioms body_cycles_all
end BB6.Agent3F067
