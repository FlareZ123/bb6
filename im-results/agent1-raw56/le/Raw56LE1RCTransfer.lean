import Raw56LEStutterCover

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent11Raw56.LE1RCTransfer
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent4Raw56.LEStutter

/-- false is 22936 (B1=1RF); true is 22926 (B1=0RE).
    Both leave F0 unspecified. -/
def table (b : Bool) : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some (if b then ⟨false,true,4⟩ else ⟨true,true,5⟩))
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,0⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨true,true,2⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,true => some (some ⟨false,true,3⟩)
  | _,_ => none

def cost (b : Bool) (z : Z0) : Nat :=
  if z.q = 1 ∧ z.l.headD false = true then (if b then 4 else 2) else 1

def block (b : Bool) (z : Z0) : Option Z0 := run0 (table b) (cost b z) z

theorem cost_pos (b : Bool) (z : Z0) : 0 < cost b z := by
  unfold cost
  split <;> cases b <;> decide

private theorem q_cases (q : Fin 6) : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega

/-- Every *successful* two-step B1/F1 donor block is identical to the
    four-step B1/E1/E0/C0 recipient block, for arbitrary untouched tails.
    The donor cannot successfully enter F0, so no recipient safety premise
    is needed. -/
theorem block_transfer (z w : Z0) (h : block false z = some w) : block true z = some w := by
  rcases z with ⟨q,l,r⟩
  rcases q_cases q with rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases l with
    | nil => exact h
    | cons a l =>
      cases a with
      | false => exact h
      | true =>
        first
        | exact h
        | cases r with
          | nil => simp [block,cost,run0,step0,table,move0] at h
          | cons x r =>
            cases x with
            | false => simp [block,cost,run0,step0,table,move0] at h
            | true => exact h

theorem live_transfer (h : Live (table false)) : Live (table true) := by
  apply live_of_long
  have H : ∀ k, ∃ n m z, k ≤ n ∧ k ≤ m ∧
      run0 (table false) n root = some z ∧ run0 (table true) m root = some z := by
    intro k
    induction k with
    | zero => exact ⟨0,0,root,by omega,by omega,rfl,rfl⟩
    | succ k ih =>
      obtain ⟨n,m,z,hn,hm,hb,hc⟩ := ih
      obtain ⟨w,hw⟩ := extend_live (table false) h n (cost false z) z hb
      have hw' : block false z = some w := hw
      have hwc := block_transfer z w hw'
      have hp := cost_pos false z
      have hpc := cost_pos true z
      exact ⟨n+cost false z,m+cost true z,w,by omega,by omega,join0 hb hw',join0 hc hwc⟩
  intro k
  obtain ⟨n,m,z,hn,hm,hb,hc⟩ := H k
  exact ⟨m,z,hm,hc⟩

theorem universal_transfer :
    (∀ m, compatible (table false) m → NeverHalts m) →
    (∀ m, compatible (table true) m → NeverHalts m) := by
  rw [universal_live,universal_live]
  exact live_transfer

#print axioms block_transfer
#print axioms live_transfer
#print axioms universal_transfer
end BB6.Agent11Raw56.LE1RCTransfer
