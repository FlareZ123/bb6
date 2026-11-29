import Raw56LEStutterCover

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent4Raw56.LE1RCStutter
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open BB6.Agent4Raw56.LEStutter

/-- The two exact one-hole tables are frozen Raw56 E0=1RC residuals 22923
    (B1 = 0LC) and 22934 (B1 = 1RB).  Their only differing instruction is B1. -/
def table (b : Bool) : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some (if b then ⟨true,true,1⟩ else ⟨false,false,2⟩))
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,0⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨true,true,2⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,false => none
  | 5,true => some (some ⟨false,true,3⟩)
  | _,_ => none

/-- Every entry into B is a right move that writes 1.  Thus a B-head always
    has a 1 immediately to its left. -/
def Safe (z : Z0) : Prop := z.q ≠ 1 ∨ z.l.tail.headD false = true

private theorem q_cases (q : Fin 6) :
    q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
  have hv : q.val < 6 := q.isLt
  have hh : q.val=0 ∨ q.val=1 ∨ q.val=2 ∨ q.val=3 ∨ q.val=4 ∨ q.val=5 := by omega
  rcases hh with h|h|h|h|h|h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h)))))

theorem safe_root : Safe root := by
  simp [Safe,root]

private theorem incomingB (b : Bool) (q : Fin 6) (a : Bool) (mv : Move)
    (h : table b (q,a) = some (some mv)) (hn : mv.next = 1) :
    mv.write = true ∧ mv.right = true := by
  rcases q_cases q with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    cases a <;> cases b <;> simp_all [table]

theorem safe_step (b : Bool) (z w : Z0)
    (h : step0 (table b) z = some w) : Safe w := by
  rcases z with ⟨q,l,r⟩
  cases ht : table b (q,l.headD false) with
  | none => simp [step0,ht] at h
  | some x =>
      cases x with
      | none => simp [step0,ht] at h
      | some mv =>
          have hmove : move0 mv ⟨q,l,r⟩ = w := by
            simpa [step0,ht] using h
          by_cases hn : mv.next = 1
          · have hw := incomingB b q (l.headD false) mv ht hn
            rw [hmove]
            simp [Safe,move0,hw.1,hw.2,hn]
          · rw [hmove]
            simp [Safe,move0,hn]

theorem safe_run (b : Bool) (n : Nat) (z w : Z0)
    (hz : Safe z) (h : run0 (table b) n z = some w) : Safe w := by
  induction n generalizing z with
  | zero => simpa [run0] using hz
  | succ n ih =>
      simp only [run0] at h
      cases hs : step0 (table b) z with
      | none => simp [hs] at h
      | some z' =>
          have hz' : Safe z' := safe_step b z z' hs
          have hr : run0 (table b) n z' = some w := by simpa [hs] using h
          exact ih z' hz' hr

def cost (b : Bool) (z : Z0) : Nat :=
  if z.q = 1 ∧ z.l.headD false = true then (if b then 1 else 3) else 1

def block (b : Bool) (z : Z0) : Option Z0 :=
  run0 (table b) (cost b z) z

theorem cost_pos (b : Bool) (z : Z0) : 0 < cost b z := by
  unfold cost
  split
  · cases b <;> simp
  · simp

private theorem step_eq_of_not_B1 (z : Z0)
    (hB : ¬ (z.q = 1 ∧ z.l.headD false = true)) :
    step0 (table false) z = step0 (table true) z := by
  rcases z with ⟨q,l,r⟩
  rcases q_cases q with rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases l with
    | nil => simp [step0,table,move0] <;> rfl
    | cons a l =>
        cases a with
        | false => simp [step0,table,move0] <;> rfl
        | true => simp_all [step0,table,move0] <;> rfl

private theorem block_eq_false_true (z : Z0) (hz : Safe z) :
    block false z = block true z := by
  by_cases hB : z.q = 1 ∧ z.l.headD false = true
  · have hleft : z.l.tail.headD false = true := by
      rcases hz with hq|hl
      · exact False.elim (hq hB.1)
      · exact hl
    rcases z with ⟨q,l,r⟩
    have hq : q = 1 := hB.1
    subst q
    cases l with
    | nil => simp at hB
    | cons a l =>
        cases a with
        | false => simp at hB
        | true =>
            cases l with
            | nil => simp at hleft
            | cons d l =>
                cases d with
                | false => simp at hleft
                | true =>
                    cases r with
                    | nil => simp [block,cost,run0,step0,table,move0]
                    | cons x r => cases x <;> simp [block,cost,run0,step0,table,move0]
  · have hstep := step_eq_of_not_B1 z hB
    have hcostA : cost false z = 1 := by
      unfold cost
      split
      · rename_i h
        exact False.elim (hB h)
      · rfl
    have hcostB : cost true z = 1 := by
      unfold cost
      split
      · rename_i h
        exact False.elim (hB h)
      · rfl
    simp [block,hcostA,hcostB,run0]
    exact hstep

theorem block_eq (b c : Bool) (z : Z0) (hz : Safe z) :
    block b z = block c z := by
  cases b <;> cases c
  · rfl
  · exact block_eq_false_true z hz
  · exact (block_eq_false_true z hz).symm
  · rfl

theorem block_safe (b : Bool) (z w : Z0) (hz : Safe z)
    (hw : block b z = some w) : Safe w := by
  exact safe_run b (cost b z) z w hz hw

theorem live_transfer (b c : Bool) (h : Live (table b)) :
    Live (table c) := by
  apply live_of_long
  have H : ∀ k, ∃ n m z, k ≤ n ∧ k ≤ m ∧ Safe z ∧
      run0 (table b) n root = some z ∧ run0 (table c) m root = some z := by
    intro k
    induction k with
    | zero => exact ⟨0,0,root,by omega,by omega,safe_root,rfl,rfl⟩
    | succ k ih =>
        obtain ⟨n,m,z,hn,hm,hz,hb,hc⟩ := ih
        obtain ⟨w,hw⟩ := extend_live (table b) h n (cost b z) z hb
        have hw' : block b z = some w := hw
        have hwc : block c z = some w := (block_eq b c z hz).symm.trans hw'
        have hp := cost_pos b z
        have hpc := cost_pos c z
        have hSafeW : Safe w := block_safe b z w hz hw'
        exact ⟨n+cost b z,m+cost c z,w,by omega,by omega,hSafeW,
          join0 hb hw',join0 hc hwc⟩
  intro k
  obtain ⟨n,m,z,hn,hm,hz,hb,hc⟩ := H k
  exact ⟨m,z,hm,hc⟩

theorem live_iff : Live (table false) ↔ Live (table true) :=
  ⟨live_transfer false true,live_transfer true false⟩

theorem universal_iff :
    (∀ m, compatible (table false) m → NeverHalts m) ↔
    (∀ m, compatible (table true) m → NeverHalts m) := by
  rw [universal_live,universal_live,live_iff]

#print axioms safe_step
#print axioms block_eq_false_true
#print axioms live_iff
#print axioms universal_iff

end BB6.Agent4Raw56.LE1RCStutter
