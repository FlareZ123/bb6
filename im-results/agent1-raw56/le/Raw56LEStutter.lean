import SweepPumping

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent4Raw56.LEStutter
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper

inductive Family where
  | one | two
  deriving DecidableEq

/-- Family one: 23904 / 24607. Family two: 23939 / 23940. -/
def table (f : Family) (b : Bool) : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some (match f with | .one => ⟨false,true,3⟩ | .two => ⟨false,true,2⟩))
  | 1,false => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some (match f with | .one => ⟨false,true,0⟩ | .two => ⟨false,false,4⟩))
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨true,true,5⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,false => some (some (match f with | .one => if b then ⟨false,true,3⟩ else ⟨false,false,5⟩ | .two => ⟨false,true,0⟩))
  | 5,true => some (some (match f with | .one => ⟨true,true,2⟩ | .two => if b then ⟨false,false,4⟩ else ⟨false,false,2⟩))
  | _,_ => none

/-- Group each E0 entry into F with its complete return to a non-F state. -/
def cost (f : Family) (b : Bool) (z : Z0) : Nat :=
  if z.q = 4 ∧ z.l.headD false = false then
    match f with
    | .one => if z.r.headD false then 2 else if b then 2 else 4
    | .two => if z.r.headD false then 3 else 2
  else 1

def block (f : Family) (b : Bool) (z : Z0) := run0 (table f b) (cost f b z) z

theorem cost_pos (f : Family) (b : Bool) (z : Z0) : 0 < cost f b z := by
  unfold cost
  split <;> try omega
  cases f <;> cases b <;> cases z.r.headD false <;> decide

private theorem q_cases (q : Fin 6) (h : q ≠ 5) : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 := by
  have hv : q.val < 6 := q.isLt
  have h5 : q.val ≠ 5 := by intro he; apply h; apply Fin.ext; exact he
  have hh : q.val=0 ∨ q.val=1 ∨ q.val=2 ∨ q.val=3 ∨ q.val=4 := by omega
  rcases hh with he|he|he|he|he
  · exact Or.inl (Fin.ext he)
  · exact Or.inr (Or.inl (Fin.ext he))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext he)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext he))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext he))))

theorem block_eq (f : Family) (b c : Bool) (z : Z0) (h : z.q ≠ 5) : block f b z = block f c z := by
  rcases z with ⟨q,l,r⟩
  rcases q_cases q h with rfl|rfl|rfl|rfl|rfl <;>
    cases f <;> cases b <;> cases c <;>
    cases l with
    | nil => cases r with | nil => rfl | cons a r => cases a <;> rfl
    | cons a l => cases a <;> cases r with | nil => rfl | cons d r => cases d <;> rfl

macro "nonF" : tactic => `(tactic| first
    | exact (by decide : (none : Option (Fin 6)) ≠ some 5)
    | exact (by decide : (some 0 : Option (Fin 6)) ≠ some 5)
    | exact (by decide : (some 1 : Option (Fin 6)) ≠ some 5)
    | exact (by decide : (some 2 : Option (Fin 6)) ≠ some 5)
    | exact (by decide : (some 3 : Option (Fin 6)) ≠ some 5)
    | exact (by decide : (some 4 : Option (Fin 6)) ≠ some 5))

private theorem block_noF (f : Family) (b : Bool) (z : Z0) (h : z.q ≠ 5) : (block f b z).map Z0.q ≠ some 5 := by
  rcases z with ⟨q,l,r⟩
  rcases q_cases q h with rfl|rfl|rfl|rfl|rfl <;>
    cases f <;> cases b <;>
    cases l with
    | nil => cases r with | nil => nonF | cons a r => cases a <;> nonF
    | cons a l => cases a <;> cases r with | nil => nonF | cons d r => cases d <;> nonF

theorem block_closed (f : Family) (b : Bool) (z w : Z0) (h : z.q ≠ 5) (hw : block f b z = some w) : w.q ≠ 5 := by
  have hn := block_noF f b z h
  rw [hw] at hn
  intro he
  apply hn
  exact congrArg some he

def root : Z0 := ⟨0,[],[]⟩
def Live (p : PartialMachine) : Prop := ∀ n, ∃ z, run0 p n root = some z

theorem extend_live (p : PartialMachine) (h : Live p) (n k : Nat) (z : Z0) (hz : run0 p n root = some z) : ∃ w, run0 p k z = some w := by
  obtain ⟨w,hw⟩ := h (n+k)
  rw [run0_add,hz] at hw
  exact ⟨w,hw⟩

theorem live_of_long (p : PartialMachine) (h : ∀ k, ∃ n z, k ≤ n ∧ run0 p n root = some z) : Live p := by
  intro k
  obtain ⟨n,z,hn,hz⟩ := h k
  rw [show n=k+(n-k) by omega,run0_add] at hz
  cases hw : run0 p k root with
  | none => simp [hw] at hz
  | some w => exact ⟨w,rfl⟩

theorem live_transfer (f : Family) (b c : Bool) (h : Live (table f b)) : Live (table f c) := by
  apply live_of_long
  have H : ∀ k, ∃ n m z, k ≤ n ∧ k ≤ m ∧ z.q ≠ 5 ∧ run0 (table f b) n root = some z ∧ run0 (table f c) m root = some z := by
    intro k
    induction k with
    | zero => exact ⟨0,0,root,by omega,by omega,by decide,rfl,rfl⟩
    | succ k ih =>
      obtain ⟨n,m,z,hn,hm,hq,hb,hc⟩ := ih
      obtain ⟨w,hw⟩ := extend_live (table f b) h n (cost f b z) z hb
      have hw' : block f b z = some w := hw
      have hwc : block f c z = some w := (block_eq f b c z hq).symm.trans hw'
      have hp := cost_pos f b z
      have hpc := cost_pos f c z
      exact ⟨n+cost f b z,m+cost f c z,w,by omega,by omega,block_closed f b z w hq hw',join0 hb hw,join0 hc hwc⟩
  intro k
  obtain ⟨n,m,z,hn,hm,hq,hb,hc⟩ := H k
  exact ⟨m,z,hm,hc⟩

theorem live_iff (f : Family) : Live (table f false) ↔ Live (table f true) :=
  ⟨live_transfer f false true,live_transfer f true false⟩

theorem live_never (p : PartialMachine) (h : Live p) (m : Machine) (hm : compatible p m) : NeverHalts m := by
  intro n
  obtain ⟨z,hz⟩ := h n
  have hz' : (zrun p n start).map project = some z := (run_project p n start).trans hz
  cases he : zrun p n start with
  | none => simp [he] at hz'
  | some w =>
    have hw := zrun_sound p m hm n start w he
    rw [start_embed] at hw
    rw [hw]
    rfl

theorem paired_never (f : Family) (b c : Bool) (h : Live (table f b)) (m : Machine) (hm : compatible (table f c) m) : NeverHalts m :=
  live_never (table f c) (live_transfer f b c h) m hm

#print axioms block_eq
#print axioms block_closed
#print axioms live_iff
#print axioms paired_never
end BB6.Agent4Raw56.LEStutter
