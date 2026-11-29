import Raw56LE22934
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent11Raw56.LE22923
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent4Raw56.LEStutter
abbrev donor := LE22934.table
def table : PartialMachine := fun s => if s = (1,true) then some (some ⟨false,false,2⟩) else donor s
def Good (z : Z0) : Prop := z.q = 1 → z.l.tail.headD false = true
def cost (z : Z0) : Nat := if z.q = 1 ∧ z.l.headD false = true then 3 else 1

theorem goodStep (z w : Z0) (h : run0 donor 1 z = some w) : Good w := by
  obtain ⟨q,l,r⟩ := z
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases l with
  | nil => first | (change none = some w at h; contradiction) | (change some _ = some w at h; injection h with hh; subst w; unfold Good; intro hh; first | rfl | contradiction | (exfalso; have hval := congrArg Fin.val hh; simp [move0] at hval; omega))
  | cons b l => cases b <;> first | (change none = some w at h; contradiction) | (change some _ = some w at h; injection h with hh; subst w; unfold Good; intro hh; first | rfl | contradiction | (exfalso; have hval := congrArg Fin.val hh; simp [move0] at hval; omega))

theorem transfer (z w : Z0) (hg : Good z) (h : run0 donor 1 z = some w) :
    run0 table (cost z) z = some w := by
  obtain ⟨q,l,r⟩ := z
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases l with
  | nil => exact h
  | cons b l =>
    cases b
    · exact h
    · first | exact h | (
      cases l with
      | nil => simp [Good] at hg
      | cons b l =>
        cases b
        · simp [Good] at hg
        · exact h)

theorem cost_pos (z : Z0) : 0 < cost z := by unfold cost; split <;> omega

/-- Match every primitive donor prefix with a recipient prefix at least as long. -/
theorem coupled (k : Nat) : ∃ n z, k≤n ∧ run0 donor k ⟨0,[],[]⟩ = some z ∧ run0 table n ⟨0,[],[]⟩ = some z ∧ Good z := by
  induction k with
  | zero => exact ⟨0,⟨0,[],[]⟩,by omega,rfl,rfl,by unfold Good; decide⟩
  | succ k ih =>
    obtain ⟨n,z,hn,hd,hr,hg⟩ := ih
    obtain ⟨m,w,hm,hw,_⟩ := LE22934.unbounded (k+1)
    have he : m = k+1+(m-(k+1)) := by omega
    rw [he,run0_add] at hw
    cases hs : run0 donor (k+1) ⟨0,[],[]⟩ with
    | none => simp [hs] at hw
    | some v =>
      have hstep : run0 donor 1 z = some v := by
        rw [show k+1=k+1 by rfl,run0_add,hd] at hs
        exact hs
      exact ⟨n+cost z,v,by have := cost_pos z; omega,rfl,join0 hr (transfer z v hg hstep),goodStep z v hstep⟩

theorem unbounded (k : Nat) : ∃ n z, k≤n ∧ run0 table n ⟨0,[],[]⟩ = some z := by
  obtain ⟨n,z,hn,_,hr,_⟩ := coupled k
  exact ⟨n,z,hn,hr⟩

theorem live_all : Live table := by
  apply live_of_long
  exact unbounded

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := live_never table live_all m hm

#print axioms goodStep
#print axioms transfer
#print axioms unbounded
#print axioms never
end BB6.Agent11Raw56.LE22923
