import F1ZeroLC785
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent50F344F1.ZeroLC781
open BB6Coverage BB6Coverage.Agent31Pump
abbrev old := ZeroLC785.table
def table : PartialMachine := FAR.fromCodes [7,9,0,24,14,15,18,3,23,16,9,8]
def Alive (p : PartialMachine) (s : Z0) : Prop := ∀ n, ∃ c, run0 p n s = some c

theorem after {p : PartialMachine} {s c : Z0} {k : Nat} (h : Alive p s) (hr : run0 p k s = some c) : Alive p c := by
 intro n
 obtain ⟨d,hd⟩ := h (k+n)
 rw [run0_add,hr] at hd
 exact ⟨d,hd⟩

theorem blank_alive : Alive old ⟨0,[],[]⟩ := by
 intro n
 obtain ⟨t,g,R,ht,_,hr⟩ := ZeroLC785.live n
 rw [show t=n+(t-n) by omega,run0_add] at hr
 cases h : run0 old n ⟨0,[],[]⟩ with
 | none => simp [h] at hr
 | some c => exact ⟨c,rfl⟩

macro "block_state" : tactic => `(tactic|
 first
 | (change (0 : Fin 6) ≠ 5; decide)
 | (change (1 : Fin 6) ≠ 5; decide)
 | (change (2 : Fin 6) ≠ 5; decide)
 | (change (3 : Fin 6) ≠ 5; decide)
 | (change (4 : Fin 6) ≠ 5; decide))
macro "block_leaf" : tactic => `(tactic|
 first
 | (refine ⟨1,1,_,by decide,by decide,rfl,rfl,?_⟩; block_state)
 | (refine ⟨4,2,_,by decide,by decide,rfl,rfl,?_⟩; block_state)
 | (refine ⟨2,2,_,by decide,by decide,rfl,rfl,?_⟩; block_state)
 | (obtain ⟨c,hc⟩ := $(Lean.mkIdent `h) 1; change none = some c at hc; contradiction))

/-- Every positive block of the old run has a positive counterpart. E0→F0
    is compressed by replacing F0,D1,A1 with a single F0 transition. -/
theorem block (s : Z0) (hq : s.q ≠ 5) (h : Alive old s) :
 ∃ a b c, 0<a ∧ 0<b ∧ run0 old a s = some c ∧ run0 table b s = some c ∧ c.q ≠ 5 := by
 rcases s with ⟨q,L,R⟩
 have hcases : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 := by
   change q ≠ 5 at hq
   omega
 rcases hcases with rfl|rfl|rfl|rfl|rfl
 all_goals (cases L with
 | nil => cases R with
   | nil => block_leaf
   | cons y ys => cases y <;> block_leaf
 | cons x xs => cases x <;> (cases R with
   | nil => block_leaf
   | cons y ys => cases y <;> block_leaf))

theorem long (n : Nat) (s : Z0) (hq : s.q ≠ 5) (h : Alive old s) :
 ∃ k c, n≤k ∧ run0 table k s = some c := by
 induction n generalizing s with
 | zero => exact ⟨0,s,by decide,rfl⟩
 | succ n ih =>
   obtain ⟨a,b,c,ha,hb,hr,hs,hc⟩ := block s hq h
   obtain ⟨k,d,hk,hd⟩ := ih c hc (after h hr)
   exact ⟨b+k,d,by omega,join0 hs hd⟩

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
 intro n
 obtain ⟨t,R,ht,hr⟩ := long n ⟨0,[],[]⟩ (by decide) blank_alive
 have hz : (BB6Coverage.Agent50Zipper.zrun table t start).map project = some R :=
   (run_project table t start).trans hr
 cases h : BB6Coverage.Agent50Zipper.zrun table t start with
 | none => simp [h] at hz
 | some a =>
   have H := BB6Coverage.Agent50Zipper.zrun_sound table m hm t start a h
   rw [start_embed] at H
   rw [show t=n+(t-n) by omega,run_append] at H
   cases he : run m n blank with
   | none => simp [he] at H
   | some c => rfl
#print axioms never
end BB6.Agent50F344F1.ZeroLC781
