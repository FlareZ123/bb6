import F1CounterFamily
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent50F344F1.CompressedFamily
open BB6Coverage BB6Coverage.Agent31Pump
abbrev old (code : Nat) := CounterFamily.table code
def table (code : Nat) : PartialMachine := FAR.fromCodes [7,9,0,24,14,15,18,3,23,16,9,code]
variable {code : Nat}
def Alive (p : PartialMachine) (s : Z0) : Prop := ∀ n, ∃ c, run0 p n s = some c

theorem after {p : PartialMachine} {s c : Z0} {k : Nat} (h : Alive p s) (hr : run0 p k s = some c) : Alive p c := by
 intro n
 obtain ⟨d,hd⟩ := h (k+n)
 rw [run0_add,hr] at hd
 exact ⟨d,hd⟩

theorem blank_alive (entry : ∃ t g R, CounterFamily.Digits R ∧ run0 (old code) t ⟨0,[],[]⟩ = some (CounterFamily.seed g R)) : Alive (old code) ⟨0,[],[]⟩ := by
 intro n
 obtain ⟨t,g,R,ht,_,hr⟩ := CounterFamily.live entry n
 rw [show t=n+(t-n) by omega,run0_add] at hr
 cases h : run0 (old code) n ⟨0,[],[]⟩ with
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
theorem block (hc : code = 8 ∨ code = 16 ∨ code = 18 ∨ code = 19) (s : Z0) (hq : s.q ≠ 5) (h : Alive (old code) s) :
 ∃ a b c, 0<a ∧ 0<b ∧ run0 (old code) a s = some c ∧ run0 (table code) b s = some c ∧ c.q ≠ 5 := by
 rcases hc with rfl|rfl|rfl|rfl <;> rcases s with ⟨q,L,R⟩
 all_goals
   change q ≠ 5 at hq
   have hcases : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 := by omega
   rcases hcases with rfl|rfl|rfl|rfl|rfl
 all_goals (cases L with
 | nil => cases R with
   | nil => block_leaf
   | cons y ys => cases y <;> block_leaf
 | cons x xs => cases x <;> (cases R with
   | nil => block_leaf
   | cons y ys => cases y <;> block_leaf))

theorem long (hc : code = 8 ∨ code = 16 ∨ code = 18 ∨ code = 19) (n : Nat) (s : Z0) (hq : s.q ≠ 5) (h : Alive (old code) s) :
 ∃ k c, n≤k ∧ run0 (table code) k s = some c := by
 induction n generalizing s with
 | zero => exact ⟨0,s,by decide,rfl⟩
 | succ n ih =>
   obtain ⟨a,b,c,ha,hb,hr,hs,hc⟩ := block hc s hq h
   obtain ⟨k,d,hk,hd⟩ := ih c hc (after h hr)
   exact ⟨b+k,d,by omega,join0 hs hd⟩

theorem never (hc : code = 8 ∨ code = 16 ∨ code = 18 ∨ code = 19) (entry : ∃ t g R, CounterFamily.Digits R ∧ run0 (old code) t ⟨0,[],[]⟩ = some (CounterFamily.seed g R)) (m : Machine) (hm : compatible (table code) m) : NeverHalts m := by
 intro n
 obtain ⟨t,R,ht,hr⟩ := long hc n ⟨0,[],[]⟩ (by decide) (blank_alive entry)
 have hz : (BB6Coverage.Agent50Zipper.zrun (table code) t start).map project = some R :=
   (run_project (table code) t start).trans hr
 cases h : BB6Coverage.Agent50Zipper.zrun (table code) t start with
 | none => simp [h] at hz
 | some a =>
   have H := BB6Coverage.Agent50Zipper.zrun_sound (table code) m hm t start a h
   rw [start_embed] at H
   rw [show t=n+(t-n) by omega,run_append] at H
   cases he : run m n blank with
   | none => simp [he] at H
   | some c => rfl
theorem never8 (m : Machine) (hm : compatible (table 8) m) : NeverHalts m := never (by decide) CounterFamily.entry8 m hm
theorem never16 (m : Machine) (hm : compatible (table 16) m) : NeverHalts m := never (by decide) CounterFamily.entry16 m hm
theorem never18 (m : Machine) (hm : compatible (table 18) m) : NeverHalts m := never (by decide) CounterFamily.entry18 m hm
theorem never19 (m : Machine) (hm : compatible (table 19) m) : NeverHalts m := never (by decide) CounterFamily.entry19 m hm
#print axioms never
#print axioms never19
end BB6.Agent50F344F1.CompressedFamily
