import OneFarTailFeeder
import Lean.Elab.Tactic.Omega

/-! Exact factorization of source runs at every small-second boundary.
The history separation and feeder theorems apply to these complete epochs. -/
namespace BB6.Agent31F321ResetHistory
open BB6.Agent31F321Density
open BB6.Agent2F321AnchorChart

inductive InteriorRun : List Letter → Nat → Nat → Nat → Nat → Prop where
  | nil (a d : Nat) : InteriorRun [] a d a d
  | high {w a d A D} (hg : d+2≤a)
      (ht : InteriorRun w (a-d-2) (2*d+3) A D) : InteriorRun (.high::w) a d A D
  | far {w a d A D} (hg : 3*a+1≤d) (hl : 3≤d-3*a)
      (ht : InteriorRun w (4*a+6) (d-3*a) A D) : InteriorRun (.far::w) a d A D

theorem interior_run {w a d A D} (h : InteriorRun w a d A D) : Run w a d A D := by
  induction h with
  | nil => exact Run.nil _ _
  | high hg ht ih => exact Run.high hg ih
  | far hg hl ht ih => exact Run.far (by omega) hg ih

def CompleteEpoch (z : EpochCode) (r c R : Nat) : Prop :=
  ∃ a d, InteriorRun z.1 r c a d ∧ Reset z.2 a d R

inductive CompleteHistory : List EpochCode → Nat → Nat → Nat → Nat → Prop where
  | nil (r c : Nat) : CompleteHistory [] r c r c
  | cons {z zs r c R S C} : CompleteEpoch z r c R →
      CompleteHistory zs R z.2.second S C → CompleteHistory (z::zs) r c S C

def historyLength : List EpochCode → Nat
  | [] => 0
  | z::zs => z.1.length+1+historyLength zs

theorem complete_history_forget {zs r c R C} (h : CompleteHistory zs r c R C) : History zs r c R C := by
  induction h with
  | nil => exact History.nil _ _
  | cons he ht ih =>
    obtain ⟨a,d,hw,hr⟩ := he
    exact History.cons ⟨a,d,interior_run hw,hr⟩ ih

theorem source_append {n m a d A D B C}
    (h : SourceRun n a d A D) (ht : SourceRun m A D B C) : SourceRun (n+m) a d B C := by
  induction h with
  | nil => simpa using ht
  | cons hm hs ih =>
    have hh := SourceRun.cons hm (ih ht)
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh

theorem history_source {zs r c R C} (h : History zs r c R C) :
    SourceRun (historyLength zs) r c R C := by
  induction h with
  | nil => exact SourceRun.nil _ _
  | @cons z zs r c R S C he ht ih =>
    obtain ⟨a,d,hw,hr⟩ := he
    have hm := SourceRun.cons (reset_source hr) ih
    have hh := source_append (run_source hw) hm
    simpa [historyLength,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh

theorem source_step_decompose {a d A D} (h : CounterMove a d A D) :
    (∃ k, Reset k a d A ∧ D=k.second) ∨
    (∃ l, InteriorRun [l] a d A D ∧ 3≤D) := by
  cases h with
  | high d hg => exact Or.inr ⟨.high,InteriorRun.high hg (InteriorRun.nil _ _),by omega⟩
  | equal => exact Or.inl ⟨.equal,⟨rfl,rfl⟩,rfl⟩
  | middleOdd d h1 h2 hp => exact Or.inl ⟨.middleOdd,⟨h1,h2,hp,rfl⟩,rfl⟩
  | middleEven d h1 h2 hp => exact Or.inl ⟨.middleEven,⟨h1,h2,hp,rfl⟩,rfl⟩
  | far d h1 h2 =>
    by_cases hh : 3≤d-3*a
    · exact Or.inr ⟨.far,InteriorRun.far h2 hh (InteriorRun.nil _ _),hh⟩
    · by_cases h1' : d-3*a=1
      · exact Or.inl ⟨.farOne,⟨by omega,rfl⟩,h1'⟩
      · exact Or.inl ⟨.farTwo,⟨by omega,rfl⟩,by change d-3*a=2; omega⟩

theorem interior_prepend {l w a d A D B C}
    (h : InteriorRun [l] a d A D) (ht : InteriorRun w A D B C) :
    InteriorRun (l::w) a d B C := by
  cases h with
  | high hg hs => cases hs; exact InteriorRun.high hg ht
  | far hg hl hs => cases hs; exact InteriorRun.far hg hl ht

/-- A finite source trajectory ending at a small second coordinate splits
exactly at every such boundary. It preserves step count and forbids hidden
small boundaries inside any epoch. No assumption on the starting state. -/
theorem source_complete_history {n a d A D} (h : SourceRun n a d A D)
    (hd : D=1∨D=2) : ∃ zs, historyLength zs=n ∧ CompleteHistory zs a d A D := by
  induction h with
  | nil a d => exact ⟨[],rfl,CompleteHistory.nil _ _⟩
  | @cons n a d A D B C hm ht ih =>
    obtain ⟨zs,hL,hist⟩ := ih hd
    rcases source_step_decompose hm with ⟨k,hr,hD⟩ | ⟨l,hw,hD⟩
    · subst D
      refine ⟨([],k)::zs,?_,CompleteHistory.cons ⟨a,d,InteriorRun.nil _ _,hr⟩ hist⟩
      simp [historyLength,hL,Nat.add_comm]
    · cases hist with
      | nil => omega
      | @cons z zs A D R B C he ht =>
        obtain ⟨a',d',hw',hr⟩ := he
        refine ⟨(l::z.1,z.2)::zs,?_,CompleteHistory.cons ⟨a',d',interior_prepend hw hw',hr⟩ ht⟩
        simp [historyLength] at hL ⊢
        omega

theorem source_history_iff {n a d A D} (hd : D=1∨D=2) :
    SourceRun n a d A D ↔ ∃ zs, historyLength zs=n ∧ CompleteHistory zs a d A D := by
  constructor
  · exact fun h => source_complete_history h hd
  · rintro ⟨zs,hl,h⟩
    rw [←hl]
    exact history_source (complete_history_forget h)

#print axioms source_history_iff
#print axioms complete_history_forget
end BB6.Agent31F321ResetHistory
