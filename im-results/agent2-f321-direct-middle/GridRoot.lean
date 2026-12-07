import GridPrefixSource
import RootValuationWindows
namespace BB6.Agent2F321WordAffine
open BB6.Agent31F321Density
open BB6.Agent31F321ArbitraryFar
open BB6.Agent2F321DirectMiddleEntry
open BB6.Agent2F321Monotone
open BB6.Agent2F321AlternatingBudget

/-- An authentic small anchor has one of three types: tiny exceptional
one, phase-one divisible by eight, or an exact valuation cylinder.
The phase-one Equal cylinder has offset two. -/
theorem root_grid_cases {r c : Nat} (hr : Root r c) (hc : c=1∨c=2) :
    (c=1 ∧ r+2≤8) ∨
    (c=1 ∧ (r+2)%8=0) ∨
    (c=1 ∧ ∃ v, 3≤v ∧ v%2=1 ∧ (r+2)%2^(v+1)=2^v+2) ∨
    (c=2 ∧ ∃ v, 2≤v ∧ v%2=0 ∧ (r+2)%2^(v+1)=2^v) := by
  have hs : ShiftRoot (r+2) c := ⟨by omega,by simpa using hr⟩
  rcases hc with rfl|rfl
  · by_cases hsmall : r+2≤8
    · exact Or.inl ⟨rfl,hsmall⟩
    · rcases root_one_shape hr rfl (by omega) with h8|h4
      · exact Or.inr (Or.inl ⟨rfl,h8⟩)
      · obtain ⟨v,hv,hvodd,he⟩ := root_equal_valuation hs (by omega) h4
        have hmod := exactTwo_mod he
        have hpow : 8≤2^v := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) hv
        have he' : (r+2)%2^(v+1)=2^v+2 := by
          have hr' : r+2=(r+2-2)+2 := by omega
          rw [hr',Nat.add_mod,hmod]
          rw [Nat.pow_succ]
          have h2 : (2:Nat)%(2^v*2)=2 := Nat.mod_eq_of_lt (by omega)
          rw [h2]
          exact Nat.mod_eq_of_lt (by omega)
        exact Or.inr (Or.inr (Or.inl ⟨rfl,v,hv,hvodd,he'⟩))
  · obtain ⟨v,hv,hve,he⟩ := root_two_valuation hs
    exact Or.inr (Or.inr (Or.inr ⟨rfl,v,hv,hve,exactTwo_mod he⟩))

theorem source_root_grid_roster {k r c A D R : Nat}
    (hr : Root r c) (hc : c=1∨c=2) (hs : SourceInterior r c A D)
    (hf : CounterMove A D R 1) (hne : A≠D)
    (hd : 7*R+168*k+190=2^(24*k+27)) :
    (c=1 ∧ r+2≤8) ∨
    (c=1 ∧ (r:Int)+2∈gridAnchorRoster k 1 3 0) ∨
    (c=1 ∧ ∃ v, 3≤v ∧ v%2=1 ∧ v≤24*k+24 ∧
       (r:Int)+2∈gridAnchorRoster k 1 (v+1) ((2:Int)^v+2)) ∨
    (c=2 ∧ ∃ v, 2≤v ∧ v%2=0 ∧ v≤24*k+24 ∧
       (r:Int)+2∈gridAnchorRoster k 2 (v+1) ((2:Int)^v)) := by
  have boundary {R' C' : Nat} (hm : CounterMove A D R' C') (hc' : C'=1) :
      R'=4*A+6 ∧ D≤3*A+1 := by cases hm <;> omega
  have hb := boundary hf rfl
  rw [show 24*k+27=(24*k+21)+6 by omega,Nat.pow_add,
      show (2:Nat)^6=64 by decide,Nat.mul_comm] at hd
  have hcap : 7*(A+D+5)<64*2^(24*k+21) := by omega
  obtain ⟨w,hw⟩ := source_guarded hs
  have hmon := guarded_rank hw
  have hvbound (v : Nat) (hv : 2^v≤r+2) : v≤24*k+24 := by
    by_cases h : v≤24*k+24
    · exact h
    · have hp := Nat.pow_le_pow_right (by decide : 0<2) (show 24*k+25≤v by omega)
      rw [show 24*k+25=(24*k+21)+4 by omega,Nat.pow_add,show (2:Nat)^4=16 by decide] at hp
      omega
  have ht : 7*A+42*k+58=16*2^(24*k+21) := by omega
  rcases root_grid_cases hr hc with hsmall | hdiv | hequal | htwo
  · exact Or.inl hsmall
  · obtain ⟨rfl,hmod⟩ := hdiv
    refine Or.inr (Or.inl ⟨rfl,source_guarded_grid_roster hc hw ht hcap ?_⟩)
    exact_mod_cast hmod
  · obtain ⟨rfl,v,hv,hodd,hmod⟩ := hequal
    have hle : 2^v≤r+2 := by
      have hh := Nat.mod_le (r+2) (2^(v+1))
      omega
    refine Or.inr (Or.inr (Or.inl ⟨rfl,v,hv,hodd,hvbound v hle,
      source_guarded_grid_roster hc hw ht hcap ?_⟩))
    have hh : ((r:Int)+2)%(2:Int)^(v+1)=(2:Int)^v+2 := by exact_mod_cast hmod
    rw [hh]
    have hpow : (8:Int)≤2^v := by exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) hv)
    rw [Int.pow_succ]
    symm
    exact Int.emod_eq_of_lt (by omega) (by omega)
  · obtain ⟨rfl,v,hv,heven,hmod⟩ := htwo
    have hle : 2^v≤r+2 := by
      have hh := Nat.mod_le (r+2) (2^(v+1))
      omega
    refine Or.inr (Or.inr (Or.inr ⟨rfl,v,hv,heven,hvbound v hle,
      source_guarded_grid_roster hc hw ht hcap ?_⟩))
    have hh : ((r:Int)+2)%(2:Int)^(v+1)=(2:Int)^v := by exact_mod_cast hmod
    rw [hh]
    have hpow : (0:Int)<2^v := Int.pow_pos (by decide)
    rw [Int.pow_succ]
    symm
    exact Int.emod_eq_of_lt (by omega) (by omega)

#print axioms root_grid_cases
#print axioms source_root_grid_roster
end BB6.Agent2F321WordAffine
