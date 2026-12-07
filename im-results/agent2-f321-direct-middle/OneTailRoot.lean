import AlternatingRoot
import OneTailArithmetic
import Lean.Elab.Tactic.Omega

set_option maxHeartbeats 0
namespace BB6.Agent2F321AlternatingBudget
open BB6.Agent2F321Monotone
open BB6.Agent2F321DirectMiddleEntry

/-- All-k, all-r necessary restriction for authentic alternating feeders
with a single trailing High. Three quarters of Far lengths are excluded,
and both other leading labels are excluded entirely. -/
theorem one_tail_root {k A c T e h r : Nat}
    (ht : Target k T) (hs : SourceHFHM A c T e h r 1)
    (hr : ShiftRoot A c) :
    c=1 ∧ h=M k ∧ A%8=0 ∧ r%4=(k+2)%4 := by
  obtain ⟨_,hfloor,_⟩ := anchor_low ht hs
  have hm : 4≤M k := by unfold M; omega
  have hp : 16≤2^M k := Nat.pow_le_pow_right (by decide : 0<2) hm
  have hlarge : 8<A := by omega
  have hc := hs.1
  have hAe : A%2=0 := by
    rcases root_small_parity hr.2 hc with hseed | hpar
    · omega
    · obtain ⟨hpar,_⟩ := hpar
      have hh := hr.1
      omega
  obtain ⟨a0,d0,a1,d1,a,d,hH,hF,hB,hl,hh',hT',hp'⟩ := hs.2.2.2.2.2
  obtain ⟨_,_,hshape,_⟩ :=
    source_alternating_budget ht hc hs.2.2.1 (by decide : 0<1) hH hF hB hT' hl hh'
      (j:=k+1) (by have hp := Nat.lt_two_pow_self (n:=k+1); omega)
  have he := one_tail_mod8 ht hs
  have hm2 : M k%2=1 := by unfold M; omega
  have hlabel : c=1 ∧ h=M k := by
    rcases hshape with ⟨hc,hh|hh⟩ | ⟨hc,hh⟩ <;> omega
  obtain ⟨rfl,rfl⟩ := hlabel
  have hmod3 := one_tail_mod3 ht hs
  have hshape := root_one_shape hr.2 rfl (by omega)
  have hA8 : A%8=0 := by
    rcases hshape with hz | h2
    · omega
    · have heq := root_equal_only_mod12 hr hlarge (by omega)
      omega
  refine ⟨rfl,rfl,hA8,?_⟩
  unfold M at he
  omega

#print axioms one_tail_root
end BB6.Agent2F321AlternatingBudget
