import F126DangerousBarrier

namespace BB6.Agent26F126DangerousUpstream
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent26F126GapDrain
open BB6.Agent26F126LeftPass BB6.Agent26F126RunModel
open BB6.Agent26F126HeadArithmetic BB6.Agent26F126RunOrbit
open BB6.Agent26F126Normalized BB6.Agent26F126FreshBlocks BB6Coverage.Agent50Zipper
open BB6.Agent26F126DangerousBarrier

/-- A3 followed by F3 and a fresh F1 hit: exact upstream barrier family.
The first two runs are even, and the endangered run starts at length six. -/
theorem emit_even (u q k g z : Nat) (rs : Runs)
    (hu : 12≤u) (he : u%2=0) (hk : 3≤k) :
    next ⟨u,false,(3,4*(q+1))::(3,2*k)::(1,6)::(g+1,z)::rs⟩ =
      some (danger (3*(u/2)) 3 q (2*(k+3)) 5 ((g+1,z)::rs)) := by
  have hp : (4*(q+1)-2)%2=0 := by omega
  have hb : 2*((4*(q+1)-2)/2)+2=4*(q+1) := by omega
  have hp' : (2*k-2)%2=0 := by omega
  have ha : 2*((2*k-2)/2)+4=2*k+2 := by omega
  simp [next,ordinary,danger,proper,scan,pick,need,Gap.base,Gap.extra,right,
    hu,he,hp,hb,hp',ha,show 0<4*(q+1) by omega,show 2≤4*(q+1) by omega,
    show 2≤2*k by omega,show 4*(q+1)≠2 by omega,
    show 4*(q+1)-2=4*q+2 by omega,
    show 2*u-5≠2 by omega,show 2*u-5-2=2*u-7 by omega,
    show 2*k+2+3+1=2*(k+3) by omega]

/-- A3 followed by A1 is a second, genuinely different predecessor:
both crossed runs are odd, but the same even barrier is emitted. -/
theorem emit_odd (u q k g z : Nat) (rs : Runs)
    (hu : 12≤u) (he : u%2=0) (hk : 3≤k) :
    next ⟨u,false,(3,4*q+5)::(1,2*k+1)::(1,6)::(g+1,z)::rs⟩ =
      some (danger (3*(u/2)) 3 q (2*(k+3)) 5 ((g+1,z)::rs)) := by
  have hp : (4*q+5-2)%2=1 := by omega
  have hb : 2*((4*q+5-2)/2)+2=4*(q+1) := by omega
  have hp' : (2*k+1-3)%2=0 := by omega
  have ha : 2*((2*k+1-3)/2)+4=2*k+2 := by omega
  simp [next,ordinary,danger,proper,scan,pick,need,Gap.base,Gap.extra,right,
    hu,he,hp,hb,hp',ha,show 0<4*q+5 by omega,show 2≤4*q+5 by omega,
    show 3≤2*k+1 by omega,show 4*(q+1)≠2 by omega,
    show 4*(q+1)-2=4*q+2 by omega,
    show 2*u-5≠2 by omega,show 2*u-5-2=2*u-7 by omega,
    show 2*k+2+3+1=2*(k+3) by omega]

def criticalHead (q d : Nat) : Nat := 2^(q+2)*(2*d+1)

theorem critical_even (q d : Nat) : criticalHead q d%2=0 := by
  unfold criticalHead
  rw [show 2^(q+2)*(2*d+1)=2*(2^(q+1)*(2*d+1)) by rw [Nat.pow_succ]; ac_rfl]
  omega

theorem critical_reset (q d : Nat) :
    3*(criticalHead q d/2)=2^(q+1)*(2*(3*d+1)+1) := by
  unfold criticalHead
  rw [show 2^(q+2)*(2*d+1)=2*(2^(q+1)*(2*d+1)) by rw [Nat.pow_succ]; ac_rfl]
  rw [show 2*(2^(q+1)*(2*d+1))/2=2^(q+1)*(2*d+1) by omega]
  rw [show 2*(3*d+1)+1=3*(2*d+1) by omega]
  ac_rfl

/-- One compact transition into the critical barrier suffices for a
finite undefined transition in the original source table. -/
theorem critical_predecessor_halts (w : Word) (q d k g z : Nat) (rs : Runs)
    (hd : 2≤d) (hk : 3≤k)
    (hn : next w=some (danger (3*(criticalHead q d/2)) 3 q (2*(k+3)) 5 ((g+1,z)::rs))) :
    ∃ t, run0 p t (rightBlank (render w))=none := by
  rw [critical_reset] at hn
  obtain ⟨s,_,hs⟩ := normalized_sound (next_sound _ _ hn).toNormalized
  obtain ⟨t,ht⟩ := dangerous_barrier_halts q (3*d+1) 3 (k+3) g z rs (by omega) (by decide) (by omega)
  refine ⟨s+t,?_⟩
  rw [run0_add,hs]
  exact ht

/-- The arithmetic obstruction begins at a completely fresh target,
before any shortening. Exact valuation q+2 of the authentic coordinate
is sufficient; no independent reset-bit assumption is made. -/
theorem even_upstream_halts (q d k g z : Nat) (rs : Runs)
    (hd : 2≤d) (hk : 3≤k) (hu : 12≤criticalHead q d) :
    ∃ t, run0 p t (rightBlank (render
      ⟨criticalHead q d,false,(3,4*(q+1))::(3,2*k)::(1,6)::(g+1,z)::rs⟩))=none := by
  exact critical_predecessor_halts _ q d k g z rs hd hk
    (emit_even _ q k g z rs hu (critical_even q d) hk)

theorem odd_upstream_halts (q d k g z : Nat) (rs : Runs)
    (hd : 2≤d) (hk : 3≤k) (hu : 12≤criticalHead q d) :
    ∃ t, run0 p t (rightBlank (render
      ⟨criticalHead q d,false,(3,4*q+5)::(1,2*k+1)::(1,6)::(g+1,z)::rs⟩))=none := by
  exact critical_predecessor_halts _ q d k g z rs hd hk
    (emit_odd _ q k g z rs hu (critical_even q d) hk)

#print axioms emit_even
#print axioms emit_odd
#print axioms critical_even
#print axioms critical_reset
#print axioms critical_predecessor_halts
#print axioms even_upstream_halts
#print axioms odd_upstream_halts
end BB6.Agent26F126DangerousUpstream
