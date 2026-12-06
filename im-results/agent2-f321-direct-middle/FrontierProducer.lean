import MiddleVirtual
import Lean.Elab.Tactic.Omega

set_option maxHeartbeats 0
namespace BB6.Agent2F321DirectMiddleVirtual
open BB6.Agent2F321DirectMiddle
open BB6.Agent2F321DirectMiddleDanger
open BB6.Agent2F321DirectMiddleFrontier
open BB6.Agent2F321DirectMiddleCompressed
open BB6.Agent2F321DirectMiddleEntry
open BB6.Agent31F321Density

private theorem target_floor {k T : Nat} (hd : Danger k T) :
    2^(24*k+23)≤T := by
  have hl : 168*k+176≤2^(24*k+23) := by
    clear hd
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show 24*(k+1)+23=(24*k+23)+24 by omega,Nat.pow_add,
        show (2:Nat)^24=16777216 by decide]
      omega
  unfold Danger initialLow initialHigh scaleExp at hd
  rw [show 24*k+21+6=(24*k+23)+4 by omega,Nat.pow_add,
    show (2:Nat)^4=16 by decide] at hd
  omega

/-- Exact budget from the logarithmic frontier: one can use weight
    24k+17-2D, not merely the convenient linear lower bound 22k+1. -/
theorem frontier_window_bound {k T e A n : Nat} {s : Small}
    (hd : Danger k T) (ht : s∈compressed k e) (hr : Rep s A)
    (hn : n+4+2*(horizon k+5)≤24*k+21) :
    n+4≤s.p ∧ 4*2^(n+3)≤A := by
  let D := horizon k+5
  have hb := compressed_bounded hd ht
  have hp := hb.2.2.2.1
  unfold scaleExp at hp
  obtain ⟨w,hw⟩ := (compressed_iff hd).mp ⟨s,ht,hr,rfl⟩
  have hlen := danger_log_bound hd hw
  have hT := Nat.le_trans (Back_quarter hw)
    (Nat.mul_le_mul_right A (Nat.pow_le_pow_right (by decide : 0<4) hlen))
  have hpow : 2^(n+5)*4^D≤2^(24*k+23) := by
    rw [show (4:Nat)=2^2 by decide,←Nat.pow_mul,←Nat.pow_add]
    apply Nat.pow_le_pow_right (by decide : 0<2)
    dsimp [D]
    omega
  have hcap : 2^(n+5)*4^D≤A*4^D := by
    rw [Nat.mul_comm A]
    exact Nat.le_trans hpow (Nat.le_trans (target_floor hd) hT)
  have hA := Nat.le_of_mul_le_mul_right hcap (Nat.pow_pos (by decide : 0<4))
  refine ⟨by omega,?_⟩
  rw [show n+5=(n+3)+2 by omega,Nat.pow_add,show (2:Nat)^2=4 by decide] at hA
  simpa [Nat.mul_comm] using hA

private theorem low_divisibility {s : Small} {A : Nat} (hr : Rep s A)
    (hp : 2≤s.p) : (A%4=0 → s.low%4=0) ∧ (A%2=0 → s.low%2=0) := by
  have hQ : 2^s.p*s.q=4*(2^(s.p-2)*s.q) := by
    have hh : 2^s.p=2^(s.p-2)*4 := by
      calc
        2^s.p=2^((s.p-2)+2) := by congr 1 <;> omega
        _=_ := by rw [Nat.pow_add,show (2:Nat)^2=4 by decide]
    rw [hh]
    ac_rfl
  unfold Rep at hr
  rw [hQ] at hr
  omega

def rejectPoint (n x y : Nat) : Bool := safe n ⟨1,x,0,y,0⟩

theorem rejectPoint_sound {n x y : Nat} (hs : rejectPoint n x y=true) :
    ¬ accepts n x y := by
  have h := safe_sound hs 0 (by decide : 0<(1:Nat))
  simpa [xAt,yAt] using h

/-- Far and Equal are tested only when their low congruences permit them. -/
def rejectFERecord (n : Nat) (s : Small) : Bool :=
  (if s.low%4=0 then rejectPoint n (s.low/4) (3*(s.low/4)+7*(3-s.phase)) else true) &&
  (if s.phase=1 ∧ s.low%2=0 then rejectPoint n (s.low/2+7) (s.low/2) else true)

def rejectFE (k e n : Nat) : Bool := (compressed k e).all (rejectFERecord n)

theorem record_middle_after_reject {k T e A n : Nat} {s : Small}
    (hd : Danger k T) (ht : s∈compressed k e) (hr : Rep s A)
    (hn : n+4+2*(horizon k+5)≤24*k+21) (hc : Phase s.phase)
    (hroot : ShiftRoot A s.phase) (hs : rejectFERecord n s=true) :
    ∃ a d, Root a d ∧ A=4*(a+2) ∧ a<d ∧ d<3*a+1 ∧ (d-a)%2=2-s.phase ∧
      accepts n (s.low/4) (2^(n+2)-7*(d+3)%2^(n+2)) := by
  obtain ⟨hp,hA⟩ := frontier_window_bound hd ht hr hn
  have hpos : 8≤2^(n+3) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 3≤n+3)
  have hlarge : 1<A-2 := by omega
  obtain ⟨h4,h2⟩ := low_divisibility hr (by omega)
  simp only [rejectFERecord,Bool.and_eq_true] at hs
  rcases small_output_producers hroot.2 hlarge hc with he | hf | hm
  · obtain ⟨a,ha,hout,hc'⟩ := he
    have hg : A=2*a+6 := by omega
    have hyes : s.phase=1 ∧ s.low%2=0 := ⟨hc',h2 (by omega)⟩
    have hs' := hs.2
    rw [if_pos hyes] at hs'
    exact False.elim (rejectPoint_sound hs' (equal_window hr hg ha (by omega) (by omega)))
  · obtain ⟨a,ha,hout⟩ := hf
    have hg : A=4*(a+2) := by omega
    have hs' := hs.1
    rw [if_pos (h4 (by omega))] at hs'
    exact False.elim (rejectPoint_sound hs' (farSmall_window hr hc hg ha hp (by omega)))
  · obtain ⟨a,d,ha,hout,had,hd',hpar⟩ := hm
    have hg : A=4*(a+2) := by omega
    exact ⟨a,d,ha,hg,had,hd',hpar,middle_virtual_window hr hg ha hp (by omega) had⟩

private theorem back_phase {w T e A c} (hw : Back w T e A c) (he : Phase e) :
    Phase c := by
  induction hw with
  | nil => exact he
  | cons hm ht ih => exact ih hm.1

/-- Root-facing reduction: after a checked rejection of Far and Equal,
    a reachable dangerous anchor forces an authentic Middle entry on the
    exact logarithmic frontier, with the arbitrary-d virtual restriction.
    No assertion that this remaining quantifier is empty is made. -/
theorem root_requires_middle {k T e n : Nat}
    (hd : Danger k T) (he : Phase e)
    (hn : n+4+2*(horizon k+5)≤24*k+21)
    (hs : rejectFE k e n=true) (hroot : ShiftRoot T e) :
    ∃ s∈compressed k e, ∃ A a d, Rep s A ∧ Entry ShiftRoot A s.phase ∧
      Root a d ∧ A=4*(a+2) ∧ a<d ∧ d<3*a+1 ∧ (d-a)%2=2-s.phase ∧
      accepts n (s.low/4) (2^(n+2)-7*(d+3)%2^(n+2)) := by
  obtain ⟨A,c,hm,hentry⟩ := (danger_root_iff hd).mp hroot
  obtain ⟨w,hw⟩ := (dangerFrontier_iff hd).mp hm
  have hc := back_phase hw he
  obtain ⟨s,ht,hr,hphase⟩ := (compressed_iff hd).mpr ⟨w,hw⟩
  rw [←hphase] at hc hentry
  have hs' := List.all_eq_true.mp hs s ht
  obtain ⟨a,d,ha,hA,had,hd',hp,hv⟩ :=
    record_middle_after_reject hd ht hr hn hc hentry.1 hs'
  exact ⟨s,ht,A,a,d,hr,hentry,ha,hA,had,hd',hp,hv⟩

#print axioms frontier_window_bound
#print axioms root_requires_middle
end BB6.Agent2F321DirectMiddleVirtual
