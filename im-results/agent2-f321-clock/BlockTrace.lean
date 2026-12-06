import FarExitSelector
import AnchorEpoch

namespace BB6.Agent2F321BlockTrace

open BB6.Agent2F321AnchorEpoch
open BB6.Agent2F321Clock

/-- Prepend one H/F source move to a run.  HFRun's constructor appends at the
    right, so this lemma is the useful left-concatenation interface. -/
theorem hfRun_prepend {n a d A D B C : Nat}
    (hm : HFMove a d A D) (h : HFRun n A D B C) :
    HFRun (n+1) a d B C := by
  induction h with
  | nil =>
      exact HFRun.step (HFRun.nil a d) hm
  | @step n x y X Y B C hpre hlast ih =>
      simpa [Nat.add_assoc] using HFRun.step (ih hm) hlast

/-- A homogeneous High block can be prepended to any H/F suffix. -/
theorem HighTrace.prependToHFRun {j n a d t A D B C : Nat}
    (h : HighTrace j a d t A D) (g : HFRun n A D B C) :
    HFRun (j+n) a d B C := by
  induction h generalizing n B C with
  | nil =>
      simpa using g
  | @cons r d j t A D ht ih =>
      have hm : HFMove (r+d+2) d r (2*d+3) := by
        unfold HFMove
        left
        exact ⟨by omega,by omega,rfl⟩
      have hrun := hfRun_prepend hm (ih g)
      have hlen : j+n+1=j+1+n := by omega
      simpa [hlen] using hrun

/-- A homogeneous Far block can be prepended to any H/F suffix. -/
theorem FarTrace.prependToHFRun {j n a d t A D B C : Nat}
    (h : FarTrace j a d t A D) (g : HFRun n A D B C) :
    HFRun (j+n) a d B C := by
  induction h generalizing n B C with
  | nil =>
      simpa using g
  | @cons a d j t A D hguard ht ih =>
      have hm : HFMove a d (4*a+6) (d-3*a) := by
        unfold HFMove
        right
        exact ⟨by omega,hguard,rfl,rfl⟩
      have hrun := hfRun_prepend hm (ih g)
      have hlen : j+(n+1)=j+(1+n) := by omega
      exact hlen ▸ hrun

/-- A block trace is a finite sequence of nonempty homogeneous High or Far
    blocks, retaining both the number of source moves and the exact clock. -/
inductive HFBlockTrace : Nat → Nat → Nat → Nat → Nat → Nat → Prop
  | nil (a d : Nat) : HFBlockTrace 0 0 a d a d
  | high {j n t u a d A D B C : Nat} (hj : 0<j) :
      HighTrace j a d t A D →
      HFBlockTrace n u A D B C →
      HFBlockTrace (j+n) (t+u) a d B C
  | far {j n t u a d A D B C : Nat} (hj : 0<j) :
      FarTrace j a d t A D →
      HFBlockTrace n u A D B C →
      HFBlockTrace (j+n) (t+u) a d B C

/-- Concatenation of weighted block traces. -/
theorem HFBlockTrace.append {n t m u a d A D B C : Nat}
    (h : HFBlockTrace n t a d A D)
    (g : HFBlockTrace m u A D B C) :
    HFBlockTrace (n+m) (t+u) a d B C := by
  induction h generalizing m u B C with
  | nil =>
      simpa using g
  | high hj hb hr ih =>
      simpa [Nat.add_assoc] using HFBlockTrace.high hj hb (ih g)
  | far hj hb hr ih =>
      simpa [Nat.add_assoc] using HFBlockTrace.far hj hb (ih g)

/-- Every H/F suffix has an exact weighted block-trace decomposition. -/
theorem HFRun.toBlockTrace {n a d A D : Nat}
    (h : HFRun n a d A D) :
    ∃ t, HFBlockTrace n t a d A D := by
  induction h with
  | nil a d =>
      exact ⟨0,HFBlockTrace.nil a d⟩
  | @step n a d A D B C hpre hm ih =>
      obtain ⟨t,hblocks⟩ := ih
      unfold HFMove at hm
      rcases hm with hH | hF
      · rcases hH with ⟨hg,rfl,rfl⟩
        have hbase : HighTrace 1 ((A-D-2)+D+2) D
            (highCost D) (A-D-2) (2*D+3) := by
          simpa using HighTrace.cons (HighTrace.nil (A-D-2) (2*D+3))
        have hstart : (A-D-2)+D+2=A := by omega
        have hsingle : HighTrace 1 A D (highCost D) (A-D-2) (2*D+3) := by
          simpa [hstart] using hbase
        have hone : HFBlockTrace 1 (highCost D) A D (A-D-2) (2*D+3) :=
          HFBlockTrace.high (by omega) hsingle (HFBlockTrace.nil _ _)
        have hnew := hblocks.append hone
        exact ⟨t+highCost D,by simpa [Nat.add_assoc] using hnew⟩
      · rcases hF with ⟨hlo,hhi,rfl,rfl⟩
        have hsingle : FarTrace 1 A D (farCost A D) (4*A+6) (D-3*A) := by
          simpa using FarTrace.cons hhi (FarTrace.nil (4*A+6) (D-3*A))
        have hone : HFBlockTrace 1 (farCost A D) A D (4*A+6) (D-3*A) :=
          HFBlockTrace.far (by omega) hsingle (HFBlockTrace.nil _ _)
        have hnew := hblocks.append hone
        exact ⟨t+farCost A D,by simpa [Nat.add_assoc] using hnew⟩

/-- Conversely, each weighted block trace expands to the original H/F run. -/
theorem HFBlockTrace.toHFRun {n t a d A D : Nat}
    (h : HFBlockTrace n t a d A D) : HFRun n a d A D := by
  revert h
  induction n using Nat.strong_induction_on generalizing t a d A D with
  | h n ih =>
      intro h
      cases h with
      | nil a d =>
          exact HFRun.nil a d
      | @high j m t u a d A D B C hj hb hr =>
          have hm : m<j+m := by omega
          exact hb.prependToHFRun (ih m hm hr)
      | @far j m t u a d A D B C hj hb hr =>
          have hm : m<j+m := by omega
          exact hb.prependToHFRun (ih m hm hr)

/-- The block decomposition preserves the exact weighted source Trace. -/
theorem HFBlockTrace.toTrace {n t a d A D : Nat}
    (h : HFBlockTrace n t a d A D) : Trace a d t A D := by
  revert h
  induction n using Nat.strong_induction_on generalizing t a d A D with
  | h n ih =>
      intro h
      cases h with
      | nil a d =>
          exact Trace.nil a d
      | @high j m t u a d A D B C hj hb hr =>
          have hm : m<j+m := by omega
          exact Trace.append hb.trace (ih m hm hr)
      | @far j m t u a d A D B C hj hb hr =>
          have hm : m<j+m := by omega
          exact Trace.append hb.trace (ih m hm hr)

/-- Equivalence between the original H/F suffix relation and its weighted
    homogeneous-block representation. -/
theorem hfRun_iff_blockTrace {n a d A D : Nat} :
    HFRun n a d A D ↔ ∃ t, HFBlockTrace n t a d A D := by
  constructor
  · exact HFRun.toBlockTrace
  · rintro ⟨t,h⟩
    exact HFBlockTrace.toHFRun h

#print axioms hfRun_prepend
#print axioms HighTrace.prependToHFRun
#print axioms FarTrace.prependToHFRun
#print axioms HFBlockTrace.append
#print axioms HFRun.toBlockTrace
#print axioms HFBlockTrace.toHFRun
#print axioms HFBlockTrace.toTrace
#print axioms hfRun_iff_blockTrace

end BB6.Agent2F321BlockTrace
