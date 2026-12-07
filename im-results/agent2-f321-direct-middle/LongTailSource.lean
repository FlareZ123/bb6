import GeneralTailSource
import LongTailCandidates
import LeadingFarPartition
import AlternatingPhaseRoot
import OneTailRoot
import Lean.Elab.Tactic.Omega

set_option maxHeartbeats 150000
namespace BB6.Agent2F321AlternatingBudget
open BB6.Agent2F321Monotone
open BB6.Agent2F321DirectMiddleEntry

/-- Long-region enumeration requires only logarithmically bounded
quotient and remainder labels, not a scan of all Far lengths. -/
theorem source_long_tail_candidates {k A c T e h r b j : Nat}
    (ht : Target k T) (hs : SourceHFHM A c T e h r b) (hb : 2≤b)
    (hj : k+1≤2^j)
    (hbig : tailCut b ((24*k+21)/(b+2*r)) j+
      tailExp b ((24*k+21)/(b+2*r))+2≤b+2*r) :
    let m := 24*k+21
    let q := b+2*r
    b≤j+8 ∧
      ((∃ t s, 0<t ∧ t<j+8 ∧ s<j+8 ∧ m=q*t+s) ∨
       (∃ t δ, t<j+11 ∧ 0<δ ∧ δ≤3 ∧ m+δ=q*(t+1))) := by
  obtain ⟨C,hC,hbM,hrM,hm⟩ := source_tail_congruence ht hs hj
  exact long_tail_candidates hb hs.2.2.1 hbM hrM hC hj hbig hm

/-- The authentic odd-tail branch is a one-Far problem, with no
remaining unbounded Far-length search. -/
theorem odd_tail_single_far {k A c T e h r b : Nat}
    (ht : Target k T) (hs : SourceHFHM A c T e h r b)
    (hr : ShiftRoot A c) (hb : b%2=1) :
    c=1 ∧ h=M k ∧ r=1 := by
  have hp := source_leading_far_partition ht hs
  by_cases h1 : b=1
  · subst b
    obtain ⟨hc,hh,_,_⟩ := one_tail_root ht hs hr
    exact ⟨hc,hh,hp.1 ⟨hc,hh⟩⟩
  · have h3 : 3≤b := by omega
    rcases long_tail_root ht hs hr h3 with ⟨hc,hh,_,_⟩|⟨hc,hh,hpar,_⟩|⟨hc,hh,hpar,_⟩
    · exact ⟨hc,hh,hp.1 ⟨hc,hh⟩⟩
    · omega
    · omega

/-- With one trailing High, every authentic feeder has both inner
lengths exactly one, and k is confined to one residue mod four. -/
theorem one_tail_single_far {k A c T e h r : Nat}
    (ht : Target k T) (hs : SourceHFHM A c T e h r 1)
    (hr : ShiftRoot A c) :
    c=1 ∧ h=M k ∧ r=1 ∧ k%4=3 := by
  obtain ⟨hc,hh,hA8,hmod⟩ := one_tail_root ht hs hr
  have hr1 := (source_leading_far_partition ht hs).1 ⟨hc,hh⟩
  exact ⟨hc,hh,hr1,by omega⟩

#print axioms source_long_tail_candidates
#print axioms odd_tail_single_far
#print axioms one_tail_single_far
end BB6.Agent2F321AlternatingBudget
