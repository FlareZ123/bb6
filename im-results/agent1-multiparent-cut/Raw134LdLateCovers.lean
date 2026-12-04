import Raw134LdLateTrace
import SparseBlankDelay
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent1Raw134LdLate
open BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper BB6.Agent13BlankDelay

def padded : Z := ⟨0,0,bits 321 0,bits 64 0⟩
theorem bits_zero_getD (n i : Nat) : (bits n 0).getD i false = false := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      change (bits n 0).getD i false = false
      exact ih i

theorem padded_embed : embed padded = blank := by
  unfold embed padded blank
  congr 1
  funext x
  unfold atCell
  split <;> exact bits_zero_getD _ _

def finalL : List Bool := bits 340 7323384123157405996782931564009892964352129790937095211246999798247627819551317595402575977832175
def finalR : List Bool := bits 38 445
def terminal : Z0 := ⟨2,true::true::true::true::false::true::false::finalL,finalR⟩
theorem final_shape : s132 = ⟨finalL,false::false::true::false::false::true::finalR⟩ := by decide +kernel
theorem entry (a d e f : Move) : run0 (table a d e f) 2 (project padded) = some (cfg s0) := rfl
theorem common_query (a d e f : Move) (b z h : Nat) (kit : Kit (table a d e f) b z h) :
  run0 (table a d e f) (2+ticks ⟨92900,97,6450,6652⟩ b z h+(6+h)) (project padded) = some terminal := by
  have h1 := entry a d e f
  have h2 := chain_sound kit c132
  have h3 := kit.gate finalL finalR
  rw [← final_shape] at h3
  exact join0 (join0 h1 h2) h3

theorem hrest (a d e f : Move) : ∀ s, s ≠ (terminal.q,terminal.l.headD false) →
    ∃ mv, table a d e f s = some (some mv) := by
  rintro ⟨i,b⟩ hs
  have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases hi with h|h|h|h|h|h <;> subst i <;> cases b <;>
    first | exact ⟨_,rfl⟩ | exact False.elim (hs rfl)

/-- Generalized Agent7 last-hole transfer; the explicit zero padding
    is proved to embed to the actual blank initial configuration. -/
theorem reached_raw_padded (p : PartialMachine) (n : Nat) (z : Z0)
    (hr : run0 p n (project padded) = some z) (m : Machine) (hm : compatible p m) :
    ∃ c, run m n blank = some c ∧ readSlot c = (z.q,z.l.headD false) := by
  have hp : (zrun p n padded).map project = some z := (run_project p n padded).trans hr
  cases hz : zrun p n padded with
  | none => simp [hz] at hp
  | some u =>
    have he : project u = z := by simpa [hz] using hp
    refine ⟨embed u, ?_, ?_⟩
    · have h := zrun_sound p m hm n padded u hz
      rwa [padded_embed] at h
    · rw [read_embed, ← he]
      rfl

theorem halter_exact (p : PartialMachine) (n : Nat) (z : Z0)
    (hr : run0 p n (project padded) = some z)
    (hrest : ∀ s, s ≠ (z.q,z.l.headD false) → ∃ mv, p s = some (some mv))
    (m : Machine) (hm : compatible p m) (k : Nat) (hk : HaltsAfter m k) : k = n := by
  obtain ⟨c,hc,hs⟩ := reached_raw_padded p n z hr m hm
  cases ht : m (z.q,z.l.headD false) with
  | none =>
    have hn : HaltsAfter m n := by
      constructor
      · simp [hc]
      · rw [run,hc]; simp only [Option.bind_some,rawStep,hs,ht,Option.map_none]
    exact halting_time_unique m k n hk hn
  | some mv =>
    have htotal : ∀ s, ∃ v, m s = some v := by
      intro s
      by_cases he : s = (z.q,z.l.headD false)
      · subst s; exact ⟨mv,ht⟩
      · obtain ⟨v,hv⟩ := hrest s he
        exact ⟨v,hm s _ hv⟩
    have hn : ∀ a, (run m a blank).isSome = true := by
      intro a
      induction a with
      | zero => rfl
      | succ a ih =>
        cases h : run m a blank with
        | none => simp [h] at ih
        | some c =>
          obtain ⟨v,hv⟩ := htotal (readSlot c)
          simp [run,h,rawStep,hv]
    have h := hn (k+1)
    rw [hk.2] at h
    contradiction

theorem weighted (a d e f : Move) (n : Nat)
    (hr : run0 (table a d e f) n (project padded) = some terminal)
    (hslack : n+6 ≤ 210002) (m : Machine) (hm : compatible (table a d e f) m) :
    WeightedBound 210002 m := by
  intro k d' hk hd
  have he := halter_exact _ n terminal hr (hrest a d e f) m hm k hk
  obtain ⟨s,hp⟩ := (mem_delays_iff (firstOne_terminal (table a d e f) (by rfl) m hm)).mp hd
  have h5 := terminal_delay_le_five hp
  omega

namespace Leaf1
def p : PartialMachine := table ⟨true,false,0⟩ ⟨true,true,0⟩ ⟨true,false,0⟩ ⟨true,false,2⟩
theorem kit : Kit p 6 10 2 := by
  constructor
  · intro L V; rfl
  · intro L V; rfl
  · exact sweepTable ⟨true,false,0⟩ ⟨true,true,0⟩ ⟨true,false,0⟩ ⟨true,false,2⟩
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
theorem query : run0 p 171296 (project padded) = some terminal := common_query ⟨true,false,0⟩ ⟨true,true,0⟩ ⟨true,false,0⟩ ⟨true,false,2⟩ 6 10 2 kit
theorem cover : Cover (WeightedBound 210002) p := .leaf p (weighted ⟨true,false,0⟩ ⟨true,true,0⟩ ⟨true,false,0⟩ ⟨true,false,2⟩ 171296 query (by decide))
#print axioms cover
end Leaf1

namespace Leaf2
def p : PartialMachine := table ⟨true,false,0⟩ ⟨false,false,2⟩ ⟨true,false,0⟩ ⟨true,true,0⟩
theorem kit : Kit p 8 10 0 := by
  constructor
  · intro L V; rfl
  · intro L V; rfl
  · exact sweepTable ⟨true,false,0⟩ ⟨false,false,2⟩ ⟨true,false,0⟩ ⟨true,true,0⟩
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
theorem query : run0 p 158184 (project padded) = some terminal := common_query ⟨true,false,0⟩ ⟨false,false,2⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ 8 10 0 kit
theorem cover : Cover (WeightedBound 210002) p := .leaf p (weighted ⟨true,false,0⟩ ⟨false,false,2⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ 158184 query (by decide))
#print axioms cover
end Leaf2

namespace Leaf3
def p : PartialMachine := table ⟨true,false,0⟩ ⟨false,false,5⟩ ⟨true,false,0⟩ ⟨true,true,0⟩
theorem kit : Kit p 6 10 0 := by
  constructor
  · intro L V; rfl
  · intro L V; rfl
  · exact sweepTable ⟨true,false,0⟩ ⟨false,false,5⟩ ⟨true,false,0⟩ ⟨true,true,0⟩
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
theorem query : run0 p 157990 (project padded) = some terminal := common_query ⟨true,false,0⟩ ⟨false,false,5⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ 6 10 0 kit
theorem cover : Cover (WeightedBound 210002) p := .leaf p (weighted ⟨true,false,0⟩ ⟨false,false,5⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ 157990 query (by decide))
#print axioms cover
end Leaf3

namespace Leaf5
def p : PartialMachine := table ⟨true,false,0⟩ ⟨true,false,0⟩ ⟨true,false,0⟩ ⟨true,true,0⟩
theorem kit : Kit p 4 10 0 := by
  constructor
  · intro L V; rfl
  · intro L V; rfl
  · exact sweepTable ⟨true,false,0⟩ ⟨true,false,0⟩ ⟨true,false,0⟩ ⟨true,true,0⟩
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
theorem query : run0 p 157796 (project padded) = some terminal := common_query ⟨true,false,0⟩ ⟨true,false,0⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ 4 10 0 kit
theorem cover : Cover (WeightedBound 210002) p := .leaf p (weighted ⟨true,false,0⟩ ⟨true,false,0⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ 157796 query (by decide))
#print axioms cover
end Leaf5

namespace Leaf6
def p : PartialMachine := table ⟨true,false,0⟩ ⟨true,false,4⟩ ⟨true,false,0⟩ ⟨true,true,0⟩
theorem kit : Kit p 8 10 0 := by
  constructor
  · intro L V; rfl
  · intro L V; rfl
  · exact sweepTable ⟨true,false,0⟩ ⟨true,false,4⟩ ⟨true,false,0⟩ ⟨true,true,0⟩
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
theorem query : run0 p 158184 (project padded) = some terminal := common_query ⟨true,false,0⟩ ⟨true,false,4⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ 8 10 0 kit
theorem cover : Cover (WeightedBound 210002) p := .leaf p (weighted ⟨true,false,0⟩ ⟨true,false,4⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ 158184 query (by decide))
#print axioms cover
end Leaf6

namespace Leaf7
def p : PartialMachine := table ⟨true,false,0⟩ ⟨true,true,0⟩ ⟨true,false,0⟩ ⟨true,true,0⟩
theorem kit : Kit p 6 10 0 := by
  constructor
  · intro L V; rfl
  · intro L V; rfl
  · exact sweepTable ⟨true,false,0⟩ ⟨true,true,0⟩ ⟨true,false,0⟩ ⟨true,true,0⟩
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
theorem query : run0 p 157990 (project padded) = some terminal := common_query ⟨true,false,0⟩ ⟨true,true,0⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ 6 10 0 kit
theorem cover : Cover (WeightedBound 210002) p := .leaf p (weighted ⟨true,false,0⟩ ⟨true,true,0⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ 157990 query (by decide))
#print axioms cover
end Leaf7

namespace Leaf8
def p : PartialMachine := table ⟨true,false,0⟩ ⟨true,true,4⟩ ⟨true,false,0⟩ ⟨true,true,0⟩
theorem kit : Kit p 6 10 0 := by
  constructor
  · intro L V; rfl
  · intro L V; rfl
  · exact sweepTable ⟨true,false,0⟩ ⟨true,true,4⟩ ⟨true,false,0⟩ ⟨true,true,0⟩
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
theorem query : run0 p 157990 (project padded) = some terminal := common_query ⟨true,false,0⟩ ⟨true,true,4⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ 6 10 0 kit
theorem cover : Cover (WeightedBound 210002) p := .leaf p (weighted ⟨true,false,0⟩ ⟨true,true,4⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ 157990 query (by decide))
#print axioms cover
end Leaf8

namespace Leaf9
def p : PartialMachine := table ⟨true,false,3⟩ ⟨true,false,0⟩ ⟨true,false,0⟩ ⟨true,true,0⟩
theorem kit : Kit p 4 10 0 := by
  constructor
  · intro L V; rfl
  · intro L V; rfl
  · exact sweepTable ⟨true,false,3⟩ ⟨true,false,0⟩ ⟨true,false,0⟩ ⟨true,true,0⟩
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
theorem query : run0 p 157796 (project padded) = some terminal := common_query ⟨true,false,3⟩ ⟨true,false,0⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ 4 10 0 kit
theorem cover : Cover (WeightedBound 210002) p := .leaf p (weighted ⟨true,false,3⟩ ⟨true,false,0⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ 157796 query (by decide))
#print axioms cover
end Leaf9

namespace Leaf10
def p : PartialMachine := table ⟨true,false,4⟩ ⟨true,true,0⟩ ⟨true,false,0⟩ ⟨true,false,2⟩
theorem kit : Kit p 6 10 2 := by
  constructor
  · intro L V; rfl
  · intro L V; rfl
  · exact sweepTable ⟨true,false,4⟩ ⟨true,true,0⟩ ⟨true,false,0⟩ ⟨true,false,2⟩
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
theorem query : run0 p 171296 (project padded) = some terminal := common_query ⟨true,false,4⟩ ⟨true,true,0⟩ ⟨true,false,0⟩ ⟨true,false,2⟩ 6 10 2 kit
theorem cover : Cover (WeightedBound 210002) p := .leaf p (weighted ⟨true,false,4⟩ ⟨true,true,0⟩ ⟨true,false,0⟩ ⟨true,false,2⟩ 171296 query (by decide))
#print axioms cover
end Leaf10

namespace Leaf11
def p : PartialMachine := table ⟨true,false,4⟩ ⟨false,false,2⟩ ⟨true,false,0⟩ ⟨true,true,0⟩
theorem kit : Kit p 12 10 0 := by
  constructor
  · intro L V; rfl
  · intro L V; rfl
  · exact sweepTable ⟨true,false,4⟩ ⟨false,false,2⟩ ⟨true,false,0⟩ ⟨true,true,0⟩
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
theorem query : run0 p 158572 (project padded) = some terminal := common_query ⟨true,false,4⟩ ⟨false,false,2⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ 12 10 0 kit
theorem cover : Cover (WeightedBound 210002) p := .leaf p (weighted ⟨true,false,4⟩ ⟨false,false,2⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ 158572 query (by decide))
#print axioms cover
end Leaf11

namespace Leaf12
def p : PartialMachine := table ⟨true,false,4⟩ ⟨false,false,5⟩ ⟨true,false,0⟩ ⟨true,true,0⟩
theorem kit : Kit p 6 10 0 := by
  constructor
  · intro L V; rfl
  · intro L V; rfl
  · exact sweepTable ⟨true,false,4⟩ ⟨false,false,5⟩ ⟨true,false,0⟩ ⟨true,true,0⟩
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
theorem query : run0 p 157990 (project padded) = some terminal := common_query ⟨true,false,4⟩ ⟨false,false,5⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ 6 10 0 kit
theorem cover : Cover (WeightedBound 210002) p := .leaf p (weighted ⟨true,false,4⟩ ⟨false,false,5⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ 157990 query (by decide))
#print axioms cover
end Leaf12

namespace Leaf14
def p : PartialMachine := table ⟨true,false,4⟩ ⟨true,false,0⟩ ⟨true,false,0⟩ ⟨true,true,0⟩
theorem kit : Kit p 4 10 0 := by
  constructor
  · intro L V; rfl
  · intro L V; rfl
  · exact sweepTable ⟨true,false,4⟩ ⟨true,false,0⟩ ⟨true,false,0⟩ ⟨true,true,0⟩
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
theorem query : run0 p 157796 (project padded) = some terminal := common_query ⟨true,false,4⟩ ⟨true,false,0⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ 4 10 0 kit
theorem cover : Cover (WeightedBound 210002) p := .leaf p (weighted ⟨true,false,4⟩ ⟨true,false,0⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ 157796 query (by decide))
#print axioms cover
end Leaf14

namespace Leaf15
def p : PartialMachine := table ⟨true,false,4⟩ ⟨true,false,4⟩ ⟨true,false,0⟩ ⟨true,true,0⟩
theorem kit : Kit p 8 10 0 := by
  constructor
  · intro L V; rfl
  · intro L V; rfl
  · exact sweepTable ⟨true,false,4⟩ ⟨true,false,4⟩ ⟨true,false,0⟩ ⟨true,true,0⟩
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
theorem query : run0 p 158184 (project padded) = some terminal := common_query ⟨true,false,4⟩ ⟨true,false,4⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ 8 10 0 kit
theorem cover : Cover (WeightedBound 210002) p := .leaf p (weighted ⟨true,false,4⟩ ⟨true,false,4⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ 158184 query (by decide))
#print axioms cover
end Leaf15

namespace Leaf16
def p : PartialMachine := table ⟨true,false,4⟩ ⟨true,true,0⟩ ⟨true,false,0⟩ ⟨true,true,0⟩
theorem kit : Kit p 6 10 0 := by
  constructor
  · intro L V; rfl
  · intro L V; rfl
  · exact sweepTable ⟨true,false,4⟩ ⟨true,true,0⟩ ⟨true,false,0⟩ ⟨true,true,0⟩
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
theorem query : run0 p 157990 (project padded) = some terminal := common_query ⟨true,false,4⟩ ⟨true,true,0⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ 6 10 0 kit
theorem cover : Cover (WeightedBound 210002) p := .leaf p (weighted ⟨true,false,4⟩ ⟨true,true,0⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ 157990 query (by decide))
#print axioms cover
end Leaf16

namespace Leaf17
def p : PartialMachine := table ⟨true,false,4⟩ ⟨true,true,4⟩ ⟨true,false,0⟩ ⟨true,true,0⟩
theorem kit : Kit p 10 10 0 := by
  constructor
  · intro L V; rfl
  · intro L V; rfl
  · exact sweepTable ⟨true,false,4⟩ ⟨true,true,4⟩ ⟨true,false,0⟩ ⟨true,true,0⟩
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
theorem query : run0 p 158378 (project padded) = some terminal := common_query ⟨true,false,4⟩ ⟨true,true,4⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ 10 10 0 kit
theorem cover : Cover (WeightedBound 210002) p := .leaf p (weighted ⟨true,false,4⟩ ⟨true,true,4⟩ ⟨true,false,0⟩ ⟨true,true,0⟩ 158378 query (by decide))
#print axioms cover
end Leaf17

namespace Leaf18
def p : PartialMachine := table ⟨true,false,0⟩ ⟨true,false,0⟩ ⟨true,false,3⟩ ⟨true,true,0⟩
theorem kit : Kit p 4 10 0 := by
  constructor
  · intro L V; rfl
  · intro L V; rfl
  · exact sweepTable ⟨true,false,0⟩ ⟨true,false,0⟩ ⟨true,false,3⟩ ⟨true,true,0⟩
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
theorem query : run0 p 157796 (project padded) = some terminal := common_query ⟨true,false,0⟩ ⟨true,false,0⟩ ⟨true,false,3⟩ ⟨true,true,0⟩ 4 10 0 kit
theorem cover : Cover (WeightedBound 210002) p := .leaf p (weighted ⟨true,false,0⟩ ⟨true,false,0⟩ ⟨true,false,3⟩ ⟨true,true,0⟩ 157796 query (by decide))
#print axioms cover
end Leaf18

namespace Leaf19
def p : PartialMachine := table ⟨true,false,0⟩ ⟨true,true,0⟩ ⟨true,false,3⟩ ⟨true,false,2⟩
theorem kit : Kit p 6 12 2 := by
  constructor
  · intro L V; rfl
  · intro L V; rfl
  · exact sweepTable ⟨true,false,0⟩ ⟨true,true,0⟩ ⟨true,false,3⟩ ⟨true,false,2⟩
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
theorem query : run0 p 184196 (project padded) = some terminal := common_query ⟨true,false,0⟩ ⟨true,true,0⟩ ⟨true,false,3⟩ ⟨true,false,2⟩ 6 12 2 kit
theorem cover : Cover (WeightedBound 210002) p := .leaf p (weighted ⟨true,false,0⟩ ⟨true,true,0⟩ ⟨true,false,3⟩ ⟨true,false,2⟩ 184196 query (by decide))
#print axioms cover
end Leaf19

namespace Leaf20
def p : PartialMachine := table ⟨true,false,0⟩ ⟨true,true,0⟩ ⟨true,false,3⟩ ⟨true,true,0⟩
theorem kit : Kit p 6 12 0 := by
  constructor
  · intro L V; rfl
  · intro L V; rfl
  · exact sweepTable ⟨true,false,0⟩ ⟨true,true,0⟩ ⟨true,false,3⟩ ⟨true,true,0⟩
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
theorem query : run0 p 170890 (project padded) = some terminal := common_query ⟨true,false,0⟩ ⟨true,true,0⟩ ⟨true,false,3⟩ ⟨true,true,0⟩ 6 12 0 kit
theorem cover : Cover (WeightedBound 210002) p := .leaf p (weighted ⟨true,false,0⟩ ⟨true,true,0⟩ ⟨true,false,3⟩ ⟨true,true,0⟩ 170890 query (by decide))
#print axioms cover
end Leaf20

namespace Leaf21
def p : PartialMachine := table ⟨true,false,0⟩ ⟨true,true,0⟩ ⟨true,false,4⟩ ⟨true,false,2⟩
theorem kit : Kit p 6 16 2 := by
  constructor
  · intro L V; rfl
  · intro L V; rfl
  · exact sweepTable ⟨true,false,0⟩ ⟨true,true,0⟩ ⟨true,false,4⟩ ⟨true,false,2⟩
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
theorem query : run0 p 209996 (project padded) = some terminal := common_query ⟨true,false,0⟩ ⟨true,true,0⟩ ⟨true,false,4⟩ ⟨true,false,2⟩ 6 16 2 kit
theorem cover : Cover (WeightedBound 210002) p := .leaf p (weighted ⟨true,false,0⟩ ⟨true,true,0⟩ ⟨true,false,4⟩ ⟨true,false,2⟩ 209996 query (by decide))
#print axioms cover
end Leaf21

namespace Leaf22
def p : PartialMachine := table ⟨true,false,0⟩ ⟨false,false,2⟩ ⟨true,false,4⟩ ⟨true,true,0⟩
theorem kit : Kit p 12 14 0 := by
  constructor
  · intro L V; rfl
  · intro L V; rfl
  · exact sweepTable ⟨true,false,0⟩ ⟨false,false,2⟩ ⟨true,false,4⟩ ⟨true,true,0⟩
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
theorem query : run0 p 184372 (project padded) = some terminal := common_query ⟨true,false,0⟩ ⟨false,false,2⟩ ⟨true,false,4⟩ ⟨true,true,0⟩ 12 14 0 kit
theorem cover : Cover (WeightedBound 210002) p := .leaf p (weighted ⟨true,false,0⟩ ⟨false,false,2⟩ ⟨true,false,4⟩ ⟨true,true,0⟩ 184372 query (by decide))
#print axioms cover
end Leaf22

namespace Leaf23
def p : PartialMachine := table ⟨true,false,0⟩ ⟨false,false,5⟩ ⟨true,false,4⟩ ⟨true,true,0⟩
theorem kit : Kit p 6 14 0 := by
  constructor
  · intro L V; rfl
  · intro L V; rfl
  · exact sweepTable ⟨true,false,0⟩ ⟨false,false,5⟩ ⟨true,false,4⟩ ⟨true,true,0⟩
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
theorem query : run0 p 183790 (project padded) = some terminal := common_query ⟨true,false,0⟩ ⟨false,false,5⟩ ⟨true,false,4⟩ ⟨true,true,0⟩ 6 14 0 kit
theorem cover : Cover (WeightedBound 210002) p := .leaf p (weighted ⟨true,false,0⟩ ⟨false,false,5⟩ ⟨true,false,4⟩ ⟨true,true,0⟩ 183790 query (by decide))
#print axioms cover
end Leaf23

namespace Leaf25
def p : PartialMachine := table ⟨true,false,0⟩ ⟨true,false,0⟩ ⟨true,false,4⟩ ⟨true,true,0⟩
theorem kit : Kit p 4 14 0 := by
  constructor
  · intro L V; rfl
  · intro L V; rfl
  · exact sweepTable ⟨true,false,0⟩ ⟨true,false,0⟩ ⟨true,false,4⟩ ⟨true,true,0⟩
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
theorem query : run0 p 183596 (project padded) = some terminal := common_query ⟨true,false,0⟩ ⟨true,false,0⟩ ⟨true,false,4⟩ ⟨true,true,0⟩ 4 14 0 kit
theorem cover : Cover (WeightedBound 210002) p := .leaf p (weighted ⟨true,false,0⟩ ⟨true,false,0⟩ ⟨true,false,4⟩ ⟨true,true,0⟩ 183596 query (by decide))
#print axioms cover
end Leaf25

namespace Leaf26
def p : PartialMachine := table ⟨true,false,0⟩ ⟨true,false,4⟩ ⟨true,false,4⟩ ⟨true,true,0⟩
theorem kit : Kit p 8 14 0 := by
  constructor
  · intro L V; rfl
  · intro L V; rfl
  · exact sweepTable ⟨true,false,0⟩ ⟨true,false,4⟩ ⟨true,false,4⟩ ⟨true,true,0⟩
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
theorem query : run0 p 183984 (project padded) = some terminal := common_query ⟨true,false,0⟩ ⟨true,false,4⟩ ⟨true,false,4⟩ ⟨true,true,0⟩ 8 14 0 kit
theorem cover : Cover (WeightedBound 210002) p := .leaf p (weighted ⟨true,false,0⟩ ⟨true,false,4⟩ ⟨true,false,4⟩ ⟨true,true,0⟩ 183984 query (by decide))
#print axioms cover
end Leaf26

namespace Leaf27
def p : PartialMachine := table ⟨true,false,0⟩ ⟨true,true,0⟩ ⟨true,false,4⟩ ⟨true,true,0⟩
theorem kit : Kit p 6 14 0 := by
  constructor
  · intro L V; rfl
  · intro L V; rfl
  · exact sweepTable ⟨true,false,0⟩ ⟨true,true,0⟩ ⟨true,false,4⟩ ⟨true,true,0⟩
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
theorem query : run0 p 183790 (project padded) = some terminal := common_query ⟨true,false,0⟩ ⟨true,true,0⟩ ⟨true,false,4⟩ ⟨true,true,0⟩ 6 14 0 kit
theorem cover : Cover (WeightedBound 210002) p := .leaf p (weighted ⟨true,false,0⟩ ⟨true,true,0⟩ ⟨true,false,4⟩ ⟨true,true,0⟩ 183790 query (by decide))
#print axioms cover
end Leaf27

namespace Leaf28
def p : PartialMachine := table ⟨true,false,0⟩ ⟨true,true,4⟩ ⟨true,false,4⟩ ⟨true,true,0⟩
theorem kit : Kit p 10 14 0 := by
  constructor
  · intro L V; rfl
  · intro L V; rfl
  · exact sweepTable ⟨true,false,0⟩ ⟨true,true,4⟩ ⟨true,false,4⟩ ⟨true,true,0⟩
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
theorem query : run0 p 184178 (project padded) = some terminal := common_query ⟨true,false,0⟩ ⟨true,true,4⟩ ⟨true,false,4⟩ ⟨true,true,0⟩ 10 14 0 kit
theorem cover : Cover (WeightedBound 210002) p := .leaf p (weighted ⟨true,false,0⟩ ⟨true,true,4⟩ ⟨true,false,4⟩ ⟨true,true,0⟩ 184178 query (by decide))
#print axioms cover
end Leaf28

namespace Leaf29
def p : PartialMachine := table ⟨true,false,3⟩ ⟨true,false,0⟩ ⟨true,false,4⟩ ⟨true,true,0⟩
theorem kit : Kit p 4 14 0 := by
  constructor
  · intro L V; rfl
  · intro L V; rfl
  · exact sweepTable ⟨true,false,3⟩ ⟨true,false,0⟩ ⟨true,false,4⟩ ⟨true,true,0⟩
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
theorem query : run0 p 183596 (project padded) = some terminal := common_query ⟨true,false,3⟩ ⟨true,false,0⟩ ⟨true,false,4⟩ ⟨true,true,0⟩ 4 14 0 kit
theorem cover : Cover (WeightedBound 210002) p := .leaf p (weighted ⟨true,false,3⟩ ⟨true,false,0⟩ ⟨true,false,4⟩ ⟨true,true,0⟩ 183596 query (by decide))
#print axioms cover
end Leaf29

namespace Leaf30
def p : PartialMachine := table ⟨true,false,0⟩ ⟨false,false,2⟩ ⟨true,false,5⟩ ⟨true,true,0⟩
theorem kit : Kit p 10 12 0 := by
  constructor
  · intro L V; rfl
  · intro L V; rfl
  · exact sweepTable ⟨true,false,0⟩ ⟨false,false,2⟩ ⟨true,false,5⟩ ⟨true,true,0⟩
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
theorem query : run0 p 171278 (project padded) = some terminal := common_query ⟨true,false,0⟩ ⟨false,false,2⟩ ⟨true,false,5⟩ ⟨true,true,0⟩ 10 12 0 kit
theorem cover : Cover (WeightedBound 210002) p := .leaf p (weighted ⟨true,false,0⟩ ⟨false,false,2⟩ ⟨true,false,5⟩ ⟨true,true,0⟩ 171278 query (by decide))
#print axioms cover
end Leaf30

namespace Leaf31
def p : PartialMachine := table ⟨true,false,0⟩ ⟨false,false,5⟩ ⟨true,false,5⟩ ⟨true,true,0⟩
theorem kit : Kit p 6 12 0 := by
  constructor
  · intro L V; rfl
  · intro L V; rfl
  · exact sweepTable ⟨true,false,0⟩ ⟨false,false,5⟩ ⟨true,false,5⟩ ⟨true,true,0⟩
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
theorem query : run0 p 170890 (project padded) = some terminal := common_query ⟨true,false,0⟩ ⟨false,false,5⟩ ⟨true,false,5⟩ ⟨true,true,0⟩ 6 12 0 kit
theorem cover : Cover (WeightedBound 210002) p := .leaf p (weighted ⟨true,false,0⟩ ⟨false,false,5⟩ ⟨true,false,5⟩ ⟨true,true,0⟩ 170890 query (by decide))
#print axioms cover
end Leaf31

namespace Leaf33
def p : PartialMachine := table ⟨true,false,0⟩ ⟨true,false,0⟩ ⟨true,false,5⟩ ⟨true,true,0⟩
theorem kit : Kit p 4 12 0 := by
  constructor
  · intro L V; rfl
  · intro L V; rfl
  · exact sweepTable ⟨true,false,0⟩ ⟨true,false,0⟩ ⟨true,false,5⟩ ⟨true,true,0⟩
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
theorem query : run0 p 170696 (project padded) = some terminal := common_query ⟨true,false,0⟩ ⟨true,false,0⟩ ⟨true,false,5⟩ ⟨true,true,0⟩ 4 12 0 kit
theorem cover : Cover (WeightedBound 210002) p := .leaf p (weighted ⟨true,false,0⟩ ⟨true,false,0⟩ ⟨true,false,5⟩ ⟨true,true,0⟩ 170696 query (by decide))
#print axioms cover
end Leaf33

namespace Leaf34
def p : PartialMachine := table ⟨true,false,0⟩ ⟨true,false,4⟩ ⟨true,false,5⟩ ⟨true,true,0⟩
theorem kit : Kit p 8 12 0 := by
  constructor
  · intro L V; rfl
  · intro L V; rfl
  · exact sweepTable ⟨true,false,0⟩ ⟨true,false,4⟩ ⟨true,false,5⟩ ⟨true,true,0⟩
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
theorem query : run0 p 171084 (project padded) = some terminal := common_query ⟨true,false,0⟩ ⟨true,false,4⟩ ⟨true,false,5⟩ ⟨true,true,0⟩ 8 12 0 kit
theorem cover : Cover (WeightedBound 210002) p := .leaf p (weighted ⟨true,false,0⟩ ⟨true,false,4⟩ ⟨true,false,5⟩ ⟨true,true,0⟩ 171084 query (by decide))
#print axioms cover
end Leaf34

namespace Leaf35
def p : PartialMachine := table ⟨true,false,0⟩ ⟨true,true,0⟩ ⟨true,false,5⟩ ⟨true,true,0⟩
theorem kit : Kit p 6 12 0 := by
  constructor
  · intro L V; rfl
  · intro L V; rfl
  · exact sweepTable ⟨true,false,0⟩ ⟨true,true,0⟩ ⟨true,false,5⟩ ⟨true,true,0⟩
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
theorem query : run0 p 170890 (project padded) = some terminal := common_query ⟨true,false,0⟩ ⟨true,true,0⟩ ⟨true,false,5⟩ ⟨true,true,0⟩ 6 12 0 kit
theorem cover : Cover (WeightedBound 210002) p := .leaf p (weighted ⟨true,false,0⟩ ⟨true,true,0⟩ ⟨true,false,5⟩ ⟨true,true,0⟩ 170890 query (by decide))
#print axioms cover
end Leaf35

namespace Leaf36
def p : PartialMachine := table ⟨true,false,0⟩ ⟨true,true,4⟩ ⟨true,false,5⟩ ⟨true,true,0⟩
theorem kit : Kit p 8 12 0 := by
  constructor
  · intro L V; rfl
  · intro L V; rfl
  · exact sweepTable ⟨true,false,0⟩ ⟨true,true,4⟩ ⟨true,false,5⟩ ⟨true,true,0⟩
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
  · intro L V; rfl
theorem query : run0 p 171084 (project padded) = some terminal := common_query ⟨true,false,0⟩ ⟨true,true,4⟩ ⟨true,false,5⟩ ⟨true,true,0⟩ 8 12 0 kit
theorem cover : Cover (WeightedBound 210002) p := .leaf p (weighted ⟨true,false,0⟩ ⟨true,true,4⟩ ⟨true,false,5⟩ ⟨true,true,0⟩ 171084 query (by decide))
#print axioms cover
end Leaf36
end BB6Coverage.Agent1Raw134LdLate
