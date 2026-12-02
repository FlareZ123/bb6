import H272Basin58M
import H272FinalStretch
import H272EndpointCover

/- Exact receiving interface for the enlarged terminal basin. The only
   unproved premise is an authentic blank-root entry into the band. -/
namespace H272BasinSource

open H272Region H272BackwardBasin
open H272RankBound
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt

def T : Int := 2166395068749415480946728244
def L : Int := 2166395068749415480603705096
def H : Int := 2166395068749415480838586116

theorem band22 {s : Int} (hl : L≤s) (hh : s≤H) (hm : s%4=0) :
    Rch (resetPoint 22 s) (resetPoint 22 T) := by
  let n := ((T-s)/4).toNat
  have hn : (n:Int) = (T-s)/4 := by
    unfold n
    apply Int.toNat_of_nonneg
    unfold T H at *
    omega
  have hns : s=T-4*(n:Int) := by
    unfold T at *
    omega
  have hnl : 27035532≤n := by unfold H T at *; omega
  have hnh : n<85755788 := by unfold L T at *; omega
  have hg := H272Basin58M.certified_band n hnl hnh
  unfold Good at hg
  simpa [atDeficit,T,hns] using hg

def sixSweep : ResetSummary :=
  ⟨6,22,2166395068749415480603704815,2166395068749415480838585835,281⟩

theorem sixSweep_sound : sixSweep.Sound :=
  sweep_sound (w := [.ds 87,.one .X]) (by decide +kernel)

theorem band6 {s : Int} (hl : L-281≤s) (hh : s≤H-281) (hm : s%4=3) :
    Rch (resetPoint 6 s) (resetPoint 22 T) := by
  have hdom : sixSweep.Dom s := by
    unfold sixSweep ResetSummary.Dom
    dsimp
    unfold L H at *
    omega
  have h₁ := sixSweep_sound s hdom
  have h₂ := band22 (s := s+281) (by omega) (by omega) (by omega)
  exact rch_trans h₁ h₂

/-- Either genuine canonical reset type in the common rank band is sufficient. -/
def Canonical (a s : Int) : Prop :=
  (a=6 ∧ s%4=3) ∨ (a=22 ∧ s%4=0)

theorem canonical_band {a s : Int} (hc : Canonical a s)
    (hl : L≤s) (hh : s≤H-281) :
    Rch (resetPoint a s) (resetPoint 22 T) := by
  rcases hc with ⟨rfl,hm⟩ | ⟨rfl,hm⟩
  · exact band6 (by omega) hh hm
  · exact band22 hl (by omega) hm

def haltPoint : Point := ⟨2*haltA+3,haltA+3⟩

theorem terminal_suffix : Rch (resetPoint 22 T) haltPoint :=
  H272FinalStretch.checkedPath

theorem terminal_of_canonical_band {a s : Int} (hc : Canonical a s)
    (hl : L≤s) (hh : s≤H-281) :
    Rch (resetPoint a s) haltPoint :=
  rch_trans (canonical_band hc hl hh) terminal_suffix

/-- Conditional only on the authentic source-accelerator reaching the
    rank window. No exact count or externally asserted halt is assumed. -/
theorem endpoint_of_entry {a s : Int}
    (entry : Rch (resetPoint 6 7) (resetPoint a s))
    (hc : Canonical a s) (hl : L≤s) (hh : s≤H-281) :
    ∃ n r, Reach 6 1 haltA (haltA+3) n r :=
  rch_trans entry (terminal_of_canonical_band hc hl hh)

theorem cover_of_entry {a s : Int}
    (entry : Rch (resetPoint 6 7) (resetPoint a s))
    (hc : Canonical a s) (hl : L≤s) (hh : s≤H-281)
    (B : Nat) (hb : 2^280≤B) :
    Cover (WeightedBound B) (forgetHaltRows H272EndpointCover.h272) :=
  H272EndpointCover.endpoint_cover (endpoint_of_entry entry hc hl hh) B hb

#print axioms band22
#print axioms band6
#print axioms canonical_band
#print axioms endpoint_of_entry
#print axioms cover_of_entry

end H272BasinSource
