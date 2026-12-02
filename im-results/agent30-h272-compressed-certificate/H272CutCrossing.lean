import H272CutFinish
import H272BasinSource
import H272BarrierObstruction

namespace H272CutCrossing
open H272RankBound H272CutPairs H272CutCarry H272CutFinish
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def Large (a b : Int) : Prop :=
  ∃ c d n r : Int, Reach a b c d n r ∧ aStep c d=none ∧ M<c+d

theorem large_prepend {a b c d n r : Int} (h : Reach a b c d n r)
    (hl : Large c d) : Large a b := by
  obtain ⟨u,v,k,t,ht,hh,hm⟩ := hl
  exact ⟨u,v,n+k,r+t,H272Region.reach_trans h ht,hh,hm⟩

theorem large_next {a b : Int} (hl : Large a b) (hm : a+b≤M) :
    ∃ c d r : Int, aStep a b=some (c,d,r) ∧ Large c d := by
  obtain ⟨c,d,n,r,h,hh,hm'⟩ := hl
  cases h with
  | refl => omega
  | step hs ht => exact ⟨_,_,_,hs,⟨_,_,_,_,ht,hh,hm'⟩⟩

theorem reach_inv {a b c d n r : Int} (h : Reach a b c d n r) (hi : H272RankBound.Inv a b) :
    H272RankBound.Inv c d := H272MapSound.reach_inv h hi

theorem reach_first_cross {a b c d n r x : Int} (h : Reach a b c d n r)
    (hi : H272RankBound.Inv a b) (hs : a+b<x) (ht : x≤c+d) :
    ∃ u v k t : Int, Reach u v c d k t ∧ H272RankBound.Inv u v ∧ x≤u+v ∧ u+v<x+20 := by
  induction h with
  | refl => omega
  | @step a b a' b' r c d n s hs' ht' ih =>
    have hi' := step_inv hi hs'
    have hupper := step_rank_upper hs'
    by_cases hcross : x≤a'+b'
    · exact ⟨a',b',n,s,ht',hi',hcross,by omega⟩
    · exact ih hi' (by omega) ht

/-- The noncanonical six-reset residue has its own uniform sweep. -/
def sixOddSweep : H272Region.ResetSummary :=
  ⟨6,6,2166395068749415480603705097,2166395068749415480838585561,274⟩

theorem sixOddSweep_sound : sixOddSweep.Sound :=
  H272Region.sweep_sound (w := [.ds 87,.one .W]) (by decide +kernel)

def innerUpper : Int := 2166395068749415480838585561

theorem reset_terminal {a b : Int} (hr : Reset a b)
    (hl : lower≤a+b) (hh : a+b≤innerUpper) :
    H272Region.Rch (H272Region.resetPoint a (a+b)) H272BasinSource.haltPoint := by
  rcases hr with ⟨rfl,hodd⟩ | ⟨rfl,hm⟩
  · by_cases hc : (6+b)%4=3
    · apply H272BasinSource.terminal_of_canonical_band (Or.inl ⟨rfl,hc⟩)
      · exact hl
      · unfold innerUpper H272BasinSource.H at *; omega
    · have hdom : sixOddSweep.Dom (6+b) := by
        unfold sixOddSweep H272Region.ResetSummary.Dom lower innerUpper at *
        dsimp
        omega
      have hs := sixOddSweep_sound _ hdom
      have ht := H272BasinSource.terminal_of_canonical_band
        (a := 6) (s := 6+b+274) (Or.inl ⟨rfl,by omega⟩)
        (by unfold lower H272BasinSource.L at *; omega)
        (by unfold innerUpper H272BasinSource.H at *; omega)
      exact H272Region.rch_trans hs ht
  · apply H272BasinSource.terminal_of_canonical_band (Or.inr ⟨rfl,hm⟩)
    · exact hl
    · unfold innerUpper H272BasinSource.H at *; omega

theorem terminal_path_no_large {a b : Int}
    (h : H272Region.Rch (H272Region.resetPoint a (a+b)) H272BasinSource.haltPoint) :
    ¬ Large a b := by
  intro hl
  obtain ⟨n,r,h⟩ := h
  have he : Reach a b haltA (haltA+3) n r := by
    simp only [H272Region.resetPoint,H272Region.Point.a,H272BasinSource.haltPoint] at h
    rw [show a+b-(a+b-a)=a by omega,show a+b-a=b by omega,
      show 2*haltA+3-(haltA+3)=haltA by omega] at h
    exact h
  obtain ⟨c,d,k,t,hlarge,hh,hm⟩ := hl
  have hb := H272BarrierObstruction.terminal_rank he
    (show aStep haltA (haltA+3)=none by simp [aStep]) hlarge
  unfold M haltA at *
  omega

theorem reset_not_large {a b : Int} (hr : Reset a b)
    (hl : lower≤a+b) (hh : a+b≤innerUpper) : ¬ Large a b :=
  terminal_path_no_large (reset_terminal hr hl hh)

theorem basin_not_large {a b : Int} (h : Basin a b) : ¬ Large a b := by
  obtain ⟨hl,hh,hc⟩ := h
  apply terminal_path_no_large
  apply H272BasinSource.terminal_of_canonical_band hc
  · exact hl
  · exact hh

theorem ray_not_large {a b : Int} (h : Ray a b) : ¬ Large a b := by
  obtain ⟨ha,hm,rfl⟩ := h
  intro hl
  obtain ⟨c,d,n,r,hr,ht,_⟩ := hl
  exact H272BarrierObstruction.unbounded_no_terminal
    (t := (c,d)) (H272BarrierObstruction.ray_unbounded a ha hm) ht ⟨n,r,hr⟩

/-- Paths to a known terminal or a divergent ray are incompatible with
    a larger reachable terminal. This uses determinism, not a converse
    assertion about which outcome the actual blank orbit takes. -/
theorem safe_not_large {a b : Int} (h : Safe a b) : ¬ Large a b := by
  obtain ⟨c,d,n,r,hr,hs⟩ := h
  intro hl
  obtain ⟨u,v,k,t,hlarge,hh,hm⟩ := hl
  rcases hs with hb | hy
  · obtain ⟨hl',hh',hc⟩ := hb
    obtain ⟨j,w,hpath⟩ := H272BasinSource.terminal_of_canonical_band hc hl' hh'
    have hp : Reach c d haltA (haltA+3) j w := by
      simp only [H272Region.resetPoint,H272Region.Point.a,H272BasinSource.haltPoint] at hpath
      rw [show c+d-(c+d-c)=c by omega,show c+d-c=d by omega,
        show 2*haltA+3-(haltA+3)=haltA by omega] at hpath
      exact hpath
    have hbound := H272BarrierObstruction.terminal_rank
      (H272Region.reach_trans hr hp) (show aStep haltA (haltA+3)=none by simp [aStep]) hlarge
    unfold M haltA at *
    omega
  · obtain ⟨ha,hmod,rfl⟩ := hy
    have hu := H272BarrierObstruction.unbounded_of_rch
      (s := (a,b)) (t := H272BarrierObstruction.ray c) ⟨n,r,hr⟩
      (H272BarrierObstruction.ray_unbounded c ha hmod)
    exact H272BarrierObstruction.unbounded_no_terminal (t := (u,v)) hu hh ⟨k,t,hlarge⟩

/-- A pair chain retains actual arithmetic reachability as well as the
    relaxed affine digit relation used by the sieve. -/
inductive Walk : List Bool → Int → Int → Int → Int → Prop where
  | nil (a b : Int) : Walk [] a b a b
  | snoc {es : List Bool} {a b c d u v n r : Int} {e : Bool} :
      Walk es a b c d →
      Pair e (c+d) (c+6) (u+v) (u+6) →
      Reach c d u v n r → Walk (e::es) a b u v

theorem Walk.pairs {es : List Bool} {a b c d : Int} (h : Walk es a b c d) :
    PairPath es (a+b) (a+6) (c+d) (c+6) := by
  induction h with
  | nil => exact .nil _ _
  | snoc _ hp _ ih => exact .snoc ih hp

theorem Walk.reach {es : List Bool} {a b c d : Int} (h : Walk es a b c d) :
    ∃ n r, Reach a b c d n r := by
  induction h with
  | nil => exact ⟨0,0,.refl _ _⟩
  | snoc _ _ hr ih =>
    obtain ⟨n,r,h⟩ := ih
    exact ⟨_,_,H272Region.reach_trans h hr⟩

theorem Walk.inv {es : List Bool} {a b c d : Int} (h : Walk es a b c d) (hi : H272RankBound.Inv a b) :
    H272RankBound.Inv c d := by
  obtain ⟨n,r,hr⟩ := h.reach
  exact reach_inv hr hi

theorem Walk.large {es : List Bool} {a b c d : Int} (h : Walk es a b c d) (hl : Large c d) :
    Large a b := by
  obtain ⟨n,r,hr⟩ := h.reach
  exact large_prepend hr hl

theorem bad_pairs (n : Nat) {a b : Int} (hi : H272RankBound.Inv a b) (hl : Large a b)
    (ho : (a+b)%2=1) (hlo : lower≤a+b) (hhi : a+b+40*(n:Int)≤innerUpper) :
    ∃ es c d, es.length=n ∧ Walk es a b c d ∧ Large c d := by
  induction n with
  | zero => exact ⟨[],a,b,rfl,.nil _ _,hl⟩
  | succ n ih =>
    obtain ⟨es,c,d,hlen,hw,hl'⟩ := ih (by omega)
    have hci := hw.inv hi
    have ⟨hrlo,hrhi,hrmod⟩ := path_rank hw.pairs
    rw [hlen] at hrlo hrhi hrmod
    have hco : (c+d)%2=1 := by omega
    have hcm : c+d≤M := by unfold M innerUpper at *; omega
    obtain ⟨u,v,r,hs,hu⟩ := large_next hl' hcm
    have hr1 := step_rank hs
    have hu1 := step_rank_upper hs
    have hnm : u+v≤M := by unfold M innerUpper at *; omega
    obtain ⟨x,y,t,hs',hx⟩ := large_next hu hnm
    have hr2 := step_rank hs'
    have hu2 := step_rank_upper hs'
    have hn1 : ¬ Reset u v := fun h => reset_not_large h (by omega) (by omega) hu
    have hn2 : ¬ Reset x y := fun h => reset_not_large h (by omega) (by omega) hx
    obtain ⟨e,he⟩ := ordinary_pair hci hco hs hs' hn1 hn2
    exact ⟨e::es,x,y,by simp [hlen],.snoc hw he (.step hs (.step hs' (.refl _ _))),hx⟩

theorem Walk.cross {es : List Bool} {a b c d x : Int} (h : Walk es a b c d)
    (hs : a+b<x) (ht : x≤c+d) :
    ∃ fs gs u v, Walk fs a b u v ∧ Walk gs u v c d ∧
      x≤u+v ∧ u+v<x+14 := by
  induction h with
  | nil => omega
  | @snoc es a b c d u v n r e hp he hr ih =>
    by_cases hcross : x≤c+d
    · obtain ⟨fs,gs,y,z,hf,hg,hl,hh⟩ := ih hs hcross
      exact ⟨fs,e::gs,y,z,hf,.snoc hg he hr,hl,hh⟩
    · have hd := delta_bounds (c+d) e
      have hstep := he.1
      exact ⟨e::es,[],u,v,.snoc hp he hr,.nil _ _,ht,by omega⟩

theorem Walk.split {es : List Bool} {a b c d : Int} (h : Walk es a b c d)
    (n : Nat) (hn : n≤es.length) :
    ∃ u v, Walk (es.drop n) a b u v ∧ Walk (es.take n) u v c d := by
  induction n generalizing es c d with
  | zero => exact ⟨c,d,by simpa using h,by simpa using Walk.nil c d⟩
  | succ n ih =>
    cases h with
    | nil => simp at hn
    | snoc hp he hr =>
      obtain ⟨u,v,hp',ht⟩ := ih hp (by simp at hn; omega)
      exact ⟨u,v,by simpa using hp',by simpa using Walk.snoc ht he hr⟩

/-- Abstract the finite computation from the deterministic cut proof. -/
def WindowSafe : Prop :=
  ∀ {eps a s0 a0 t b : Int} {es fs : List Bool},
    (1≤eps ∧ eps≤13 ∧ eps%2=1) → a%2=0 → a0%2=0 →
    (12≤b ∧ b≤t+5) →
    PairPath es s0 a0 (cut+eps) a →
    PairPath fs (cut+eps) a t b →
    es.length=44 → fs.length=44 → leaf eps a=true

/-- Only seven finite carry checks remain. No actual forward orbit of
    the enormous middle interval is required by this theorem. -/
theorem terminal_bound_of_windows
    (checks : WindowSafe)
    {c d n r : Int} (h : Reach 6 1 c d n r) (ht : aStep c d=none) : c+d≤M := by
  apply Classical.byContradiction
  intro hn
  have hm : M<c+d := by omega
  have hroot : H272RankBound.Inv 6 1 := by unfold H272RankBound.Inv; decide
  obtain ⟨a,b,k,t,hr,hi,hlo,hhi⟩ := reach_first_cross h hroot
    (x := cut-1000) (by decide) (by unfold cut M at *; omega)
  have hl : Large a b := ⟨c,d,k,t,hr,ht,hm⟩
  have hodd : ∃ u v, H272RankBound.Inv u v ∧ Large u v ∧ (u+v)%2=1 ∧
      cut-1000≤u+v ∧ u+v<cut-960 := by
    by_cases he : (a+b)%2=1
    · exact ⟨a,b,hi,hl,he,hlo,by omega⟩
    · obtain ⟨u,v,s,hs,hl'⟩ := large_next hl (by unfold cut M at *; omega)
      have hrlo := step_rank hs
      have hrhi := step_rank_upper hs
      have hnr : ¬ Reset u v := fun h => reset_not_large h
        (by unfold cut lower at *; omega) (by unfold cut innerUpper at *; omega) hl'
      have hp := step_nonreset_parity hi hs hnr
      exact ⟨u,v,step_inv hi hs,hl',by omega,by omega,by omega⟩
  obtain ⟨a,b,hi,hl,ho,hlo,hhi⟩ := hodd
  obtain ⟨es,u,v,hlen,hw,hl'⟩ := bad_pairs 300 hi hl ho
    (by unfold cut lower at *; omega) (by unfold cut innerUpper at *; omega)
  have ⟨hstart,hend,_⟩ := path_rank hw.pairs
  rw [hlen] at hstart hend
  obtain ⟨fs,gs,x,y,hf,hg,hxl,hxh⟩ := hw.cross (x := cut) (by omega) (by omega)
  have hxinv := hf.inv hi
  have hxlarge := hg.large hl'
  have ⟨hfl,hfh,hfm⟩ := path_rank hf.pairs
  have ⟨hgl,hgh,hgm⟩ := path_rank hg.pairs
  have hfn : 44≤fs.length := by omega
  have hgn : 44≤gs.length := by omega
  obtain ⟨a0,b0,hfp,hft⟩ := hf.split 44 hfn
  obtain ⟨a1,b1,hgp,hgt⟩ := hg.split (gs.length-44) (by omega)
  have hback := hft.pairs
  have hfor := hgp.pairs
  have hbacklen : (fs.take 44).length=44 := by simp [List.length_take,Nat.min_eq_left hfn]
  have hforlen : (gs.drop (gs.length-44)).length=44 := by simp [List.length_drop]; omega
  have ha0 := hfp.inv hi
  have ha1 := hgp.inv hxinv
  let eps := x+y-cut
  have hpar : (x+y)%2=1 := by omega
  have hcut : cut%2=0 := by decide
  have heps : 1≤eps ∧ eps≤13 ∧ eps%2=1 := by
    dsimp [eps]
    omega
  have hx : x+y=cut+eps := by dsimp [eps]; omega
  have hiA : H272RankBound.Inv (x+6-6) (cut+eps-(x+6)+6) := by
    rw [←hx]
    rw [show x+6-6=x by omega, show x+y-(x+6)+6=y by omega]
    exact hxinv
  have hgood : leaf eps (x+6)=true := by
    apply checks (s0 := a0+b0) (a0 := a0+6) (t := a1+b1) (b := a1+6) (es := fs.take 44) (fs := gs.drop (gs.length-44)) heps (by unfold H272RankBound.Inv at hxinv; omega)
      (by unfold H272RankBound.Inv at ha0; omega) (by unfold H272RankBound.Inv at ha1; omega)
      (by rw [←hx]; exact hback) (by rw [←hx]; exact hfor) hbacklen hforlen
  have hs := leaf_sound hiA hgood
  have hs' : Safe x y := by rw [←hx,show x+6-6=x by omega,show x+y-(x+6)+6=y by omega] at hs; exact hs
  exact safe_not_large hs' hxlarge

theorem terminal_bound
    (checks : ∀ eps : Int, 1≤eps → eps≤13 → eps%2=1 →
      checkOffset eps (leaf eps)=true)
    {c d n r : Int} (h : Reach 6 1 c d n r) (ht : aStep c d=none) : c+d≤M := by
  apply terminal_bound_of_windows (h := h) (ht := ht)
  intro eps a s0 a0 t b es fs he ha ha0 hb hback hfor hes hfs
  exact offset_sound ⟨he.1,he.2.1⟩ ha ha0 hb hback hfor hes hfs
    (checks eps he.1 he.2.1 he.2.2)

#print axioms sixOddSweep_sound
#print axioms terminal_bound
end H272CutCrossing
