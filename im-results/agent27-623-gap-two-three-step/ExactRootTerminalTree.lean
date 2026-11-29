import FifthRayPhysicalSource
import FourStepAncestorTree
import RootTreeBudgetArithmetic
import FailureBudgetDecoder

/-!
Retain the genuine terminal chain and discharge all four inverse-decoder
guards. The fifth-predecessor ray is necessary, and the exact branch word
is now necessary for that very same root state and terminal state.
-/
namespace BB6.Agent27ExactRootTerminalTree

open BusyBeaver.M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA
open BB6.Agent49ParitySource
open BB6.Agent49DrainLinearLogSource
open BB6.Agent49DrainLinearTerminalSource
open BB6.Agent27ThreeStepStripSource
open BB6.Agent27ThreeStepStripArithmetic
open BB6.Agent27ThreeStepWeightedSource
open BB6.Agent27ThreeStepTightSkewSource
open BB6.Agent27ThreeStepTightSkewN13Source
open BB6.Agent27ThreeStepN11Source
open BB6.Agent27ThreeStepN13Source
open BB6.Agent27GapTwoThreeStepSource
open BB6.Agent27AllScaleSuccessorBoundSource
open BB6.Agent8RootCorridorSource
open BB6.Agent27FourRayInverseConeSource
open BB6.Agent27FourRayPhysicalSource
open BB6.Agent27FourRayCoupledSource
open BB6.Agent27EightRaySource
open BB6.Agent27FifthRayPhysicalSource
open BB6.Agent49InverseWindowSource
open BB6.Agent41DrainImageDecoder
open BB6.Agent27FourStepAncestorTree
open BB6.Agent27RootTreeBudgetArithmetic

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def decoderReady (x y : Nat) : Prop :=
  20<y ∧ 2*inverseBudget y≤x ∧ x%2=0

theorem decoder_ready_of_scale (x y k : Nat) (hy : 20<y)
    (hpow : y<3^k) (hx : 4*k≤x) (he : x%2=0) :
    decoderReady x y := by
  refine ⟨hy,?_,he⟩
  simpa [inverseBudget] using log_budget x y k hy hpow hx

theorem even_step_mass_upper (k u v x y : Nat) (hk : 13≤k)
    (hm : u+v<3^k) (he : u%2=0)
    (hs : highLevelNext (.D u v)=some (.D x y)) :
    x+y<3^(k+2) := by
  exact mass_upper k u v x y hk hm
    (even_step_first_unscaled u v x y he hs)
    (even_step_second_upper (k+1) u v x y he
      (min_room k u v hk hm) hs)

/-- Preserve the terminal edges while excluding the three small scales. -/
theorem halt_retains_n13_chain (hh : BusyBeaver.IsHalt target) :
    ∃ t u v x y a d n, run t=some (.D u v) ∧ 13≤n ∧
      3^(n-1)-3≤min u v ∧ min u v+3<3^n ∧ tightSkew u v n ∧
      highLevelNext (.D u v)=some (.D x y) ∧
      highLevelNext (.D x y)=some (.D a d) ∧
      highLevelNext (.D a d)=none := by
  obtain ⟨k,hk⟩ := isHalt_iff_highLevel_acceleration.mp hh
  have hr : run k=none := by
    rw [run_eq_highLevel_iterate]
    apply Option.isNone_iff_eq_none.mp
    simpa only [highLevelStart] using hk
  have hinit (j : Nat) (hj : j≤49) : ∃ s, run j=some s := by
    cases h : run j with
    | some s => exact ⟨s,rfl⟩
    | none =>
        have hbad := run_none_forward j h (49-j)
        rw [show j+(49-j)=49 by omega,root_run_49_small_scale] at hbad
        contradiction
  obtain ⟨t,q,p,r,hq,hs,ht,hstop⟩ := terminal_chain highLevelNext run
    (fun _ => rfl) (hinit 0 (by decide)) (hinit 1 (by decide))
    (hinit 2 (by decide)) k hr
  rcases q with ⟨u,v⟩
  rcases p with ⟨x,y⟩
  rcases r with ⟨a,d⟩
  have hm : 19680≤min u v := by
    by_cases h : 19680≤min u v
    · exact h
    · exact (blank_root_no_small_min_three_step_terminal t u v x y a d
        hq (by omega) hs ht hstop).elim
  obtain ⟨n,hn,hlo,hhi⟩ := scale_exists (min u v) hm
  have hs' := root_three_step_terminal_tight_skew_strip n t u v x y a d
    hn hlo hhi hq hs ht hstop
  have hthin := tight_skew_implies_thin n u v hn hs'
  have hn13 : 13≤n := by
    by_contra h
    have hc : n=10 ∨ n=11 ∨ n=12 := by omega
    rcases hc with h10 | h11 | h12
    · subst n; exact (no_n10_thin_strip_root t u v hq hlo hhi hthin).elim
    · subst n; exact (no_n11_thin_strip_root t u v hq hlo hhi hthin).elim
    · subst n; exact (no_n12_thin_strip_root t u v hq hlo hhi hthin).elim
  exact ⟨t,u,v,x,y,a,d,n,hq,hn13,hlo,hhi,hs',hs,ht,hstop⟩

/-- A real halting run yields an exact inverse word of length four,
with the same genuine fifth predecessor as the eight-ray theorem. -/
theorem target_halt_implies_exact_tree (hh : BusyBeaver.IsHalt target) :
    ∃ (t ru rv qx qy px py x y a d n : Nat) (b₁ b₂ b₃ b₄ : Bool),
      run t=some (.D ru rv) ∧ 13≤n ∧
      3^(n-4)≤min ru rv ∧ min ru rv+3<3^(n+3) ∧
      eightRayCone (n+3) n ru rv ∧
      highLevelNext (.D ru rv)=some (.D qx qy) ∧
      highLevelNext (.D qx qy)=some (.D px py) ∧
      highLevelNext (.D px py)=some (.D x y) ∧
      highLevelNext (.D x y)=some (.D a d) ∧
      highLevelNext (.D a d)=none ∧
      decoderReady qx qy ∧ decoderReady px py ∧
      decoderReady x y ∧ decoderReady a d ∧
      a+d<3^(n+7) ∧
      ancestor4 a d b₁ b₂ b₃ b₄=some (ru,rv) := by
  obtain ⟨tp,px,py,x,y,a,d,n,hp,hn,hlo,hhi,ht,hstepP,hstepX,hstop⟩ :=
    halt_retains_n13_chain hh
  have hgrowth := scale_growth_thirteen n hn
  have hminLarge : 1000*n+997≤min px py := by omega
  have hpminX := Nat.min_le_left px py
  have hpminY := Nat.min_le_right px py
  have hmaxp := tight_max_upper n px py ht
  have hsumP : px+py=max px py+min px py := by
    rcases le_total px py with hxy | hyx
    · simp only [Nat.max_eq_right hxy,Nat.min_eq_left hxy]; omega
    · simp only [Nat.max_eq_left hyx,Nat.min_eq_right hyx]
  have hscale := scale_growth n (by omega)
  have hpow : 3^(n+3)=27*3^n := by rw [Nat.pow_add]; omega
  have hpMass : px+py<3^(n+3) := by omega
  have heP := run_preserves_even tp px py hp
  have hreadyP := decoder_ready_of_scale px py (n+3)
    (by omega) (by omega) (by omega) heP
  have hxRun : run (tp+1)=some (.D x y) := by
    simpa [run,hp] using hstepP
  have heX := run_preserves_even (tp+1) x y hxRun
  have heA := next_preserves_even x y a d heX hstepX
  have hxMass : x+y<3^(n+5) := by
    simpa only [show n+3+2=n+5 by omega] using
      even_step_mass_upper (n+3) px py x y (by omega) hpMass heP hstepP
  have haMass : a+d<3^(n+7) := by
    simpa only [show n+5+2=n+7 by omega] using
      even_step_mass_upper (n+5) x y a d (by omega) hxMass heX hstepX
  have hylower := even_step_second_lower px py x y heP hstepP
  obtain ⟨hx,hodd,heven,_⟩ :=
    blank_root_two_step_terminal_parent_corridor (tp+1) x y a d
      hxRun hstepX hstop
  have hcorr : y≤16*x+24 := by
    by_cases hy : y%2=1
    · have h := (hodd hy).1; omega
    · have h := (heven (by omega)).1; omega
  obtain ⟨hyBig,hxBig⟩ := penultimate_room n x y hn (by omega) hcorr
  have hreadyX := decoder_ready_of_scale x y (n+5)
    hyBig (by omega) hxBig heX
  have hmassStepP := next_strict_mass px py x y hstepP
  have hmassStepX := next_strict_mass x y a d hstepX
  have hpow9 : 3^(n+9)=9*3^(n+7) := by
    rw [show n+9=n+7+2 by omega,Nat.pow_add]
    omega
  have hlarge := pow3_room (n+7) (by omega)
  obtain ⟨hbal1,hbal2⟩ := terminal_gap_bound a d (n+9) (a+d)
    heA hstop (by omega) (by omega)
  obtain ⟨hdBig,haBig⟩ := terminal_room n a d hn
    (by omega) (by omega) (by omega)
  have hreadyA := decoder_ready_of_scale a d (n+7)
    hdBig (by omega) haBig heA
  cases tp with
  | zero =>
      simp only [run] at hp
      cases hp
      simp at hlo
      omega
  | succ tq =>
      cases hq : run tq with
      | none => simp [run,hq] at hp
      | some s =>
          rcases s with ⟨qx,qy⟩
          have hstepQ : highLevelNext (.D qx qy)=some (.D px py) := by
            simpa only [run,hq,Option.bind_some] using hp
          have hmassQ := next_strict_mass qx qy px py hstepQ
          have hscaleQ : min qx qy+3<3^(n+3) := by
            have hm := Nat.min_le_left qx qy
            omega
          have heQ := run_preserves_even tq qx qy hq
          have hyQ := even_step_second_upper (n+3) qx qy px py
            heQ hscaleQ hstepQ
          have hqMinLarge : 20*(n+3)+100≤min qx qy := by omega
          have hqminX := Nat.min_le_left qx qy
          have hqminY := Nat.min_le_right qx qy
          have hreadyQ := decoder_ready_of_scale qx qy (n+3)
            (by omega) (by omega) (by omega) heQ
          have hfour := actual_predecessor_coupled_four_ray
            n tq qx qy px py hn hlo hhi hq hstepQ ht
          cases tq with
          | zero =>
              simp only [run] at hq
              cases hq
              omega
          | succ tr =>
              cases hr : run tr with
              | none => simp [run,hr] at hq
              | some s =>
                  rcases s with ⟨ru,rv⟩
                  have hstepR :
                      highLevelNext (.D ru rv)=some (.D qx qy) := by
                    simpa only [run,hr,Option.bind_some] using hq
                  have hmassR := next_strict_mass ru rv qx qy hstepR
                  have hscaleR : min ru rv+3<3^(n+3) := by
                    have hm := Nat.min_le_left ru rv
                    omega
                  have heR := run_preserves_even tr ru rv hr
                  have hyR := even_step_second_upper (n+3)
                    ru rv qx qy heR hscaleR hstepR
                  have hmassBound : 3^(n-1) ≤ 9*min ru rv+16*(n+3)+83 := by omega
                  have hpow3 : 3^(n-1)=27*3^(n-4) := by
                    have hn' : n-1=n-4+3 := by omega
                    rw [hn',Nat.pow_add]; norm_num; ring
                  have hscaleBudget : 16*(n+3)+83≤18*3^(n-4) := by
                    have hbase : 1000*n+1000≤3^(n-1) := by omega
                    rw [hpow3] at hbase
                    omega
                  have hminRLower : 3^(n-4)≤min ru rv := by
                    rw [hpow3] at hmassBound; omega
                  have hminR : 0<min ru rv := by omega
                  have huR : 0<ru := by
                    have hm := Nat.min_le_left ru rv; omega
                  have hqxLarge : 2*(n+3)+15≤qx := by omega
                  obtain ⟨hord,hsep⟩ :=
                    root_big_first_forces_ordinary_separated
                      (n+3) tr ru rv qx qy hr hminR hscaleR hqxLarge hstepR
                  have height := ordinary_four_to_eight (n+3) n ru rv qx qy
                    hscaleR hsep huR hord hfour
                  obtain ⟨b₁,b₂,b₃,b₄,hword⟩ := four_step_chain_has_branch
                    hreadyA.1 hreadyA.2.1 hreadyA.2.2
                    hreadyX.1 hreadyX.2.1 hreadyX.2.2
                    hreadyP.1 hreadyP.2.1 hreadyP.2.2
                    hreadyQ.1 hreadyQ.2.1 hreadyQ.2.2
                    hstepX hstepP hstepQ hstepR
                  exact ⟨tr,ru,rv,qx,qy,px,py,x,y,a,d,n,b₁,b₂,b₃,b₄,
                    hr,hn,hminRLower,hscaleR,height,hstepR,hstepQ,
                    hstepP,hstepX,hstop,hreadyQ,hreadyP,hreadyX,
                    hreadyA,haMass,hword⟩

#print axioms decoder_ready_of_scale
#print axioms actual_predecessor_coupled_four_ray
#print axioms root_big_first_forces_ordinary_separated
#print axioms ordinary_four_to_eight
#print axioms four_step_chain_has_branch
#print axioms halt_retains_n13_chain
#print axioms target_halt_implies_exact_tree


/-- A blank-root halt supplies not only the four-step source-certified inverse
tree, but also an exact member of the finite terminal row decoded from the
original source recurrence. -/
theorem target_halt_implies_exact_terminal_tree
    (hh : BusyBeaver.IsHalt target) :
    ∃ (t ru rv qx qy px py x y a d n : Nat)
      (b₁ b₂ b₃ b₄ : Bool),
      run t = some (.D ru rv) ∧ 13≤n ∧
      3^(n-4) ≤ min ru rv ∧
      min ru rv + 3 < 3^(n+3) ∧
      eightRayCone (n+3) n ru rv ∧
      highLevelNext (.D ru rv) = some (.D qx qy) ∧
      highLevelNext (.D qx qy) = some (.D px py) ∧
      highLevelNext (.D px py) = some (.D x y) ∧
      highLevelNext (.D x y) = some (.D a d) ∧
      highLevelNext (.D a d) = none ∧
      decoderReady qx qy ∧
      decoderReady px py ∧
      decoderReady x y ∧
      decoderReady a d ∧
      a+d < 3^(n+7) ∧
      (a,d) ∈ BB6.Agent27FailureBudgetDecoder.terminalRow (min a d) ∧
      ancestor4 a d b₁ b₂ b₃ b₄ = some (ru,rv) := by
  obtain ⟨t,ru,rv,qx,qy,px,py,x,y,a,d,n,b₁,b₂,b₃,b₄,
    hroot,hn,hscale,hupper,hray,hstepR,hstepQ,hstepP,hstepX,hstop,
    hreadyQ,hreadyP,hreadyX,hreadyA,hMass,hword⟩ :=
      target_halt_implies_exact_tree hh
  have hrow : (a,d) ∈ BB6.Agent27FailureBudgetDecoder.terminalRow (min a d) :=
    (BB6.Agent27FailureBudgetDecoder.mem_terminalRow_iff (min a d) a d).2
      ⟨hreadyA.2.2, rfl, hstop⟩
  exact ⟨t,ru,rv,qx,qy,px,py,x,y,a,d,n,b₁,b₂,b₃,b₄,
    hroot,hn,hscale,hupper,hray,hstepR,hstepQ,hstepP,hstepX,hstop,
    hreadyQ,hreadyP,hreadyX,hreadyA,hMass,hrow,hword⟩

#print axioms target_halt_implies_exact_terminal_tree

end BB6.Agent27ExactRootTerminalTree


namespace BB6.Agent27GuardedForest

variable {α : Type} (guard : α → Bool) (candidate : Bool → α → Option α)

def parents (p : α) : List α :=
  if guard p then (candidate true p).toList ++ (candidate false p).toList else []

def frontier : Nat → α → List α
  | 0, p => [p]
  | k+1, p => (parents guard candidate p).flatMap (frontier k)

def Path (next : α → Option α) : Nat → α → α → Prop
  | 0, s, p => s=p
  | k+1, s, p => guard p=true ∧ ∃ q, next q=some p ∧ Path next k s q

variable (next : α → Option α)
variable (exactParent : ∀ p q, guard p=true →
  (next q=some p ↔ candidate true p=some q ∨ candidate false p=some q))

include exactParent in
theorem mem_parents (p q : α) : q ∈ parents guard candidate p ↔
    guard p=true ∧ next q=some p := by
  cases h : guard p with
  | false => simp [parents,h]
  | true => simpa [parents,h,Option.mem_toList] using (exactParent p q h).symm

include exactParent in
theorem mem_frontier (k : Nat) (s p : α) :
    s ∈ frontier guard candidate k p ↔ Path guard next k s p := by
  induction k generalizing p with
  | zero => simp [frontier,Path]
  | succ k ih =>
    simp only [frontier,List.mem_flatMap,Path,mem_parents guard candidate next exactParent,ih]
    constructor
    · rintro ⟨q,⟨hg,hq⟩,hs⟩
      exact ⟨hg,q,hq,hs⟩
    · rintro ⟨hg,q,hq,hs⟩
      exact ⟨q,⟨hg,hq⟩,hs⟩

theorem parents_length (p : α) : (parents guard candidate p).length ≤ 2 := by
  unfold parents
  cases h : guard p <;> cases h1 : candidate true p <;> cases h2 : candidate false p <;> simp [h,h1,h2]

theorem flatMap_length_le {β γ : Type} (f : β → List γ) (C : Nat)
    (hf : ∀ p, (f p).length ≤ C) (l : List β) :
    (l.flatMap f).length ≤ l.length*C := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    have h := hf a
    omega

theorem frontier_length (k : Nat) (p : α) :
    (frontier guard candidate k p).length ≤ 2^k := by
  induction k generalizing p with
  | zero => simp [frontier]
  | succ k ih =>
    rw [frontier,Nat.pow_succ]
    calc
      _ ≤ (parents guard candidate p).length*2^k := flatMap_length_le _ _ ih _
      _ ≤ 2*2^k := Nat.mul_le_mul_right _ (parents_length guard candidate p)
      _ = _ := Nat.mul_comm _ _

def iter (next : α → Option α) : Nat → Option α → Option α
  | 0, p => p
  | k+1, p => (iter next k p).bind next

theorem path_iter (k : Nat) (s p : α) (h : Path guard next k s p) :
    iter next k (some s)=some p := by
  induction k generalizing p with
  | zero => simpa [Path,iter] using congrArg some h
  | succ k ih =>
    obtain ⟨_,q,hq,hs⟩ := h
    simp [iter,ih q hs,hq]

#print axioms mem_frontier
#print axioms frontier_length
#print axioms path_iter
end BB6.Agent27GuardedForest

namespace BB6.Agent27ExactRootTerminalTree
open BB6.Agent27GuardedForest
open BusyBeaver.M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA
open BB6.Agent49ParitySource
open BB6.Agent49InverseWindowSource
open BB6.Agent41ExactAncestorTree
open BB6.Agent41ExactParentRays
open BB6.Agent27FailureBudgetDecoder

def ready (p : Nat × Nat) : Bool :=
  decide (20<p.2 ∧ 2*inverseBudget p.2≤p.1 ∧ p.1%2=0)

theorem ready_iff (p : Nat × Nat) : ready p=true ↔ decoderReady p.1 p.2 := by
  simp [ready,decoderReady]

def pairNext (p : Nat × Nat) : Option (Nat × Nat) :=
  (highLevelNext (.D p.1 p.2)).map fun | .D a d => (a,d)

theorem pairNext_iff (p q : Nat × Nat) : pairNext p=some q ↔
    highLevelNext (.D p.1 p.2)=some (.D q.1 q.2) := by
  rcases p with ⟨a,d⟩
  rcases q with ⟨x,y⟩
  unfold pairNext
  cases h : highLevelNext (.D a d) with
  | none => simp
  | some s => cases s; simp

def candidate (b : Bool) (p : Nat × Nat) : Option (Nat × Nat) :=
  branchCandidate b p.1 p.2

theorem pair_exact_parent (p q : Nat × Nat) (h : ready p=true) :
    pairNext q=some p ↔ candidate true p=some q ∨ candidate false p=some q := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨a,d⟩
  have hg := (ready_iff _).mp h
  rw [pairNext_iff]
  simpa [candidate,branchCandidate] using exact_parent_candidates hg.1 hg.2.1 hg.2.2

/-- All exact guarded fifth-preterminal states for a terminal minimum q.
    Invalid decoder rows are rejected at every level. -/
def rootForest (q : Nat) : List (Nat × Nat) :=
  (terminalRow q).flatMap (frontier ready candidate 4)

theorem mem_rootForest (q : Nat) (s : Nat × Nat) : s ∈ rootForest q ↔
    ∃ p : Nat × Nat, p ∈ terminalRow q ∧ Path ready pairNext 4 s p := by
  simp only [rootForest,List.mem_flatMap,mem_frontier ready candidate pairNext pair_exact_parent]

theorem rootForest_length_le (q ell : Nat) (h : 2*(q+3)≤3^ell) :
    (rootForest q).length≤16*(4*ell+5) := by
  unfold rootForest
  have hrows := terminalRow_length_le q ell h
  calc
    _ ≤ (terminalRow q).length*16 := flatMap_length_le _ _ (frontier_length ready candidate 4) _
    _ ≤ (4*ell+5)*16 := Nat.mul_le_mul_right _ hrows
    _ = _ := Nat.mul_comm _ _

theorem path_run {k : Nat} {s p : Nat × Nat} {t : Nat}
    (hroot : run t=some (.D s.1 s.2)) (h : Path ready pairNext k s p) :
    run (t+k)=some (.D p.1 p.2) := by
  induction k generalizing p with
  | zero =>
    have hs : s=p := h
    subst p
    simpa using hroot
  | succ k ih =>
    obtain ⟨_,q,hq,hs⟩ := h
    have hprev := ih hs
    have hnext := (pairNext_iff q p).mp hq
    change (run (t+k)).bind highLevelNext=some (.D p.1 p.2)
    rw [hprev,Option.bind_some]
    exact hnext

theorem rootForest_hit (q t u v : Nat) (hr : run t=some (.D u v))
    (hm : (u,v) ∈ rootForest q) : run (t+5)=none := by
  obtain ⟨p,hp,hs⟩ := (mem_rootForest q (u,v)).mp hm
  have hrun := path_run hr hs
  have hstop := ((mem_terminalRow_iff q p.1 p.2).mp (by simpa using hp)).2.2
  change (run (t+4)).bind highLevelNext=none
  rw [hrun,Option.bind_some,hstop]

theorem halt_implies_rootForest_hit (hh : BusyBeaver.IsHalt target) :
    ∃ q t u v, run t=some (.D u v) ∧ (u,v) ∈ rootForest q := by
  obtain ⟨t,ru,rv,qx,qy,px,py,x,y,a,d,n,b₁,b₂,b₃,b₄,
    hr,hn,hscale,hupper,hray,hR,hQ,hP,hX,hstop,hreadyQ,hreadyP,
    hreadyX,hreadyA,hMass,hrow,hword⟩ := target_halt_implies_exact_terminal_tree hh
  refine ⟨min a d,t,ru,rv,hr,(mem_rootForest _ _).mpr ⟨(a,d),hrow,?_⟩⟩
  refine ⟨(ready_iff _).mpr hreadyA,(x,y),(pairNext_iff _ _).mpr hX,?_⟩
  refine ⟨(ready_iff _).mpr hreadyX,(px,py),(pairNext_iff _ _).mpr hP,?_⟩
  refine ⟨(ready_iff _).mpr hreadyP,(qx,qy),(pairNext_iff _ _).mpr hQ,?_⟩
  exact ⟨(ready_iff _).mpr hreadyQ,(ru,rv),(pairNext_iff _ _).mpr hR,rfl⟩

theorem halt_iff_rootForest_hit : BusyBeaver.IsHalt target ↔
    ∃ q t u v, run t=some (.D u v) ∧ (u,v) ∈ rootForest q := by
  constructor
  · exact halt_implies_rootForest_hit
  · rintro ⟨q,t,u,v,hr,hm⟩
    apply isHalt_iff_highLevel_acceleration.mpr
    refine ⟨t+5,?_⟩
    have h := rootForest_hit q t u v hr hm
    have hn := Option.isNone_iff_eq_none.mpr h
    rw [run_eq_highLevel_iterate] at hn
    simpa only [highLevelStart] using hn

#print axioms rootForest_length_le
#print axioms mem_rootForest
#print axioms rootForest_hit
#print axioms halt_iff_rootForest_hit
end BB6.Agent27ExactRootTerminalTree
