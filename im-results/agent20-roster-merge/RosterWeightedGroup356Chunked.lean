import RosterWeightedDelayAudit

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.RosterMerge

open BB6.Agent13BlankDelay
open BB6.CoverageAdapter
open BB6Coverage

theorem runR_compose (t : BB6.Coverage.SimpleMachine) (a b : Nat) (c : Option RelCfg)
    (z₁ z₂ : RelCfg)
    (h₁ : runR t a c = some z₁)
    (h₂ : runR t b (some z₁) = some z₂) :
    runR t (a+b) c = some z₂ := by
  rw [runR_add, h₁, h₂]

/-- Group 356's 852-step rooted merge, replayed in 100-step chunks. -/
def group356Witness : Witness :=
  ⟨"1RB0LC_1LA1RE_1RD1LD_0RB0LA_1RA1RF_0RA---",
   "1RB1LB_0RC0LD_1LD1RE_1RC0LA_1RD1RF_0RD---",
   [2,9,21,16,14,11,15,18,13,19,3,0],
   [2,1,4,0,3,5],[4,0,1,2,3,5],true,true,543,852⟩

def group356Common : RelCfg := ⟨Fin.ofNat 6 2, [false,true], [true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,false,true]⟩

def group356_from_cfg100 : RelCfg := ⟨Fin.ofNat 6 2, [true,false,true,false,false,true,false,true,false,true], [false,true,true,true,false,true]⟩
theorem group356_from_chunk0 :
    runR (table group356Witness.canon) 100 (some (root (perm group356Witness.f₁ 0))) = some group356_from_cfg100 := by decide

def group356_from_cfg200 : RelCfg := ⟨Fin.ofNat 6 0, [true,false,false,true,false,false,false,true], [true,true,true,true,true,false,true,true,false,true]⟩
theorem group356_from_chunk1 :
    runR (table group356Witness.canon) 100 (some group356_from_cfg100) = some group356_from_cfg200 := by decide

def group356_from_cfg300 : RelCfg := ⟨Fin.ofNat 6 0, [true], [true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true]⟩
theorem group356_from_chunk2 :
    runR (table group356Witness.canon) 100 (some group356_from_cfg200) = some group356_from_cfg300 := by decide

def group356_from_cfg400 : RelCfg := ⟨Fin.ofNat 6 1, [true,false,false,true,false,true], [true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩
theorem group356_from_chunk3 :
    runR (table group356Witness.canon) 100 (some group356_from_cfg300) = some group356_from_cfg400 := by decide

def group356_from_cfg500 : RelCfg := ⟨Fin.ofNat 6 4, [false,false,true,false,false,true,false,false,true,false,true,false,true], [true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true]⟩
theorem group356_from_chunk4 :
    runR (table group356Witness.canon) 100 (some group356_from_cfg400) = some group356_from_cfg500 := by decide

theorem group356_from_chunk5 :
    runR (table group356Witness.canon) 43 (some group356_from_cfg500) = some group356Common := by decide

def group356_to_cfg100 : RelCfg := ⟨Fin.ofNat 6 2, [true,false,false,true,false,false,true,false,false,true], [true,true,true]⟩
theorem group356_to_chunk0 :
    runR (table group356Witness.canon) 100 (some (root (perm group356Witness.f₂ 0))) = some group356_to_cfg100 := by decide

def group356_to_cfg200 : RelCfg := ⟨Fin.ofNat 6 0, [true,false,false,true,false,false,true,false,false,true,false,true,false,false,true,false,true], [true]⟩
theorem group356_to_chunk1 :
    runR (table group356Witness.canon) 100 (some group356_to_cfg100) = some group356_to_cfg200 := by decide

def group356_to_cfg300 : RelCfg := ⟨Fin.ofNat 6 4, [false,false,true,false,false,true,false,true,true,false,true], [true,true,true,true,true,true,true,true,true,true,true,true,true,false,true]⟩
theorem group356_to_chunk2 :
    runR (table group356Witness.canon) 100 (some group356_to_cfg200) = some group356_to_cfg300 := by decide

def group356_to_cfg400 : RelCfg := ⟨Fin.ofNat 6 4, [false,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false,true,false,true], [true,true,true,false,true,true,true,true,true]⟩
theorem group356_to_chunk3 :
    runR (table group356Witness.canon) 100 (some group356_to_cfg300) = some group356_to_cfg400 := by decide

def group356_to_cfg500 : RelCfg := ⟨Fin.ofNat 6 4, [false,false,true,false,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true], [true,true,true,true,true,true,false,true,true,false,true]⟩
theorem group356_to_chunk4 :
    runR (table group356Witness.canon) 100 (some group356_to_cfg400) = some group356_to_cfg500 := by decide

def group356_to_cfg600 : RelCfg := ⟨Fin.ofNat 6 4, [false,true,true,false,false,true,false,false,true], [true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true]⟩
theorem group356_to_chunk5 :
    runR (table group356Witness.canon) 100 (some group356_to_cfg500) = some group356_to_cfg600 := by decide

def group356_to_cfg700 : RelCfg := ⟨Fin.ofNat 6 3, [false,false,true,false,true,true,false,false,true], [true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩
theorem group356_to_chunk6 :
    runR (table group356Witness.canon) 100 (some group356_to_cfg600) = some group356_to_cfg700 := by decide

def group356_to_cfg800 : RelCfg := ⟨Fin.ofNat 6 4, [false,false,true,false,false,true,false,false,true,false,true], [true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true]⟩
theorem group356_to_chunk7 :
    runR (table group356Witness.canon) 100 (some group356_to_cfg700) = some group356_to_cfg800 := by decide

theorem group356_to_chunk8 :
    runR (table group356Witness.canon) 52 (some group356_to_cfg800) = some group356Common := by decide

theorem group356_from_run200 :
    runR (table group356Witness.canon) 200 (some (root (perm group356Witness.f₁ 0))) = some group356_from_cfg200 := by
  have hprev : runR (table group356Witness.canon) 100 (some (root (perm group356Witness.f₁ 0))) = some group356_from_cfg100 := by
    exact group356_from_chunk0
  have hnext : runR (table group356Witness.canon) 100 (some group356_from_cfg100) = some group356_from_cfg200 := group356_from_chunk1
  simpa using runR_compose (table group356Witness.canon) 100 100 (some (root (perm group356Witness.f₁ 0))) group356_from_cfg100 group356_from_cfg200 hprev hnext

theorem group356_from_run300 :
    runR (table group356Witness.canon) 300 (some (root (perm group356Witness.f₁ 0))) = some group356_from_cfg300 := by
  have hprev : runR (table group356Witness.canon) 200 (some (root (perm group356Witness.f₁ 0))) = some group356_from_cfg200 := by
    exact group356_from_run200
  have hnext : runR (table group356Witness.canon) 100 (some group356_from_cfg200) = some group356_from_cfg300 := group356_from_chunk2
  simpa using runR_compose (table group356Witness.canon) 200 100 (some (root (perm group356Witness.f₁ 0))) group356_from_cfg200 group356_from_cfg300 hprev hnext

theorem group356_from_run400 :
    runR (table group356Witness.canon) 400 (some (root (perm group356Witness.f₁ 0))) = some group356_from_cfg400 := by
  have hprev : runR (table group356Witness.canon) 300 (some (root (perm group356Witness.f₁ 0))) = some group356_from_cfg300 := by
    exact group356_from_run300
  have hnext : runR (table group356Witness.canon) 100 (some group356_from_cfg300) = some group356_from_cfg400 := group356_from_chunk3
  simpa using runR_compose (table group356Witness.canon) 300 100 (some (root (perm group356Witness.f₁ 0))) group356_from_cfg300 group356_from_cfg400 hprev hnext

theorem group356_from_run500 :
    runR (table group356Witness.canon) 500 (some (root (perm group356Witness.f₁ 0))) = some group356_from_cfg500 := by
  have hprev : runR (table group356Witness.canon) 400 (some (root (perm group356Witness.f₁ 0))) = some group356_from_cfg400 := by
    exact group356_from_run400
  have hnext : runR (table group356Witness.canon) 100 (some group356_from_cfg400) = some group356_from_cfg500 := group356_from_chunk4
  simpa using runR_compose (table group356Witness.canon) 400 100 (some (root (perm group356Witness.f₁ 0))) group356_from_cfg400 group356_from_cfg500 hprev hnext

theorem group356_from_run543 :
    runR (table group356Witness.canon) 543 (some (root (perm group356Witness.f₁ 0))) = some group356Common := by
  have hprev : runR (table group356Witness.canon) 500 (some (root (perm group356Witness.f₁ 0))) = some group356_from_cfg500 := by
    exact group356_from_run500
  have hnext : runR (table group356Witness.canon) 43 (some group356_from_cfg500) = some group356Common := group356_from_chunk5
  simpa using runR_compose (table group356Witness.canon) 500 43 (some (root (perm group356Witness.f₁ 0))) group356_from_cfg500 group356Common hprev hnext

theorem group356_to_run200 :
    runR (table group356Witness.canon) 200 (some (root (perm group356Witness.f₂ 0))) = some group356_to_cfg200 := by
  have hprev : runR (table group356Witness.canon) 100 (some (root (perm group356Witness.f₂ 0))) = some group356_to_cfg100 := by
    exact group356_to_chunk0
  have hnext : runR (table group356Witness.canon) 100 (some group356_to_cfg100) = some group356_to_cfg200 := group356_to_chunk1
  simpa using runR_compose (table group356Witness.canon) 100 100 (some (root (perm group356Witness.f₂ 0))) group356_to_cfg100 group356_to_cfg200 hprev hnext

theorem group356_to_run300 :
    runR (table group356Witness.canon) 300 (some (root (perm group356Witness.f₂ 0))) = some group356_to_cfg300 := by
  have hprev : runR (table group356Witness.canon) 200 (some (root (perm group356Witness.f₂ 0))) = some group356_to_cfg200 := by
    exact group356_to_run200
  have hnext : runR (table group356Witness.canon) 100 (some group356_to_cfg200) = some group356_to_cfg300 := group356_to_chunk2
  simpa using runR_compose (table group356Witness.canon) 200 100 (some (root (perm group356Witness.f₂ 0))) group356_to_cfg200 group356_to_cfg300 hprev hnext

theorem group356_to_run400 :
    runR (table group356Witness.canon) 400 (some (root (perm group356Witness.f₂ 0))) = some group356_to_cfg400 := by
  have hprev : runR (table group356Witness.canon) 300 (some (root (perm group356Witness.f₂ 0))) = some group356_to_cfg300 := by
    exact group356_to_run300
  have hnext : runR (table group356Witness.canon) 100 (some group356_to_cfg300) = some group356_to_cfg400 := group356_to_chunk3
  simpa using runR_compose (table group356Witness.canon) 300 100 (some (root (perm group356Witness.f₂ 0))) group356_to_cfg300 group356_to_cfg400 hprev hnext

theorem group356_to_run500 :
    runR (table group356Witness.canon) 500 (some (root (perm group356Witness.f₂ 0))) = some group356_to_cfg500 := by
  have hprev : runR (table group356Witness.canon) 400 (some (root (perm group356Witness.f₂ 0))) = some group356_to_cfg400 := by
    exact group356_to_run400
  have hnext : runR (table group356Witness.canon) 100 (some group356_to_cfg400) = some group356_to_cfg500 := group356_to_chunk4
  simpa using runR_compose (table group356Witness.canon) 400 100 (some (root (perm group356Witness.f₂ 0))) group356_to_cfg400 group356_to_cfg500 hprev hnext

theorem group356_to_run600 :
    runR (table group356Witness.canon) 600 (some (root (perm group356Witness.f₂ 0))) = some group356_to_cfg600 := by
  have hprev : runR (table group356Witness.canon) 500 (some (root (perm group356Witness.f₂ 0))) = some group356_to_cfg500 := by
    exact group356_to_run500
  have hnext : runR (table group356Witness.canon) 100 (some group356_to_cfg500) = some group356_to_cfg600 := group356_to_chunk5
  simpa using runR_compose (table group356Witness.canon) 500 100 (some (root (perm group356Witness.f₂ 0))) group356_to_cfg500 group356_to_cfg600 hprev hnext

theorem group356_to_run700 :
    runR (table group356Witness.canon) 700 (some (root (perm group356Witness.f₂ 0))) = some group356_to_cfg700 := by
  have hprev : runR (table group356Witness.canon) 600 (some (root (perm group356Witness.f₂ 0))) = some group356_to_cfg600 := by
    exact group356_to_run600
  have hnext : runR (table group356Witness.canon) 100 (some group356_to_cfg600) = some group356_to_cfg700 := group356_to_chunk6
  simpa using runR_compose (table group356Witness.canon) 600 100 (some (root (perm group356Witness.f₂ 0))) group356_to_cfg600 group356_to_cfg700 hprev hnext

theorem group356_to_run800 :
    runR (table group356Witness.canon) 800 (some (root (perm group356Witness.f₂ 0))) = some group356_to_cfg800 := by
  have hprev : runR (table group356Witness.canon) 700 (some (root (perm group356Witness.f₂ 0))) = some group356_to_cfg700 := by
    exact group356_to_run700
  have hnext : runR (table group356Witness.canon) 100 (some group356_to_cfg700) = some group356_to_cfg800 := group356_to_chunk7
  simpa using runR_compose (table group356Witness.canon) 700 100 (some (root (perm group356Witness.f₂ 0))) group356_to_cfg700 group356_to_cfg800 hprev hnext

theorem group356_to_run852 :
    runR (table group356Witness.canon) 852 (some (root (perm group356Witness.f₂ 0))) = some group356Common := by
  have hprev : runR (table group356Witness.canon) 800 (some (root (perm group356Witness.f₂ 0))) = some group356_to_cfg800 := by
    exact group356_to_run800
  have hnext : runR (table group356Witness.canon) 52 (some group356_to_cfg800) = some group356Common := group356_to_chunk8
  simpa using runR_compose (table group356Witness.canon) 800 52 (some (root (perm group356Witness.f₂ 0))) group356_to_cfg800 group356Common hprev hnext

theorem group356FromRun :
    runR (table group356Witness.canon) 543 (some (root (perm group356Witness.f₁ 0))) = some group356Common := by
  exact group356_from_run543

theorem group356ToRun :
    runR (table group356Witness.canon) 852 (some (root (perm group356Witness.f₂ 0))) = some group356Common := by
  exact group356_to_run852

/-- Checked live-prefix collisions imply Valid without reducing the entire
    long replay in a monolithic decision procedure. -/
theorem validOfRootRuns (w : Witness) (z : RelCfg)
    (h₁ : conjugates (literal w.first) (table w.canon) (perm w.f₁) w.flip₁)
    (h₂ : conjugates (literal w.second) (table w.canon) (perm w.f₂) w.flip₂)
    (hr₁ : runR (table w.canon) w.a (some (root (perm w.f₁ 0))) = some z)
    (hr₂ : runR (table w.canon) w.b (some (root (perm w.f₂ 0))) = some z) :
    Valid w := by
  have e₁ : wrun₁ w = some z := (fastRun_eq _ _ _).trans hr₁
  have e₂ : wrun₂ w = some z := (fastRun_eq _ _ _).trans hr₂
  exact ⟨h₁, h₂, e₁.trans e₂.symm, by rw [e₁]; rfl⟩

theorem group356Valid : Valid group356Witness :=
  validOfRootRuns group356Witness group356Common
    (by unfold conjugates; decide) (by unfold conjugates; decide)
    group356FromRun group356ToRun

theorem group356WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g356_i0) :
    WeightedBound B m_g356_i1 := by
  apply valid_weighted_bound group356Witness group356Valid B 1 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g356_i1) 0 := by
      simpa [m_g356_i1, group356Witness] using hd
    rw [delaySet_g356_i1] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g356_i0) 0 := by
      rw [delaySet_g356_i0]
      simp
    simpa [m_g356_i0, group356Witness] using hmem
  · change 543 + 1 ≤ 852 + 0
    omega
  · simpa [m_g356_i0, group356Witness] using h

#print axioms group356WeightedTransfer

end BB6.RosterMerge
