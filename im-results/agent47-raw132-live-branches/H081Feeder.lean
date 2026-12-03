import H081MarkedPump

namespace BB6Coverage.Agent47H081

open BB6Coverage Agent31Pump Agent50Zipper

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem pumpFeeder_run (W : List Nat) :
    markedSectionRun 22 ⟨0::0::W,1,[24,6]⟩ =
      some (404,⟨W,1,[6,24,6]⟩) := by
  simp [markedSectionRun, wholeStep, sweep1, mkGap, resetOut, List.replicate_succ]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem pumpFeeder_live (W : List Nat) :
    LiveAt 404 (sect (0::0::W) 1 [24,6]) (sect W 1 [6,24,6]) :=
  markedSectionRun_live (pumpFeeder_run W)

def feederRight : List Nat → List Nat
  | [] => [24,6]
  | k::ks => (2*k+2)::feederRight ks

def feederLeft : List Nat → List Nat → List Nat
  | [], W => W
  | k::ks, W => feederLeft ks (List.replicate k 1 ++ 1::0::W)

def feederCost : List Nat → Nat
  | [] => 0
  | k::ks => (6*k+5) + feederCost ks

theorem feeder_chain (ks W : List Nat) :
    LiveAt (feederCost ks+404) (sect (0::0::W) 1 (feederRight ks))
      (sect (feederLeft ks W) 1 [6,24,6]) := by
  induction ks generalizing W with
  | nil => exact pumpFeeder_live W
  | cons k ks ih =>
    have h := sect_gap1_even k 0 (0::W) (feederRight ks)
    have hh := live_join h (ih (List.replicate k 1 ++ 1::0::W))
    simpa [feederCost, feederRight, feederLeft, Nat.add_assoc] using hh

theorem ones_prefix_one (k : Nat) (L : List Nat) :
    List.replicate k 1 ++ 1::L = 1::(List.replicate k 1 ++ L) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

theorem feederLeft_starts_one (ks L : List Nat) :
    ∃ tail, feederLeft ks (1::L) = 1::tail := by
  induction ks generalizing L with
  | nil => exact ⟨L, rfl⟩
  | cons k ks ih =>
    simp only [feederLeft, ones_prefix_one]
    exact ih _

theorem blank_feeder_live (k : Nat) (ks : List Nat) :
    LiveAt ((6*k+5)+(feederCost ks+404))
      (sect [] 1 (feederRight (k::ks)))
      (sect (feederLeft ks (List.replicate k 1 ++ [1])) 1 [6,24,6]) := by
  have h := sect_gap1_even k 0 [] (feederRight ks)
  have h' := live_adjust (zeq_symm (left_front [] (feederRight (k::ks)) 1))
    (zeq_refl _) h
  exact live_join h' (feeder_chain ks (List.replicate k 1 ++ [1]))

theorem never_of_blank_feeder_reached (t k : Nat) (ks : List Nat)
    (hr : LiveAt t ⟨0,[],[]⟩ (sect [] 1 (feederRight (k::ks))))
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  have hp := live_join hr (blank_feeder_live k ks)
  have he : List.replicate k 1 ++ [1] = 1::List.replicate k 1 := by
    simpa using ones_prefix_one k []
  rw [he] at hp
  obtain ⟨tail, ht⟩ := feederLeft_starts_one ks (List.replicate k 1)
  rw [ht] at hp
  exact never_of_markedPump_reached _ tail hp m hm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem protected_blank_counterexample :
    markedSectionRun 87 ⟨[],1,[8,39]⟩ =
      some (2264,⟨[],1,[2,8,36,18]⟩) := by rfl

#print axioms pumpFeeder_live
#print axioms feeder_chain
#print axioms blank_feeder_live
#print axioms protected_blank_counterexample
#print axioms never_of_blank_feeder_reached

end BB6Coverage.Agent47H081
