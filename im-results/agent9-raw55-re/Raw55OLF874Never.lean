import Raw55OLF874CycleGrowth
import Raw55OLF874Entry

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent9Raw55OLF874Cycle
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open BB6.Agent9Raw55OLF874Macro BB6.Agent9Raw55OLF874Packets
open BB6.Agent9Raw55OLF874Alternating BB6.Agent9Raw55OLF874Heterogeneous

/-- After all 34 phases the neutral prefix grows by 17 packets and
    the long seven-one block grows by five copies. -/
theorem wordGrowth (x : Nat) : word34 x = rep P 17 ++ word0 (x+1) := by
  have h := rep_conj (olfbits! "111111100111111100111111100111111100111111100") (olfbits! "111111100111111100111111100111111100111111100") (olfbits! "111111100111111100") (by rfl) x
  calc
    _ = (olfbits! "111111010011111101001111110100111111010011111101001111110100111111010011111101001111110100111111010011111101001111110100111111010011111101001111110100111111010011111101001111001111001111111110101010011111111101010100111111111100111111100111111100111111100111111100111111100111111100111111100111111100111111100111111100111111100111111100111111100") ++ (rep (olfbits! "111111100111111100111111100111111100111111100") x ++ (olfbits! "111111100111111100")) ++ (olfbits! "11111110011111110011111110011111110011111110011111110011111110011111110011111110011111110011111110011111110011111111110011111110011110011111111111111100") := by
      simp only [word34, body34, four, List.append_assoc]
      rfl
    _ = (olfbits! "111111010011111101001111110100111111010011111101001111110100111111010011111101001111110100111111010011111101001111110100111111010011111101001111110100111111010011111101001111001111001111111110101010011111111101010100111111111100111111100111111100111111100111111100111111100111111100111111100111111100111111100111111100111111100111111100111111100") ++ ((olfbits! "111111100111111100") ++ rep (olfbits! "111111100111111100111111100111111100111111100") x) ++ (olfbits! "11111110011111110011111110011111110011111110011111110011111110011111110011111110011111110011111110011111110011111111110011111110011110011111111111111100") := by rw [h]
    _ = _ := by
      simp only [word0, body0, four, rep, List.append_assoc]
      rfl

def cycleCost (x : Nat) : Nat := 253580 + 36636*x

/-- Exact, tail-parametric growth from the authentic anchor family. -/
theorem cycleGrowth (x : Nat) (L R : List Bool) :
    run0 table (cycleCost x)
      (B (familyLeft x ++ List.replicate 45 false ++ L) (List.replicate 170 false ++ R)) =
    some (B (familyLeft (x+1) ++ L) R) := by
  have h := cycleSections (106+17*x) x L R
  rw [wordGrowth, show (olfbits! "000000000000000000000000000000000000000000000") = List.replicate 45 false from rfl,
    show rep fiveZeros 34 = List.replicate 170 false from rfl,
    show 1768*(106+17*x)+66172+6580*x = cycleCost x from by unfold cycleCost; omega] at h
  unfold familyLeft
  rw [show 106+17*(x+1) = (106+17*x)+17 by omega, rep_add P (106+17*x) 17]
  simpa only [List.append_assoc] using h

/-- No trust in a finite orbit extrapolation: the two independent
    exact source certificates give arbitrary live raw prefixes. -/
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  have first : (zrun table 751371 (padded start 296 1071)).map project =
      some (B (familyLeft 0) []) := by
    rw [run_project]
    change run0 table 751371 ⟨0,List.replicate 296 false,List.replicate 1071 false⟩ = _
    rw [blankEntryPadded]
    rfl
  have live : ∀ x : Nat, ∃ t : Nat, ∃ z : Z, x ≤ t ∧
      run m t blank = some (embed z) ∧ project z = B (familyLeft x) [] := by
    intro x
    induction x with
    | zero =>
      cases hz : zrun table 751371 (padded start 296 1071) with
      | none => simp [hz] at first
      | some z =>
        have he : project z = B (familyLeft 0) [] := by simpa [hz] using first
        have h := zrun_sound table m hm 751371 (padded start 296 1071) z hz
        rw [embed_padded,start_embed] at h
        exact ⟨751371,z,by decide,h,he⟩
    | succ x ih =>
      obtain ⟨t,z,ht,hr,he⟩ := ih
      let zp := padded z 45 170
      have hq : z.q = 1 := congrArg Z0.q he
      have hl : z.l = familyLeft x := congrArg Z0.l he
      have hrr : z.r = [] := congrArg Z0.r he
      have hs : (zrun table (cycleCost x) zp).map project =
          some (B (familyLeft (x+1)) []) := by
        rw [run_project]
        change run0 table (cycleCost x) ⟨z.q,z.l ++ List.replicate 45 false,z.r ++ List.replicate 170 false⟩ = _
        rw [hq,hl,hrr]
        simpa only [B,List.append_nil,List.nil_append] using cycleGrowth x [] []
      cases hz : zrun table (cycleCost x) zp with
      | none => simp [hz] at hs
      | some z' =>
        have he' : project z' = B (familyLeft (x+1)) [] := by simpa [hz] using hs
        have h := zrun_sound table m hm (cycleCost x) zp z' hz
        rw [show embed zp = embed z from embed_padded z 45 170] at h
        have h' : run m (t+cycleCost x) blank = some (embed z') := by
          rw [run_append,hr]
          exact h
        exact ⟨t+cycleCost x,z',by unfold cycleCost; omega,h',he'⟩
  intro n
  obtain ⟨t,z,ht,hr,_⟩ := live n
  rw [show t=n+(t-n) by omega,run_append] at hr
  cases h : run m n blank with
  | none => simp [h] at hr
  | some _ => rfl

#print axioms wordGrowth
#print axioms cycleGrowth
#print axioms never
end BB6.Agent9Raw55OLF874Cycle
