import Agent8RootRayDrainDepthSource
import CenteredYResidualUpdate

/-!
Exact source bridge for the centered terminal residual of #623.
The full drain's first-counter drop is measured from the actual call,
not from a separately evaluated minimal canonical ray. The two are equal
by affine transport, but the direct call avoids that extra dependency.
Here x = 2g - gamma_s already: do not subtract gamma_s again.
-/
namespace BB6.Agent27CenteredYPhysicalSource

open BusyBeaver.M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA
open BB6.Agent49ParitySource
open BB6.Agent49TernaryBufferSource
open BB6.Agent8BudgetSource
open BB6.Agent8RootRayDepthSource
open BB6.Agent27CenteredYResidualUpdate

/-- Ties are assigned to the left branch. -/
def branchOf (a d : Nat) : Branch := if d ≤ a then .L else .R

def sectorOf (a d : Nat) : Sector :=
  if d ≤ a then (if d % 2 = 1 then .LO else .LE)
  else (if d % 2 = 1 then .RO else .RE)

def sourceP (a d : Nat) : Int :=
  if d ≤ a then (a : Int) - d else (d : Int) - a

def sourceQ (a d : Nat) : Int :=
  if d ≤ a then (d : Int) else (a : Int)

/-- Exactly the terminal-window residual x = 2g - gamma_s. -/
def sourceX (a d : Nat) : Int :=
  2 * sourceP a d - 6 * sourceQ a d - centeredConstant (sectorOf a d)

def rawBeta : Sector → Int → Int
  | .LO, D => -D-5
  | .LE, D => -D-2
  | .RO, D => 4-D
  | .RE, D => 1-D

/-- R is full evaluator count, including the first RE evaluator. -/
def rawDelta : Sector → Int → Int → Int
  | .LO, D, R => 2*D+2*R+14
  | .LE, D, R => 2*D+2*R+8
  | .RO, D, R => 2*D+2*R
  | .RE, D, R => 2*D+2*R+3

def outputParity : Sector → Nat
  | .LO | .RE => 1
  | .LE | .RO => 0

def affineXY (s : Sector) (br : Branch) (D R x q xp qp : Int) : Prop :=
  match br with
  | .L => xp = x-18*q+corrC s .L D R ∧ 6*qp = 18*q+corrF s .L D R
  | .R => xp = -4*x-18*q+corrC s .R D R ∧ 6*qp = 3*x+18*q+corrF s .R D R

/-- These are the actual correction sums, since x is already centered. -/
def physicalKappa (s : Sector) (br : Branch) (D R : Int) : Int :=
  corrC s br D R + corrF s br D R

def physicalResidual (s : Sector) (br : Branch) (D R x xp qp : Int) : Prop :=
  match br with
  | .L => xp = x - 6*qp + physicalKappa s .L D R
  | .R => xp = -x - 6*qp + physicalKappa s .R D R

theorem target_sector_of_parity (s : Sector) (b e : Nat)
    (hpar : e%2 = outputParity s) :
    sectorOf b e = nextSector s (branchOf b e) := by
  cases s <;> by_cases h : e ≤ b <;>
    simp [sectorOf, branchOf, outputParity, nextSector, h] at hpar ⊢ <;>
    omega

/-- Sorting the exact drain counters gives the published affine table,
with the sector translation included exactly once. -/
theorem counters_affine (a d b e : Nat) (D R : Int)
    (hb : (b : Int) = sourceP a d + rawBeta (sectorOf a d) D)
    (he : (e : Int) = 3*sourceQ a d + rawDelta (sectorOf a d) D R)
    (hpar : e%2 = outputParity (sectorOf a d)) :
    affineXY (sectorOf a d) (branchOf b e) D R
      (sourceX a d) (sourceQ a d) (sourceX b e) (sourceQ b e) := by
  have htarget := target_sector_of_parity (sectorOf a d) b e hpar
  simp only [sourceX]
  generalize hs : sectorOf a d = s at hb he hpar htarget ⊢
  by_cases h : e ≤ b
  · simp only [branchOf, if_pos h] at htarget ⊢
    have hp : sourceP b e = (b : Int) - e := by simp [sourceP, h]
    have hq : sourceQ b e = (e : Int) := by simp [sourceQ, h]
    simp only [affineXY, htarget, hp, hq]
    cases s <;> simp [rawBeta, rawDelta, corrC, corrF, centeredConstant, nextSector] at hb he ⊢ <;> omega
  · simp only [branchOf, if_neg h] at htarget ⊢
    have hp : sourceP b e = (e : Int) - b := by simp [sourceP, h]
    have hq : sourceQ b e = (b : Int) := by simp [sourceQ, h]
    simp only [affineXY, htarget, hp, hq]
    cases s <;> simp [rawBeta, rawDelta, corrC, corrF, centeredConstant, nextSector] at hb he ⊢ <;> omega

theorem residual_of_affine (s : Sector) (br : Branch) (D R x q xp qp : Int)
    (h : affineXY s br D R x q xp qp) : physicalResidual s br D R x xp qp := by
  cases br <;> simp [affineXY, physicalResidual, physicalKappa] at h ⊢ <;> omega

/-- Exact correction envelopes in the actual centered residual coordinate. -/
theorem physical_correction_bounds (s : Sector) (br : Branch) (ell D R : Int)
    (hDlo : -ell ≤ D) (hDhi : D ≤ ell+1)
    (hRlo : 0 ≤ R) (hRhi : R ≤ ell) :
    -(10*ell+44) ≤ physicalKappa s br D R ∧
      physicalKappa s br D R ≤ 10*ell+44 := by
  cases s <;> cases br <;> simp [physicalKappa, corrC, corrF] <;> omega

theorem physical_correction_inside_buffer (s : Sector) (br : Branch) (ell D R P : Int)
    (hDlo : -ell ≤ D) (hDhi : D ≤ ell+1)
    (hRlo : 0 ≤ R) (hRhi : R ≤ ell)
    (hP : centeredYBufferWidth ell < P) :
    -P < physicalKappa s br D R ∧ physicalKappa s br D R < P := by
  have h := physical_correction_bounds s br ell D R hDlo hDhi hRlo hRhi
  dsimp [centeredYBufferWidth] at hP
  omega

/-- The original four-sector high-level transition supplies a successful
full drain, the exact unsorted output counters, the target parity and the
uniform depth bounds. No assumption on the sign of the old gap is used. -/
theorem source_counter_package (a d ell : Nat)
    (hcone : newAffineCone a d) (hpow : min a d + 3 < 3^ell) :
    ∃ b e : Nat, ∃ D R : Int,
      highLevelNext (.D a d) = some (.D b e) ∧
      -(ell : Int) ≤ D ∧ D ≤ (ell : Int)+1 ∧ 0 ≤ R ∧ R ≤ (ell : Int) ∧
      (b : Int) = sourceP a d + rawBeta (sectorOf a d) D ∧
      (e : Int) = 3*sourceQ a d + rawDelta (sectorOf a d) D R ∧
      e%2 = outputParity (sectorOf a d) := by
  rcases hcone with h | h | h | h
  · rcases h with ⟨hd,hbranch,hbudget⟩
    have hside : d ≤ a := by omega
    rw [Nat.min_eq_right hside] at hpow
    obtain ⟨b,e,hdrain⟩ := drainB_safe_ones (d+3) (a-d-5) 5 hbudget
    obtain ⟨R,hR,hDlo,hDhi,hweight⟩ :=
      drainB_depth_package ell (a-d-5) (d+3) 5 b e hbudget hpow hdrain
    refine ⟨b,e,((a-d-5 : Nat) : Int)-(b : Int),(R : Int),?_,hDlo,hDhi,by omega,by omega,?_,?_,?_⟩
    · rw [highLevelNext]
      have h0 : a ≠ 0 := by omega
      simp only [if_neg h0, if_pos (And.intro hd hbranch)]
      exact hdrain
    · simp [sourceP, sectorOf, hside, hd, rawBeta]
      omega
    · simp [sourceQ, sectorOf, hside, hd, rawDelta]
      omega
    · simp [sectorOf, hside, hd, outputParity]
      omega
  · rcases h with ⟨hd,hbranch,hbudget⟩
    have hside : d ≤ a := by omega
    rw [Nat.min_eq_right hside] at hpow
    obtain ⟨b,e,hdrain⟩ := drainB_safe_ones (d+2) (a-d-2) 2 hbudget
    obtain ⟨R,hR,hDlo,hDhi,hweight⟩ :=
      drainB_depth_package ell (a-d-2) (d+2) 2 b e hbudget (by omega) hdrain
    refine ⟨b,e,((a-d-2 : Nat) : Int)-(b : Int),(R : Int),?_,hDlo,hDhi,by omega,by omega,?_,?_,?_⟩
    · rw [highLevelNext]
      have h0 : a ≠ 0 := by omega
      have h1 : ¬(d%2=1 ∧ a≥d+5) := by omega
      simp only [if_neg h0, if_neg h1, if_pos (And.intro hd hbranch)]
      exact hdrain
    · simp [sourceP, sectorOf, hside, hd, rawBeta]
      omega
    · simp [sourceQ, sectorOf, hside, hd, rawDelta]
      omega
    · simp [sectorOf, hside, hd, outputParity]
      omega
  · rcases h with ⟨ha,he,hside,hd,hbudget⟩
    have hnot : ¬ d ≤ a := by omega
    rw [Nat.min_eq_left hside] at hpow
    obtain ⟨b,e,hdrain⟩ := drainB_safe_ones (a-1) (d+4-a) 3 hbudget
    obtain ⟨R,hR,hDlo,hDhi,hweight⟩ :=
      drainB_depth_package ell (d+4-a) (a-1) 3 b e hbudget (by omega) hdrain
    refine ⟨b,e,((d+4-a : Nat) : Int)-(b : Int),(R : Int),?_,hDlo,hDhi,by omega,by omega,?_,?_,?_⟩
    · rw [highLevelNext]
      have h0 : a ≠ 0 := by omega
      have h1 : ¬(d%2=1 ∧ a≥d+5) := by omega
      have h2 : ¬(d%2=0 ∧ a≥d+3) := by omega
      have h3 : a%2 ≠ 1 := by omega
      have h4 : a ≠ d+2 := by omega
      simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos hd]
      exact hdrain
    · simp [sourceP, sectorOf, hnot, hd, rawBeta]
      omega
    · simp [sourceQ, sectorOf, hnot, hd, rawDelta]
      omega
    · simp [sectorOf, hnot, hd, outputParity]
      omega
  · rcases h with ⟨ha,he,hside,hd,hbudget⟩
    have hstrict : a+2 ≤ d := by
      by_cases h : a+2 ≤ d
      · exact h
      · have heq : d=a := by omega
        rw [heq, show a+1-a=1 by omega] at hbudget
        simp [ternaryOnes] at hbudget
        omega
    have hnot : ¬ d ≤ a := by omega
    rw [Nat.min_eq_left hside] at hpow
    let k := (d-a-2)/2
    have hdecomp : d=a+2+2*k := by dsimp [k]; omega
    have hexp : d+1-a=2*k+3 := by omega
    rw [hexp] at hbudget
    obtain ⟨b,e,hhigh,hdrain⟩ := rightEvenBundledBase a k ha he hbudget
    obtain ⟨R,hR,hDlo,hDhi,hweight⟩ :=
      drainB_depth_package ell (2*k+3) (a+1) 0 b e (by omega) (by omega) hdrain
    refine ⟨b,e,((2*k+3 : Nat) : Int)-(b : Int),(R : Int),?_,hDlo,hDhi,by omega,by omega,?_,?_,?_⟩
    · rw [hdecomp]
      exact hhigh
    · simp [sourceP, sectorOf, hnot, hd, rawBeta]
      omega
    · simp [sourceQ, sectorOf, hnot, hd, rawDelta]
      omega
    · simp [sectorOf, hnot, hd, outputParity]
      omega

/-- Complete one-step source-connected affine and centered-residual interface.
The remaining all-time obligation is to preserve cone membership from the
actual blank root. This theorem does not assert that preservation. -/
theorem source_centered_affine_step (a d ell : Nat)
    (hcone : newAffineCone a d) (hpow : min a d+3 < 3^ell) :
    ∃ b e : Nat, ∃ D R : Int,
      highLevelNext (.D a d) = some (.D b e) ∧
      -(ell : Int) ≤ D ∧ D ≤ (ell : Int)+1 ∧ 0 ≤ R ∧ R ≤ (ell : Int) ∧
      sectorOf b e = nextSector (sectorOf a d) (branchOf b e) ∧
      affineXY (sectorOf a d) (branchOf b e) D R
        (sourceX a d) (sourceQ a d) (sourceX b e) (sourceQ b e) ∧
      physicalResidual (sectorOf a d) (branchOf b e) D R
        (sourceX a d) (sourceX b e) (sourceQ b e) ∧
      -(10*(ell : Int)+44) ≤ physicalKappa (sectorOf a d) (branchOf b e) D R ∧
      physicalKappa (sectorOf a d) (branchOf b e) D R ≤ 10*(ell : Int)+44 := by
  obtain ⟨b,e,D,R,hnext,hDlo,hDhi,hRlo,hRhi,hb,he,hpar⟩ :=
    source_counter_package a d ell hcone hpow
  have hxy := counters_affine a d b e D R hb he hpar
  have hres := residual_of_affine (sectorOf a d) (branchOf b e) D R
    (sourceX a d) (sourceQ a d) (sourceX b e) (sourceQ b e) hxy
  have hk := physical_correction_bounds (sectorOf a d) (branchOf b e)
    ell D R hDlo hDhi hRlo hRhi
  exact ⟨b,e,D,R,hnext,hDlo,hDhi,hRlo,hRhi,
    target_sector_of_parity (sectorOf a d) b e hpar,hxy,hres,hk.1,hk.2⟩

#print axioms counters_affine
#print axioms physical_correction_bounds
#print axioms source_counter_package
#print axioms source_centered_affine_step
end BB6.Agent27CenteredYPhysicalSource
