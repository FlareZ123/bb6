/- Exact terminal-phase cost, with four-number summary instead of tower evaluation. -/
import F067RayPhase2
open BB6BlockFAR
namespace BB6.Agent3F067
open F067Cost BB6.Agent3F067Phase2Cost
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def prependSummary (k : Nat) (a : Summary) : Summary :=
  ⟨28*k+390+4*a.g+6*a.d, 5*k+136+a.g+a.h+a.e,
      56+16*a.d, 10+4*a.d+4*a.e⟩

def prependMany : List Nat → Summary → Summary
  | [], a => a
  | k::ks, a => prependSummary k (prependMany ks a)

theorem summarize_append (p ks : List Nat) :
    summarize (p++ks) = prependMany p (summarize ks) := by
  induction p with
  | nil => rfl
  | cons k p ih =>
    change prependSummary k (summarize (p++ks)) = prependSummary k (prependMany p (summarize ks))
    rw [ih]

def tickSummary (a : Summary) : Summary := ⟨a.g+a.d,a.h+a.e,a.d,a.e⟩

theorem summarize_tick (ks : List Nat) :
    summarize (tick ks) = tickSummary (summarize ks) := by
  change (⟨g (tick ks),h (tick ks),d (tick ks),e (tick ks)⟩ : Summary) = _
  rw [g_tick,h_tick,show d (tick ks)=d ks from d_shift 2 ks,
    show e (tick ks)=e ks from e_shift 2 ks]
  rfl

def runPhase3Count : Nat → RLEStack → Summary → Option Nat
  | 0, _, _ => none
  | fuel+1, s, a =>
    let p := peelA3Loop 35 [] s
    let a' := prependMany p.1 a
    match runSubSim 400 false true p.2 with
    | .stepped c s' => (runPhase3Count fuel s' (tickSummary a')).map (fun d => c+a'.g+d)
    | .halted c => some (c+a'.h)
    | .abort => none

theorem runPhase3Count_sound (fuel : Nat) (s : RLEStack) (ks : List Nat)
    (hne : ks ≠ []) (c : Nat)
    (hc : runPhase3Count fuel s (summarize ks) = some c) :
    ∃ cfg, (cfg_F (0::TowerA3 ks (evalRLE s)) [5]) [target_tm]⊢^{c} cfg ∧
      (step target_tm cfg).isNone := by
  induction fuel generalizing s ks c with
  | zero => simp [runPhase3Count] at hc
  | succ fuel ih =>
    unfold runPhase3Count at hc
    dsimp only at hc
    have hp := evalRLE_peelA3Loop 35 [] s
    cases hpeel : peelA3Loop 35 [] s with
    | mk ps s' =>
      rw [hpeel] at hp hc
      simp only [Prod.fst,Prod.snd] at hp hc
      change TowerA3 ps (evalRLE s') = evalRLE s at hp
      have hne' : ps++ks ≠ [] := by
        intro hn
        exact hne (List.append_eq_nil_iff.mp hn).2
      rw [← hp,← TowerA3_append]
      rw [← summarize_append] at hc
      cases hs : runSubSim 400 false true s' with
      | abort => rw [hs] at hc; contradiction
      | halted d =>
        rw [hs] at hc
        simp only [Option.some.injEq] at hc
        subst c
        exact towerHalt (ps++ks) hne' (runSubSim_sound_halt hs)
      | stepped d t =>
        rw [hs] at hc
        dsimp only at hc
        rw [← summarize_tick] at hc
        cases hr : runPhase3Count fuel t (summarize (tick (ps++ks))) with
        | none => rw [hr] at hc; contradiction
        | some e =>
          rw [hr] at hc
          simp only [Option.map_some,Option.some.injEq] at hc
          subst c
          have h1 := towerStep (ps++ks) hne' (runSubSim_sound_closed hs)
          rw [shift_eq] at h1
          obtain ⟨cfg,h2,hh⟩ := ih t (tick (ps++ks)) (shift_ne_nil 2 hne') e hr
          exact ⟨cfg,ReachesIn.trans h1 h2,hh⟩

#print axioms runPhase3Count_sound
end BB6.Agent3F067
