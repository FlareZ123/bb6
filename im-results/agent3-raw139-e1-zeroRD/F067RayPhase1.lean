/- Adapted from pinned Google DeepMind cryptids 3647718b5df22e1a61462dec0376bd204526285a,
Apache-2.0; counted native-ray implementation. -/
import F067RayRLE
open BB6BlockFAR
namespace BB6.Agent3F067
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def midPrefixRLE : RLEStack :=
  [ (0, 2819), (12, 1), (0, 2), (3, 1), (0, 4), (1398, 1), (0, 3), (6, 1),
    (0, 3), (345, 1), (0, 3), (6, 1), (0, 3), (81, 1), (0, 3), (6, 1),
    (0, 3), (15, 1), (0, 3), (3, 1), (0, 59107), (6, 1), (0, 883), (6, 1),
    (0, 47), (12, 1), (0, 2), (3, 1), (0, 4), (12, 1), (0, 3), (3, 1),
    (0, 203), (6, 1), (0, 54), (3, 1), (0, 3), (3, 2), (0, 7) ]

def midPrefix : List Nat := evalRLE midPrefixRLE

def bodyStack (Z b1 : Nat) : List Nat :=
  0 :: 3 :: (List.replicate Z 0 ++ (6 :: (midPrefix ++ [b1, 2])))

def bodyStackRLE (Z b1 : Nat) : RLEStack :=
  pushRun 0 1 (pushRun 3 1 (pushRun 0 Z (pushRun 6 1
    (midPrefixRLE ++ [(b1, 1), (2, 1)]))))

theorem evalRLE_bodyStackRLE (Z b1 : Nat) :
    evalRLE (bodyStackRLE Z b1) = bodyStack Z b1 := by
  simp [bodyStackRLE, bodyStack, midPrefix, evalRLE_pushRun, evalRLE_append, evalRLE]

def ksInitOut : List Nat :=
  [30758225, 7689554, 1922386, 480594, 120146, 30034, 7506, 1874, 466, 114, 26, 4]

def expectedPhase1L : RLEStack :=
  pushRun 0 1 (wrapTowerA0OutRLE ksInitOut (bodyStackRLE 56233 3))

theorem evalRLE_expectedPhase1L :
    evalRLE expectedPhase1L = 0 :: TowerA0Out ksInitOut (bodyStack 56233 3) := by
  simp [expectedPhase1L, evalRLE_pushRun, evalRLE_wrapTowerA0OutRLE, evalRLE_bodyStackRLE]


def tryJumpPhase1 (mode : StackMode) (L R : RLEStack) : Option (Nat × RLEStack) :=
  if mode == .F && isSingleVal 5 R then
    match popOne L with
    | none => none
    | some (v0, S_rle) =>
      match v0 with
      | 0 =>
        let p := peelA3Loop 35 [] S_rle
        match p.1 with
        | [] => none
        | k₀ :: ks₀ =>
          match runSubSim 100 false false p.2 with
          | .stepped c S'_inner =>
            some (c + F067Cost.g (k₀ :: ks₀), pushRun 0 1 (wrapTowerA3RLE (stepTowerAt 2 (k₀ :: ks₀)) S'_inner))
          | .halted _ => none
          | .abort => none
      | _ + 1 => none
  else none

theorem tryJumpPhase1_sound {mode : StackMode} {L R L' : RLEStack} {c : Nat}
    (h : tryJumpPhase1 mode L R = some (c,L')) :
    (evalStackCfg mode (evalRLE L) (evalRLE R)) [target_tm]⊢^{c}
    (cfg_F (evalRLE L') [5]) := by
  unfold tryJumpPhase1 at h
  split at h <;> rename_i hmode <;> try contradiction
  simp only [Bool.and_eq_true, beq_iff_eq] at hmode
  rcases hmode with ⟨rfl, hR5⟩
  cases hpop : popOne L with
  | none => rw [hpop] at h; simp at h
  | some vp =>
    rcases vp with ⟨v0, S_rle⟩
    rw [hpop] at h
    cases v0 with
    | succ _ => simp at h
    | zero =>
      dsimp at h
      have hpeel : TowerA3 (peelA3Loop 35 [] S_rle).1 (evalRLE (peelA3Loop 35 [] S_rle).2) =
          evalRLE S_rle := evalRLE_peelA3Loop 35 [] S_rle
      cases hks : (peelA3Loop 35 [] S_rle).1 with
      | nil => rw [hks] at h; simp at h
      | cons k₀ ks₀ =>
        rw [hks] at h hpeel
        dsimp at h
        cases hsim : runSubSim 100 false false (peelA3Loop 35 [] S_rle).2 with
        | stepped cost S'_inner =>
          rw [hsim] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl,rfl⟩
          rw [evalStackCfg_F, evalRLE_popOne_some hpop, evalRLE_isSingleVal hR5, ← hpeel]
          simpa [TopStep, evalRLE_pushRun, evalRLE_wrapTowerA3RLE] using
            towerStep (k₀ :: ks₀) (List.cons_ne_nil k₀ ks₀) (runSubSim_sound_closed hsim)
        | halted => rw [hsim] at h; simp at h
        | abort => rw [hsim] at h; simp at h

def stepPhase1 (mode : StackMode) (L R : RLEStack) : GenStepResult :=
  match tryJumpPhase1 mode L R with
  | some (c,L') => .stepped c .F L' [(5,1)]
  | none => stepGenRLE false false true mode L R

theorem stepPhase1_sound {mode mode' : StackMode} {L R L' R' : RLEStack} {c : Nat}
    (h : stepPhase1 mode L R = .stepped c mode' L' R') :
    (evalStackCfg mode (evalRLE L) (evalRLE R)) [target_tm]⊢^{c}
    (evalStackCfg mode' (evalRLE L') (evalRLE R')) := by
  unfold stepPhase1 at h
  cases hj : tryJumpPhase1 mode L R with
  | some p =>
    rcases p with ⟨d,Lj⟩
    rw [hj] at h
    simp only [GenStepResult.stepped.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact tryJumpPhase1_sound hj
  | none =>
    rw [hj] at h
    have hs := stepGenRLE_sound_step [] [] h
    simpa [evalRLEWith, tailFor] using hs

def runPhase1Steps : Nat → StackMode → RLEStack → RLEStack → GenStepResult
  | 0, m, L, R => .stepped 0 m L R
  | n + 1, m, L, R =>
    match stepPhase1 m L R with
    | .stepped c m' L' R' => addGenCost c (runPhase1Steps n m' L' R')
    | .halted => .halted
    | .abort => .abort

theorem runPhase1Steps_sound : ∀ {n : Nat} {m m' : StackMode} {L R L' R' : RLEStack} {c : Nat},
    runPhase1Steps n m L R = .stepped c m' L' R' →
    (evalStackCfg m (evalRLE L) (evalRLE R)) [target_tm]⊢^{c}
    (evalStackCfg m' (evalRLE L') (evalRLE R'))
  | 0, _, _, _, _, _, _, _, h => by
    simp only [runPhase1Steps, GenStepResult.stepped.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rfl
  | n + 1, m, m', L, R, L', R', c, h => by
    unfold runPhase1Steps at h
    cases ht : stepPhase1 m L R with
    | stepped d m₁ L₁ R₁ =>
      rw [ht] at h
      dsimp only at h
      cases hr : runPhase1Steps n m₁ L₁ R₁ with
      | stepped e m₂ L₂ R₂ =>
        rw [hr] at h
        simp only [addGenCost, GenStepResult.stepped.injEq] at h
        rcases h with ⟨rfl,rfl,rfl,rfl⟩
        exact ReachesIn.trans (stepPhase1_sound ht) (runPhase1Steps_sound hr)
      | halted => rw [hr] at h; simp [addGenCost] at h
      | abort => rw [hr] at h; simp [addGenCost] at h
    | halted => rw [ht] at h; simp at h
    | abort => rw [ht] at h; simp at h

def absorbAll (xs ks : List Nat) : Nat × List Nat :=
  match xs with
  | [] => (0,ks)
  | x::xs => let (c,ks') := absorbAll xs (F067Cost.absorb x ks); (F067Cost.absorbCost x ks+c,ks')

theorem absorbAll_sound (xs ks S : List Nat) :
    TopStep (absorbAll xs ks).1 (TowerA3 ks (TowerA0Out xs S)) (TowerA3 (absorbAll xs ks).2 S) := by
  induction xs generalizing ks S with
  | nil => rfl
  | cons x xs ih =>
    have h1 := F067Cost.tower_absorb countedAlgebra x ks (TowerA0Out xs S)
    have h2 := ih (F067Cost.absorb x ks) S
    simp only [← tower_eq] at h1
    exact ReachesIn.trans h1 h2

#print axioms runPhase1Steps_sound
#print axioms absorbAll_sound
end BB6.Agent3F067
