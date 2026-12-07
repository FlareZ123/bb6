import BusyBeaver.BB6.Accelerations.OdometerReduction.M_1RB0LE_0LC0RA_1LE0RD_0RBHHH_0LF0LD_1LA0LF.Proof

open Mathlib Relation Nat Turing BusyBeaver
open scoped BusyBeaver.ProofKit
open BusyBeaver.M_1RB0LE_0LC0RA_1LE0RD_0RBHHH_0LF0LD_1LA0LF

namespace H117Extended
local notation "zB" => ListBlank (Fin 2)
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

-- The old R guard omits 11.  State E is a second outward-facing
-- hub, with the very same right-odometer encoding and separator.
def cfg_E (l : List OdomTok) (r : zB) : Cfg (Fin 2) (Fin 6) :=
  evalOdomR .rightOdom 4 [1] (encOdom l) r

theorem r110 (l : List OdomTok) (r : zB) :
    (cfg_R l ((1 : Fin 2) >> 1 >> 0 >> r)) [target_tm]⊢⁺ cfg_E (.L2 :: l) r := by
  simp only [cfg_R, cfg_E, state_R, evalOdomR, encOdom, odomWord, ListBlank.append, z00]
  execute

theorem e1010 (l : List OdomTok) (r : zB) :
    (cfg_E l ((1 : Fin 2) >> 0 >> 1 >> 0 >> r)) [target_tm]⊢⁺ cfg_E (.L1 :: l) r := by
  simp only [cfg_E, evalOdomR, encOdom, odomWord, ListBlank.append, z00]
  execute

theorem e000 (l : List OdomTok) (r : zB) :
    (cfg_E l ((0 : Fin 2) >> 0 >> 0 >> r)) [target_tm]⊢⁺
      cfg_R l ((0 : Fin 2) >> 0 >> 1 >> r) := by
  simp only [cfg_E, cfg_R, state_R, evalOdomR, encOdom, odomWord, ListBlank.append, z00]
  execute

theorem e010 (l : List OdomTok) (r : zB) :
    (cfg_E l ((0 : Fin 2) >> 1 >> 0 >> r)) [target_tm]⊢⁺ cfg_R (.L2 :: l) r := by
  simp only [cfg_E, cfg_R, state_R, evalOdomR, encOdom, odomWord, ListBlank.append, z00]
  execute

theorem e1000 (l : List OdomTok) (r : zB) :
    (cfg_E l ((1 : Fin 2) >> 0 >> 0 >> 0 >> r)) [target_tm]⊢⁺ cfg_R (.L1 :: l) r := by
  simp only [cfg_E, cfg_R, state_R, evalOdomR, encOdom, odomWord, ListBlank.append, z00]
  execute

theorem reflectDec (l : List OdomTok) (r : zB) (h : 1 ≤ cap l) :
    (cfg_R l ((0 : Fin 2) >> r)) [target_tm]⊢⁺ cfg_R (dec l) ((1 : Fin 2) >> r) :=
  zPpp (step_R_0 l r) (runHL_dec l _ h)

inductive Phase where
  | H | P | Y | X | N
  deriving DecidableEq, Repr
inductive Token where
  | A | B | Z
  deriving DecidableEq, Repr

def block : Token → List (Fin 2)
  | .A => [1,0,1,0]
  | .B => [1,0,0]
  | .Z => [0,0,0]

def word : List Token → List (Fin 2)
  | [] => []
  | t :: ts => block t ++ word ts

def conf (p : Phase) (l : List OdomTok) (r : zB) : Cfg (Fin 2) (Fin 6) :=
  match p with
  | .H => cfg_R l ((1 : Fin 2) >> 0 >> r)
  | .P => cfg_R l ((0 : Fin 2) >> r)
  | .Y => cfg_E l ((1 : Fin 2) >> 0 >> r)
  | .X => cfg_E l ((0 : Fin 2) >> r)
  | .N => cfg_R l r

-- One token consumed per transition; exactly one new stack token.
-- None is a blocked abstraction, not a claim that the machine halts.
def stackStep (p : Phase) (l : List OdomTok) (t : Token) :
    Option (Phase × List OdomTok) :=
  match p,t with
  | .H,.A => some (.H, .L0 :: l)
  | .H,.B => some (.P, .L0 :: l)
  | .H,.Z => if 2 ≤ cap l then some (.H, dec (.L2 :: l)) else none
  | .P,.A => if 1 ≤ cap l then some (.Y, .L2 :: dec l) else none
  | .P,.B => if 1 ≤ cap l then some (.X, .L2 :: dec l) else none
  | .P,.Z => if 1 ≤ cap l then some (.P, .L2 :: dec l) else none
  | .Y,.A => some (.Y, .L1 :: l)
  | .Y,.B => some (.X, .L1 :: l)
  | .Y,.Z => some (.P, .L1 :: l)
  | .X,.A => some (.H, .L2 :: l)
  | .X,.B => some (.P, .L2 :: l)
  | .X,.Z => if 1 ≤ cap l then some (.N, .L0 :: dec l) else none
  | .N,.A => some (.N, .L0 :: l)
  | .N,.B => some (.N, .L2 :: l)
  | .N,.Z => if 1 ≤ cap l then some (.N, .L2 :: dec l) else none

theorem stackStep_sound (p : Phase) (l : List OdomTok) (t : Token)
    (q : Phase) (k : List OdomTok) (r : zB)
    (h : stackStep p l t = some (q,k)) :
    (conf p l (block t +> r)) [target_tm]⊢⁺ conf q k r := by
  cases p <;> cases t
  case H.A =>
    simp [stackStep] at h
    obtain ⟨rfl,rfl⟩ := h
    exact step_R_1010 l ((1 : Fin 2) >> 0 >> r)
  case H.B =>
    simp [stackStep] at h
    obtain ⟨rfl,rfl⟩ := h
    exact step_R_1010 l ((0 : Fin 2) >> r)
  case H.Z =>
    by_cases hc : 2 ≤ cap l
    · simp [stackStep,hc] at h
      obtain ⟨rfl,rfl⟩ := h
      simpa only [dec_L2] using zPpp (step_R_100 l ((0 : Fin 2) >> 0 >> r))
        (reflectDec (.L2 :: l) ((0 : Fin 2) >> r) (by simp; omega))
    · simp [stackStep,hc] at h
  case P.A =>
    by_cases hc : 1 ≤ cap l
    · simp [stackStep,hc] at h
      obtain ⟨rfl,rfl⟩ := h
      exact zPpp (reflectDec l ((1 : Fin 2) >> 0 >> 1 >> 0 >> r) hc)
        (r110 (dec l) ((1 : Fin 2) >> 0 >> r))
    · simp [stackStep,hc] at h
  case P.B =>
    by_cases hc : 1 ≤ cap l
    · simp [stackStep,hc] at h
      obtain ⟨rfl,rfl⟩ := h
      exact zPpp (reflectDec l ((1 : Fin 2) >> 0 >> 0 >> r) hc)
        (r110 (dec l) ((0 : Fin 2) >> r))
    · simp [stackStep,hc] at h
  case P.Z =>
    by_cases hc : 1 ≤ cap l
    · simp [stackStep,hc] at h
      obtain ⟨rfl,rfl⟩ := h
      exact zPpp (reflectDec l ((0 : Fin 2) >> 0 >> 0 >> r) hc)
        (step_R_100 (dec l) ((0 : Fin 2) >> r))
    · simp [stackStep,hc] at h
  case Y.A =>
    simp [stackStep] at h
    obtain ⟨rfl,rfl⟩ := h
    exact e1010 l ((1 : Fin 2) >> 0 >> r)
  case Y.B =>
    simp [stackStep] at h
    obtain ⟨rfl,rfl⟩ := h
    exact e1010 l ((0 : Fin 2) >> r)
  case Y.Z =>
    simp [stackStep] at h
    obtain ⟨rfl,rfl⟩ := h
    exact e1000 l ((0 : Fin 2) >> r)
  case X.A =>
    simp [stackStep] at h
    obtain ⟨rfl,rfl⟩ := h
    exact e010 l ((1 : Fin 2) >> 0 >> r)
  case X.B =>
    simp [stackStep] at h
    obtain ⟨rfl,rfl⟩ := h
    exact e010 l ((0 : Fin 2) >> r)
  case X.Z =>
    by_cases hc : 1 ≤ cap l
    · simp [stackStep,hc] at h
      obtain ⟨rfl,rfl⟩ := h
      exact zPpp (e000 l ((0 : Fin 2) >> r))
        (zPpp (reflectDec l ((0 : Fin 2) >> 1 >> 0 >> r) hc)
          (step_R_1010 (dec l) r))
    · simp [stackStep,hc] at h
  case N.A =>
    simp [stackStep] at h
    obtain ⟨rfl,rfl⟩ := h
    exact step_R_1010 l r
  case N.B =>
    simp [stackStep] at h
    obtain ⟨rfl,rfl⟩ := h
    exact step_R_100 l r
  case N.Z =>
    by_cases hc : 1 ≤ cap l
    · simp [stackStep,hc] at h
      obtain ⟨rfl,rfl⟩ := h
      exact zPpp (reflectDec l ((0 : Fin 2) >> 0 >> r) hc)
        (step_R_100 (dec l) r)
    · simp [stackStep,hc] at h

-- Finite scan; arbitrary suffix, arbitrary well-formed starting stack.
def scan (p : Phase) (l : List OdomTok) : List Token → Option (Phase × List OdomTok)
  | [] => some (p,l)
  | t :: ts => (stackStep p l t).bind fun (q,k) => scan q k ts

theorem scan_sound (ts : List Token) (p : Phase) (l : List OdomTok)
    (q : Phase) (k : List OdomTok) (r : zB)
    (h : scan p l ts = some (q,k)) :
    (conf p l (word ts +> r)) [target_tm]⊢* conf q k r := by
  induction ts generalizing p l with
  | nil =>
    simp [scan] at h
    obtain ⟨rfl,rfl⟩ := h
    change (conf p l r) [target_tm]⊢* conf p l r
    exists 0
  | cons t ts ih =>
    cases hs : stackStep p l t with
    | none => simp [scan,hs] at h
    | some v =>
      obtain ⟨p',l'⟩ := v
      have hh : scan p' l' ts = some (q,k) := by simpa [scan,hs] using h
      have h₁ := stackStep_sound p l t p' l' (word ts +> r) hs
      have h₂ := ih p' l' hh
      rw [word, append_list_assoc]
      exact zPs (zPsp h₁ h₂)

#print axioms H117Extended.r110
#print axioms H117Extended.e1010
#print axioms H117Extended.e000
#print axioms H117Extended.e010
#print axioms H117Extended.e1000
#print axioms H117Extended.stackStep_sound
#print axioms H117Extended.scan_sound
end H117Extended
