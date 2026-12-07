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
      simpa only [conf,block,ListBlank.append,dec_L2] using zPpp (step_R_100 l ((0 : Fin 2) >> 0 >> r))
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

-- Exact arithmetic quotient: c is capacity, not capacity+1.
def down (c : Nat) : Token := if c % 2 = 0 then .Z else .B

theorem drain_push2 (l : List OdomTok) :
    drain (.L2 :: l) = drain l ++ block (down (cap l)) := by
  simp only [drain,down]
  split <;> rfl

def aStep (p : Phase) (c : Nat) (t : Token) : Option (Phase × Nat × Token) :=
  match p,t with
  | .H,.A => some (.H,2*c+1,.A)
  | .H,.B => some (.P,2*c+1,.A)
  | .H,.Z => if 2 ≤ c then some (.H,c/2-1,down c) else none
  | .P,.A => if 1 ≤ c then some (.Y,(c-1)/2,down (c-1)) else none
  | .P,.B => if 1 ≤ c then some (.X,(c-1)/2,down (c-1)) else none
  | .P,.Z => if 1 ≤ c then some (.P,(c-1)/2,down (c-1)) else none
  | .Y,.A => some (.Y,2*c,.A)
  | .Y,.B => some (.X,2*c,.A)
  | .Y,.Z => some (.P,2*c,.A)
  | .X,.A => some (.H,c/2,down c)
  | .X,.B => some (.P,c/2,down c)
  | .X,.Z => if 1 ≤ c then some (.N,2*(c-1)+1,.A) else none
  | .N,.A => some (.N,2*c+1,.A)
  | .N,.B => some (.N,c/2,down c)
  | .N,.Z => if 1 ≤ c then some (.N,(c-1)/2,down (c-1)) else none

theorem aStep_refine (p : Phase) (l : List OdomTok) (t : Token) :
    match stackStep p l t with
    | none => aStep p (cap l) t = none
    | some (q,k) => ∃ o, aStep p (cap l) t = some (q,cap k,o) ∧
        drain k = drain l ++ block o := by
  cases p <;> cases t
  case H.Z =>
    by_cases hc : 2 ≤ cap l
    · have h2 : 1 ≤ cap (.L2 :: l) := by simp; omega
      simp only [stackStep, aStep, if_pos hc]
      refine ⟨down (cap l), ?_, ?_⟩
      · rw [cap_dec _ h2]
        rfl
      · rw [drain_dec _ h2, drain_push2]
    · simp [stackStep,aStep,hc]
  case P.A =>
    by_cases hc : 1 ≤ cap l
    · simp only [stackStep, aStep, if_pos hc]
      refine ⟨down (cap l-1), ?_, ?_⟩
      · simp only [cap, cap_dec _ hc]
      · rw [drain_push2, drain_dec _ hc, cap_dec _ hc]
    · simp [stackStep,aStep,hc]
  case P.B =>
    by_cases hc : 1 ≤ cap l
    · simp only [stackStep, aStep, if_pos hc]
      refine ⟨down (cap l-1), ?_, ?_⟩
      · simp only [cap, cap_dec _ hc]
      · rw [drain_push2, drain_dec _ hc, cap_dec _ hc]
    · simp [stackStep,aStep,hc]
  case P.Z =>
    by_cases hc : 1 ≤ cap l
    · simp only [stackStep, aStep, if_pos hc]
      refine ⟨down (cap l-1), ?_, ?_⟩
      · simp only [cap, cap_dec _ hc]
      · rw [drain_push2, drain_dec _ hc, cap_dec _ hc]
    · simp [stackStep,aStep,hc]
  case N.Z =>
    by_cases hc : 1 ≤ cap l
    · simp only [stackStep, aStep, if_pos hc]
      refine ⟨down (cap l-1), ?_, ?_⟩
      · simp only [cap, cap_dec _ hc]
      · rw [drain_push2, drain_dec _ hc, cap_dec _ hc]
    · simp [stackStep,aStep,hc]
  case X.Z =>
    by_cases hc : 1 ≤ cap l
    · simp only [stackStep, aStep, if_pos hc]
      refine ⟨.A, ?_, ?_⟩
      · simp only [cap, cap_dec _ hc]
      · simp only [drain, block, drain_dec _ hc]
    · simp [stackStep,aStep,hc]
  case H.A =>
    exact ⟨.A, rfl, rfl⟩
  case H.B =>
    exact ⟨.A, rfl, rfl⟩
  case Y.A =>
    exact ⟨.A, rfl, rfl⟩
  case Y.B =>
    exact ⟨.A, rfl, rfl⟩
  case Y.Z =>
    exact ⟨.A, rfl, rfl⟩
  case N.A =>
    exact ⟨.A, rfl, rfl⟩
  case X.A =>
    exact ⟨down (cap l), rfl, drain_push2 l⟩
  case X.B =>
    exact ⟨down (cap l), rfl, drain_push2 l⟩
  case N.B =>
    exact ⟨down (cap l), rfl, drain_push2 l⟩

def aScan (p : Phase) (c : Nat) : List Token → Option (Phase × Nat × List Token)
  | [] => some (p,c,[])
  | t :: ts => do
    let (q,k,o) ← aStep p c t
    let (q',k',os) ← aScan q k ts
    pure (q',k',o::os)

theorem aScan_refine (ts : List Token) (p : Phase) (l : List OdomTok)
    (q : Phase) (c : Nat) (os : List Token)
    (h : aScan p (cap l) ts = some (q,c,os)) :
    ∃ k, scan p l ts = some (q,k) ∧ cap k = c ∧ drain k = drain l ++ word os := by
  induction ts generalizing p l c os q with
  | nil =>
    simp [aScan] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact ⟨l,rfl,rfl,by simp [word]⟩
  | cons t ts ih =>
    have hspec := aStep_refine p l t
    cases hs : stackStep p l t with
    | none =>
      rw [hs] at hspec
      simp [aScan,hspec] at h
    | some v =>
      obtain ⟨p',l'⟩ := v
      rw [hs] at hspec
      obtain ⟨o,ho,hd⟩ := hspec
      cases ha : aScan p' (cap l') ts with
      | none => simp [aScan,ho,ha] at h
      | some v =>
        obtain ⟨q',c',os'⟩ := v
        simp [aScan,ho,ha] at h
        obtain ⟨rfl,rfl,rfl⟩ := h
        obtain ⟨k,hk,hc,hd'⟩ := ih p' l' q' c' os' ha
        refine ⟨k,?_,hc,?_⟩
        · simp [scan,hs,hk]
        · rw [hd',hd,word,List.append_assoc]

theorem word_append (a b : List Token) : word (a++b) = word a ++ word b := by
  induction a with
  | nil => rfl
  | cons t ts ih => simp [word,ih,List.append_assoc]

theorem blankZ (n : Nat) : word (List.replicate n .Z) +> (default : zB) = default := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,word,append_list_assoc,ih]
    simp [block,ListBlank.append,z00]

theorem cycle_sound (ts os : List Token) (n : Nat)
    (h : aScan .H 0 (ts ++ List.replicate n .Z) = some (.N,0,os)) :
    (conf .H [] (word ts +> default)) [target_tm]⊢⁺
      conf .H [] (word (os ++ [.B]) +> default) := by
  obtain ⟨k,hk,hc,hd⟩ := aScan_refine (ts ++ List.replicate n .Z) .H [] .N 0 os (by simpa only [cap] using h)
  have hz := blankZ n
  have hscan := scan_sound (ts ++ List.replicate n .Z) .H [] .N k (default : zB) hk
  rw [word_append,append_list_assoc,hz] at hscan
  have hstep : (cfg_R k (default : zB)) [target_tm]⊢⁺
      cfg_R [] (drain k +> ((1 : Fin 2) >> (default : zB))) := by
    have h0 := step_R_0 k (default : zB)
    rw [z00] at h0
    exact zPpp h0 (run_drain k _ hc)
  change (conf .H [] (word ts +> default)) [target_tm]⊢* cfg_R k (default : zB) at hscan
  have htotal := zSpp hscan hstep
  rw [hd] at htotal
  simp only [drain,append_list_assoc,ListBlank.append] at htotal
  rw [word_append]
  simp only [word,block,List.append_nil,append_list_assoc,ListBlank.append,z00]
  simpa only [conf] using htotal

#print axioms H117Extended.aStep_refine
#print axioms H117Extended.aScan_refine
#print axioms H117Extended.cycle_sound

end H117Extended
