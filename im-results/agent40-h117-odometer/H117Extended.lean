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


-- Root certificate: 264 odometer / extended-hub transitions from step_init.
-- All steps use the original upstream reachability lemmas or the five
-- source-audited local transition lemmas, never a native-decision oracle.
def seed : List Token := [.A,.A,.A,.A,.A,.A,.Z,.A,.A,.A,.A,.A,.B,.A,.B,.A,.B,.A,.Z,.Z,.A,.Z,.B,.A,.B,.A,.Z,.Z,.B,.B,.B,.Z,.Z,.Z,.B]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem root_seed : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
    conf .H [] (word seed +> default) := by
  have h0 := step_init
  have h1 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [] (([1,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h0 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using zPpp (step_R_0 [] (([0,0,0] : List (Fin 2)) +> (default : zB))) (run_drain [] ((1 : Fin 2) >> (([0,0,0] : List (Fin 2)) +> (default : zB))) (by decide))
  have h2 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0] (([0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h1 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [] (([0,0] : List (Fin 2)) +> (default : zB))
  have h3 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L1] (([1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h2 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L0] (([0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h4 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L1] (([0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h3 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_100 [OdomTok.L1] (([0] : List (Fin 2)) +> (default : zB))
  have h5 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [] (([1,0,1,0,1,0,0,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h4 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using zPpp (step_R_0 [OdomTok.L2,OdomTok.L1] (([0,0,0] : List (Fin 2)) +> (default : zB))) (run_drain [OdomTok.L2,OdomTok.L1] ((1 : Fin 2) >> (([0,0,0] : List (Fin 2)) +> (default : zB))) (by decide))
  have h6 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0] (([1,0,0,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h5 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [] (([1,0,0,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h7 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L0] (([0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h6 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_100 [OdomTok.L0] (([0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h8 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [] (([1,0,1,0,1,0,1,0,0,1,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h7 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using zPpp (step_R_0 [OdomTok.L2,OdomTok.L0] (([0,1,0,0,0] : List (Fin 2)) +> (default : zB))) (run_drain [OdomTok.L2,OdomTok.L0] ((1 : Fin 2) >> (([0,1,0,0,0] : List (Fin 2)) +> (default : zB))) (by decide))
  have h9 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0] (([1,0,1,0,0,1,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h8 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [] (([1,0,1,0,0,1,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h10 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L0] (([0,1,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h9 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [OdomTok.L0] (([0,1,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h11 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L1,OdomTok.L0] (([1,1,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h10 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L0,OdomTok.L0] (([1,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h12 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_E [OdomTok.L2,OdomTok.L1,OdomTok.L0] (([1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h11 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using r110 [OdomTok.L1,OdomTok.L0] (([1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h13 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0] (([] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h12 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using e1000 [OdomTok.L2,OdomTok.L1,OdomTok.L0] (([] : List (Fin 2)) +> (default : zB))
  have h14 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1] (([1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h13 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0] (([0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h15 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1] (([0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h14 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_100 [OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1] (([0] : List (Fin 2)) +> (default : zB))
  have h16 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [] (([1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h15 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using zPpp (step_R_0 [OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1] (([0,0,0] : List (Fin 2)) +> (default : zB))) (run_drain [OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1] ((1 : Fin 2) >> (([0,0,0] : List (Fin 2)) +> (default : zB))) (by decide))
  have h17 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0] (([1,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h16 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [] (([1,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h18 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L0] (([1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h17 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [OdomTok.L0] (([1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h19 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L0,OdomTok.L0] (([0,0,1,0,1,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h18 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_100 [OdomTok.L0,OdomTok.L0] (([0,0,1,0,1,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h20 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L0,OdomTok.L1] (([1,0,1,0,1,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h19 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L2,OdomTok.L0,OdomTok.L0] (([0,1,0,1,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h21 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1] (([1,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h20 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [OdomTok.L2,OdomTok.L0,OdomTok.L1] (([1,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h22 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1] (([0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h21 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1] (([0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h23 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1] (([1,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h22 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1] (([1,0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h24 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_E [OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1] (([0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h23 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using r110 [OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1] (([0,0] : List (Fin 2)) +> (default : zB))
  have h25 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1] (([0,0,1,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h24 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using e000 [OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1] (([0] : List (Fin 2)) +> (default : zB))
  have h26 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L1] (([1,0,1,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h25 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1] (([0,1,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h27 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L1] (([] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h26 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L1] (([] : List (Fin 2)) +> (default : zB))
  have h28 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L1] (([1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h27 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L1] (([0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h29 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L1] (([0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h28 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_100 [OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L1] (([0] : List (Fin 2)) +> (default : zB))
  have h30 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [] (([1,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h29 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using zPpp (step_R_0 [OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L1] (([0,0,0] : List (Fin 2)) +> (default : zB))) (run_drain [OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L1] ((1 : Fin 2) >> (([0,0,0] : List (Fin 2)) +> (default : zB))) (by decide))
  have h31 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0] (([1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h30 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [] (([1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h32 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L0] (([1,0,1,0,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h31 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [OdomTok.L0] (([1,0,1,0,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h33 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h32 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [OdomTok.L0,OdomTok.L0] (([0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h34 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L1,OdomTok.L0,OdomTok.L0] (([1,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h33 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h35 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_E [OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h34 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using r110 [OdomTok.L1,OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h36 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_E [OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([1,0,0,0,0,1,0,1,0,0,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h35 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using e1010 [OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([1,0,0,0,0,1,0,1,0,0,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h37 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L1,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([0,1,0,1,0,0,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h36 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using e1000 [OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([0,1,0,1,0,0,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h38 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0] (([1,1,0,1,0,0,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h37 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L1,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([1,0,1,0,0,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h39 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_E [OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0] (([1,0,0,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h38 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using r110 [OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0] (([1,0,0,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h40 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0] (([0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h39 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using e1000 [OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0] (([0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h41 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0] (([1,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h40 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0] (([1,0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h42 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_E [OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0] (([0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h41 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using r110 [OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0] (([0,0] : List (Fin 2)) +> (default : zB))
  have h43 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0] (([0,0,1,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h42 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using e000 [OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0] (([0] : List (Fin 2)) +> (default : zB))
  have h44 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L1] (([1,0,1,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h43 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0] (([0,1,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h45 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L1] (([] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h44 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L1] (([] : List (Fin 2)) +> (default : zB))
  have h46 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L1] (([1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h45 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L1] (([0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h47 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L1] (([0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h46 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_100 [OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L1] (([0] : List (Fin 2)) +> (default : zB))
  have h48 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L1] (([1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h47 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L1] (([0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h49 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L1] (([0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h48 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_100 [OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L1] (([0] : List (Fin 2)) +> (default : zB))
  have h50 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L1] (([1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h49 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L1] (([0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h51 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L1] (([0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h50 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_100 [OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L1] (([0] : List (Fin 2)) +> (default : zB))
  have h52 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [] (([1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h51 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using zPpp (step_R_0 [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L1] (([0,0,0] : List (Fin 2)) +> (default : zB))) (run_drain [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L1] ((1 : Fin 2) >> (([0,0,0] : List (Fin 2)) +> (default : zB))) (by decide))
  have h53 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0] (([1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h52 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [] (([1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h54 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,0,0,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h53 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [OdomTok.L0] (([1,0,1,0,1,0,0,0,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h55 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,0,0,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h54 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [OdomTok.L0,OdomTok.L0] (([1,0,0,0,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h56 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h55 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_100 [OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h57 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0] (([1,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h56 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h58 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0] (([1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h57 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0] (([1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h59 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0] (([1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h58 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0] (([1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h60 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0] (([0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h59 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0] (([0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h61 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0] (([1,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h60 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0] (([1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h62 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_E [OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0] (([1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h61 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using r110 [OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0] (([1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h63 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_E [OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0] (([0,1,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h62 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using e1010 [OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0] (([0,1,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h64 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0] (([1,0,0,0,0,0,0,0,0,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h63 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using e010 [OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0] (([1,0,0,0,0,0,0,0,0,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h65 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0] (([0,0,0,0,0,0,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h64 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_100 [OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0] (([0,0,0,0,0,0,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h66 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0] (([1,0,0,0,0,0,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h65 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0] (([0,0,0,0,0,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h67 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0] (([0,0,0,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h66 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_100 [OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0] (([0,0,0,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h68 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L1] (([1,0,0,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h67 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0] (([0,0,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h69 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L1] (([0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h68 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_100 [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L1] (([0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h70 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [] (([1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h69 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using zPpp (step_R_0 [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L1] (([0,1,0,0,0] : List (Fin 2)) +> (default : zB))) (run_drain [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L1] ((1 : Fin 2) >> (([0,1,0,0,0] : List (Fin 2)) +> (default : zB))) (by decide))
  have h71 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0] (([1,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h70 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [] (([1,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h72 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h71 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [OdomTok.L0] (([1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h73 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h72 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [OdomTok.L0,OdomTok.L0] (([1,0,1,0,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h74 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h73 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h75 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h74 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h76 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_E [OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h75 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using r110 [OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h77 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_E [OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h76 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using e1010 [OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h78 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_E [OdomTok.L1,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,0,0,0,1,0,1,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h77 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using e1010 [OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,0,0,0,1,0,1,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h79 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L1,OdomTok.L1,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,1,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h78 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using e1000 [OdomTok.L1,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,1,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h80 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([1,1,0,1,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h79 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L1,OdomTok.L1,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h81 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_E [OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([1,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h80 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using r110 [OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([1,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h82 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([0,1,0,0,0,0,0,1,0,0,1,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h81 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using e1000 [OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([0,1,0,0,0,0,0,1,0,0,1,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h83 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([1,1,0,0,0,0,0,1,0,0,1,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h82 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([1,0,0,0,0,0,1,0,0,1,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h84 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_E [OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([0,0,0,0,1,0,0,1,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h83 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using r110 [OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([0,0,0,0,1,0,0,1,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h85 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([0,0,1,0,1,0,0,1,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h84 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using e000 [OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([0,1,0,0,1,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h86 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,0,1,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h85 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([0,1,0,1,0,0,1,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h87 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([1,0,0,1,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h86 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([1,0,0,1,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h88 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([1,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h87 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_100 [OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([1,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h89 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h88 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([0,0] : List (Fin 2)) +> (default : zB))
  have h90 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h89 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h91 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h90 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_100 [OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([0] : List (Fin 2)) +> (default : zB))
  have h92 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h91 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h93 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h92 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_100 [OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([0] : List (Fin 2)) +> (default : zB))
  have h94 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0] (([1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h93 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h95 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0] (([0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h94 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_100 [OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0] (([0] : List (Fin 2)) +> (default : zB))
  have h96 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L1,OdomTok.L0] (([1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h95 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0] (([0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h97 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L1,OdomTok.L0] (([0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h96 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_100 [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L1,OdomTok.L0] (([0] : List (Fin 2)) +> (default : zB))
  have h98 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L1] (([1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h97 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L1,OdomTok.L0] (([0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h99 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L1] (([0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h98 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_100 [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L1] (([0] : List (Fin 2)) +> (default : zB))
  have h100 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [] (([1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h99 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using zPpp (step_R_0 [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L1] (([0,0,0] : List (Fin 2)) +> (default : zB))) (run_drain [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L1] ((1 : Fin 2) >> (([0,0,0] : List (Fin 2)) +> (default : zB))) (by decide))
  have h101 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0] (([1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h100 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [] (([1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h102 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h101 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [OdomTok.L0] (([1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h103 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,0,0,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h102 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,0,0,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h104 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,0,0,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h103 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,0,0,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h105 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h104 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_100 [OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h106 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h105 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h107 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h106 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h108 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h107 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h109 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h108 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h110 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h109 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h111 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([1,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h110 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h112 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_E [OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h111 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using r110 [OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h113 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_E [OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h112 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using e1010 [OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h114 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h113 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using e010 [OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h115 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([0,1,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h114 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([0,1,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h116 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([1,1,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h115 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([1,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h117 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_E [OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([1,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h116 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using r110 [OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([1,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h118 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h117 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using e1000 [OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h119 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([1,0,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h118 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([0,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h120 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h119 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_100 [OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h121 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([1,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h120 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h122 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_E [OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h121 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using r110 [OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h123 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([0,0,1,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h122 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using e000 [OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h124 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h123 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([0,1,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h125 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h124 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h126 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h125 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_100 [OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h127 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h126 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_100 [OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([0] : List (Fin 2)) +> (default : zB))
  have h128 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L0] (([1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h127 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h129 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L0] (([0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h128 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_100 [OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L0] (([0] : List (Fin 2)) +> (default : zB))
  have h130 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L1,OdomTok.L0] (([1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h129 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L0] (([0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h131 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L1,OdomTok.L0] (([0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h130 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_100 [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L1,OdomTok.L0] (([0] : List (Fin 2)) +> (default : zB))
  have h132 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L1] (([1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h131 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L1,OdomTok.L0] (([0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h133 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L1] (([0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h132 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_100 [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L1] (([0] : List (Fin 2)) +> (default : zB))
  have h134 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [] (([1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h133 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using zPpp (step_R_0 [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L1] (([0,0,0] : List (Fin 2)) +> (default : zB))) (run_drain [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L1] ((1 : Fin 2) >> (([0,0,0] : List (Fin 2)) +> (default : zB))) (by decide))
  have h135 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0] (([1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h134 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [] (([1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h136 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h135 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [OdomTok.L0] (([1,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h137 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h136 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h138 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h137 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h139 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h138 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h140 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h139 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h141 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_E [OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h140 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using r110 [OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h142 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_E [OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h141 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using e1010 [OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h143 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_E [OdomTok.L1,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h142 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using e1010 [OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h144 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_E [OdomTok.L1,OdomTok.L1,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h143 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using e1010 [OdomTok.L1,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h145 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L1,OdomTok.L1,OdomTok.L1,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h144 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using e1000 [OdomTok.L1,OdomTok.L1,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h146 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h145 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L1,OdomTok.L1,OdomTok.L1,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h147 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_E [OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h146 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using r110 [OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h148 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h147 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using e1000 [OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h149 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h148 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h150 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_E [OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h149 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using r110 [OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h151 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h150 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using e1000 [OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h152 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h151 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h153 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_E [OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h152 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using r110 [OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h154 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_E [OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h153 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using e1010 [OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h155 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,1,0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h154 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using e010 [OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,1,0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h156 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,1,0,1,0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h155 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h157 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_E [OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h156 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using r110 [OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h158 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_E [OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h157 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using e1010 [OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h159 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h158 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using e010 [OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h160 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h159 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h161 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_E [OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h160 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using r110 [OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,0,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h162 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,0,1,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h161 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using e000 [OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h163 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h162 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h164 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h163 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h165 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h164 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_100 [OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h166 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h165 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_100 [OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([0] : List (Fin 2)) +> (default : zB))
  have h167 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h166 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h168 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h167 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_100 [OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([0] : List (Fin 2)) +> (default : zB))
  have h169 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0] (([1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h168 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h170 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0] (([0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h169 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_100 [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0] (([0] : List (Fin 2)) +> (default : zB))
  have h171 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L1] (([1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h170 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0] (([0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h172 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L1] (([0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h171 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_100 [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L1] (([0] : List (Fin 2)) +> (default : zB))
  have h173 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [] (([1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h172 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using zPpp (step_R_0 [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L1] (([0,0,0] : List (Fin 2)) +> (default : zB))) (run_drain [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L1] ((1 : Fin 2) >> (([0,0,0] : List (Fin 2)) +> (default : zB))) (by decide))
  have h174 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0] (([1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h173 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [] (([1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h175 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h174 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [OdomTok.L0] (([1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h176 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h175 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h177 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,0,0,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h176 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,0,0,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h178 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,0,0,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h177 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,0,0,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h179 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h178 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_100 [OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h180 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h179 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h181 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h180 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h182 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h181 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h183 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h182 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h184 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h183 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h185 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h184 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h186 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h185 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h187 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_E [OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h186 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using r110 [OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h188 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_E [OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h187 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using e1010 [OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h189 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h188 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using e010 [OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h190 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,1,0,0,0,0,0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h189 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,1,0,0,0,0,0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h191 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,1,0,1,0,0,0,0,0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h190 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,0,0,0,0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h192 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_E [OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,0,0,0,0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h191 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using r110 [OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,0,0,0,0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h193 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h192 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using e1000 [OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h194 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h193 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h195 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,1,0,0,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h194 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_100 [OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,1,0,0,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h196 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,1,0,1,0,0,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h195 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,0,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h197 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_E [OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,0,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h196 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using r110 [OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,0,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h198 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h197 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using e1000 [OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h199 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,1,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h198 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h200 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_E [OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h199 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using r110 [OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h201 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h200 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using e010 [OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h202 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h201 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h203 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h202 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h204 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_E [OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h203 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using r110 [OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,0,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h205 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,0,1,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h204 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using e000 [OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h206 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h205 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h207 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h206 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h208 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h207 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_100 [OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h209 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h208 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_100 [OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h210 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h209 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_100 [OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0] : List (Fin 2)) +> (default : zB))
  have h211 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h210 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h212 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h211 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_100 [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([0] : List (Fin 2)) +> (default : zB))
  have h213 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L0] (([1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h212 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h214 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L0] (([0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h213 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_100 [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L0] (([0] : List (Fin 2)) +> (default : zB))
  have h215 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L1] (([1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h214 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L0] (([0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h216 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L1] (([0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h215 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_100 [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L1] (([0] : List (Fin 2)) +> (default : zB))
  have h217 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [] (([1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h216 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using zPpp (step_R_0 [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L1] (([0,0,0] : List (Fin 2)) +> (default : zB))) (run_drain [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L1] ((1 : Fin 2) >> (([0,0,0] : List (Fin 2)) +> (default : zB))) (by decide))
  have h218 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0] (([1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h217 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [] (([1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h219 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h218 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [OdomTok.L0] (([1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h220 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h219 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h221 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h220 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h222 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h221 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h223 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h222 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_1010 [OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h224 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h223 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h225 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_E [OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h224 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using r110 [OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h226 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_E [OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h225 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using e1010 [OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h227 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_E [OdomTok.L1,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h226 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using e1010 [OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h228 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_E [OdomTok.L1,OdomTok.L1,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h227 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using e1010 [OdomTok.L1,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h229 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_E [OdomTok.L1,OdomTok.L1,OdomTok.L1,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h228 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using e1010 [OdomTok.L1,OdomTok.L1,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h230 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L1,OdomTok.L1,OdomTok.L1,OdomTok.L1,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h229 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using e1000 [OdomTok.L1,OdomTok.L1,OdomTok.L1,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h231 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h230 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L1,OdomTok.L1,OdomTok.L1,OdomTok.L1,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h232 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_E [OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h231 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using r110 [OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h233 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h232 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using e1000 [OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h234 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h233 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h235 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_E [OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h234 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using r110 [OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h236 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h235 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using e1000 [OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h237 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h236 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h238 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_E [OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h237 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using r110 [OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h239 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_E [OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h238 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using e1010 [OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h240 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h239 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using e010 [OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,1,0,1,0,0,1,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h241 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,1,0,1,0,1,0,0,1,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h240 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,0,1,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h242 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_E [OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,0,1,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h241 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using r110 [OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,0,1,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h243 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_E [OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h242 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using e1010 [OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h244 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h243 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using e010 [OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h245 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h244 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h246 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_E [OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h245 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using r110 [OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,0,0,0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h247 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h246 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using e1000 [OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h248 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h247 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h249 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_E [OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h248 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using r110 [OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h250 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_E [OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h249 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using e1010 [OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h251 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h250 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using e010 [OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h252 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h251 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h253 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h252 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_100 [OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h254 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h253 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L1,OdomTok.L2,OdomTok.L1,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h255 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_E [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h254 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using r110 [OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h256 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h255 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using e010 [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([0,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h257 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([1,1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h256 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L0] (([1,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h258 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_E [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h257 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using r110 [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([0,1,0,0,0] : List (Fin 2)) +> (default : zB))
  have h259 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h258 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using e010 [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([0,0] : List (Fin 2)) +> (default : zB))
  have h260 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L1,OdomTok.L0] (([1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h259 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L0] (([0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h261 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L1,OdomTok.L0] (([0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h260 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_100 [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L1,OdomTok.L0] (([0] : List (Fin 2)) +> (default : zB))
  have h262 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L1,OdomTok.L1] (([1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h261 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using reflectDec [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L1,OdomTok.L0] (([0,0,0] : List (Fin 2)) +> (default : zB)) (by decide)
  have h263 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L1,OdomTok.L1] (([0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h262 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using step_R_100 [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L1,OdomTok.L1] (([0] : List (Fin 2)) +> (default : zB))
  have h264 : (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_R [] (([1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,1,0,0,0,0,1,0,0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0] : List (Fin 2)) +> (default : zB)) := by
    refine zPpp h263 ?_
    simpa [init_w0,ListBlank.append,z00,drain,cap,dec] using zPpp (step_R_0 [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L1,OdomTok.L1] (([0,0,0] : List (Fin 2)) +> (default : zB))) (run_drain [OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L2,OdomTok.L1,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L2,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L1,OdomTok.L0,OdomTok.L2,OdomTok.L1,OdomTok.L0,OdomTok.L0,OdomTok.L1,OdomTok.L1,OdomTok.L1] ((1 : Fin 2) >> (([0,0,0] : List (Fin 2)) +> (default : zB))) (by decide))
  simpa [seed,word,block,conf,ListBlank.append,z00] using h264

#print axioms H117Extended.root_seed


-- The regular observed recurrence is a partial deterministic function.
-- Its failure is deliberately NOT a TM halting verdict.
def nextCycle (ts : List Token) : Option (List Token) :=
  match aScan .H 0 (ts ++ [.Z,.Z,.Z]) with
  | some (.N,0,os) => some (os ++ [.B])
  | _ => none

theorem nextCycle_sound (ts us : List Token) (h : nextCycle ts = some us) :
    (conf .H [] (word ts +> default)) [target_tm]⊢⁺
      conf .H [] (word us +> default) := by
  unfold nextCycle at h
  split at h
  · rename_i os hs
    have hu : os ++ [.B] = us := Option.some.inj h
    rw [← hu]
    exact cycle_sound ts os 3 hs
  · contradiction

-- A closed arithmetic word invariant would discharge the literal H117.
theorem nonhalt_of_cycle_invariant (P : List Token → Prop)
    (hseed : P seed)
    (hclosed : ∀ ts, P ts → ∃ us, nextCycle ts = some us ∧ P us) :
    IsNotHalt target_tm := by
  apply IsNotHalt.of_reachesPlus_invariant
    (P := fun cfg => ∃ ts, P ts ∧ cfg = conf .H [] (word ts +> default))
    root_seed.to_star
  · exact ⟨seed,hseed,rfl⟩
  · intro cfg hc
    obtain ⟨ts,hts,rfl⟩ := hc
    obtain ⟨us,hu,hP⟩ := hclosed ts hts
    exact ⟨_,nextCycle_sound ts us hu,us,hP,rfl⟩

def phaseNext (p : Phase) (t : Token) : Phase :=
  match p,t with
  | .H,.A | .H,.Z => .H
  | .H,.B => .P
  | .P,.A | .Y,.A => .Y
  | .P,.B | .Y,.B => .X
  | .P,.Z | .Y,.Z | .X,.B => .P
  | .X,.A => .H
  | .X,.Z | .N,_ => .N

def wt : Token → Int
  | .A => 1
  | _ => -1

def offset : Phase → Int
  | .H | .Y => 0
  | .P | .X => 2
  | .N => 4

def height : List Token → Int
  | [] => 0
  | t::ts => wt t + height ts

theorem wt_down (c : Nat) : wt (down c) = -1 := by
  unfold down
  split <;> rfl

theorem aStep_shape (p q : Phase) (c d : Nat) (t o : Token)
    (h : aStep p c t = some (q,d,o)) :
    q = phaseNext p t ∧ wt o + offset p = wt t + offset q := by
  cases p <;> cases t
  case H.Z =>
    by_cases hc : 2 ≤ c
    · simp [aStep,hc] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      (try rw [wt_down]) <;> simp [phaseNext,wt,offset]
    · simp [aStep,hc] at h
  case P.A =>
    by_cases hc : 1 ≤ c
    · simp [aStep,hc] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      (try rw [wt_down]) <;> simp [phaseNext,wt,offset]
    · simp [aStep,hc] at h
  case P.B =>
    by_cases hc : 1 ≤ c
    · simp [aStep,hc] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      (try rw [wt_down]) <;> simp [phaseNext,wt,offset]
    · simp [aStep,hc] at h
  case P.Z =>
    by_cases hc : 1 ≤ c
    · simp [aStep,hc] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      (try rw [wt_down]) <;> simp [phaseNext,wt,offset]
    · simp [aStep,hc] at h
  case X.Z =>
    by_cases hc : 1 ≤ c
    · simp [aStep,hc] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      (try rw [wt_down]) <;> simp [phaseNext,wt,offset]
    · simp [aStep,hc] at h
  case N.Z =>
    by_cases hc : 1 ≤ c
    · simp [aStep,hc] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      (try rw [wt_down]) <;> simp [phaseNext,wt,offset]
    · simp [aStep,hc] at h
  case H.A =>
    simp [aStep] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    (try rw [wt_down]) <;> simp [phaseNext,wt,offset]
  case H.B =>
    simp [aStep] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    (try rw [wt_down]) <;> simp [phaseNext,wt,offset]
  case Y.A =>
    simp [aStep] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    (try rw [wt_down]) <;> simp [phaseNext,wt,offset]
  case Y.B =>
    simp [aStep] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    (try rw [wt_down]) <;> simp [phaseNext,wt,offset]
  case Y.Z =>
    simp [aStep] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    (try rw [wt_down]) <;> simp [phaseNext,wt,offset]
  case X.A =>
    simp [aStep] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    (try rw [wt_down]) <;> simp [phaseNext,wt,offset]
  case X.B =>
    simp [aStep] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    (try rw [wt_down]) <;> simp [phaseNext,wt,offset]
  case N.A =>
    simp [aStep] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    (try rw [wt_down]) <;> simp [phaseNext,wt,offset]
  case N.B =>
    simp [aStep] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    (try rw [wt_down]) <;> simp [phaseNext,wt,offset]

theorem aScan_shape (ts os : List Token) (p q : Phase) (c d : Nat)
    (h : aScan p c ts = some (q,d,os)) :
    os.length = ts.length ∧ height os + offset p = height ts + offset q := by
  induction ts generalizing os p q c d with
  | nil =>
    simp [aScan] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    simp [height]
  | cons t ts ih =>
    cases h₁ : aStep p c t with
    | none => simp [aScan,h₁] at h
    | some v =>
      obtain ⟨p',c',o⟩ := v
      cases h₂ : aScan p' c' ts with
      | none => simp [aScan,h₁,h₂] at h
      | some v =>
        obtain ⟨q',d',os'⟩ := v
        simp [aScan,h₁,h₂] at h
        obtain ⟨rfl,rfl,rfl⟩ := h
        obtain ⟨hl,hh⟩ := ih os' p' q' c' d' h₂
        have hshape := (aStep_shape p p' c c' t o h₁).2
        constructor
        · simp [hl]
        · simp only [height]
          omega

theorem aScan_split (xs ys os : List Token) (p q : Phase) (c d : Nat)
    (h : aScan p c (xs ++ ys) = some (q,d,os)) :
    ∃ p' c' pre post, aScan p c xs = some (p',c',pre) ∧
        aScan p' c' ys = some (q,d,post) ∧ os = pre ++ post := by
  induction xs generalizing p c os with
  | nil =>
    exact ⟨p,c,[],os,rfl,h,rfl⟩
  | cons t ts ih =>
    cases h₁ : aStep p c t with
    | none => simp [aScan,h₁] at h
    | some v =>
      obtain ⟨p',c',o⟩ := v
      cases h₂ : aScan p' c' (ts ++ ys) with
      | none => simp [aScan,h₁,h₂] at h
      | some v =>
        obtain ⟨q',d',os'⟩ := v
        simp [aScan,h₁,h₂] at h
        obtain ⟨rfl,rfl,rfl⟩ := h
        obtain ⟨p'',c'',pre,post,hp,hpost,hos⟩ := ih os' p' c' h₂
        exact ⟨p'',c'',o::pre,post,by simp [aScan,h₁,hp],hpost,by simp [hos]⟩

theorem height_append (xs ys : List Token) : height (xs ++ ys) = height xs + height ys := by
  induction xs with
  | nil => simp [height]
  | cons t ts ih => simp [height,ih,Int.add_assoc]

theorem nextCycle_shape (ts us : List Token) (h : nextCycle ts = some us) :
    us.length = ts.length + 4 ∧ height us = height ts := by
  unfold nextCycle at h
  split at h
  · rename_i os hs
    have hu : os ++ [.B] = us := Option.some.inj h
    have hs' := aScan_shape (ts ++ [.Z,.Z,.Z]) os .H .N 0 0 hs
    rw [← hu]
    constructor
    · simp at hs' ⊢
      omega
    · rw [height_append] at hs' ⊢
      simp [height,wt,offset] at hs' ⊢
      omega
  · contradiction

theorem aScan_prefix_height (xs ys os : List Token) (p q : Phase) (c d : Nat)
    (h : aScan p c (xs ++ ys) = some (q,d,os)) :
    ∃ p', height (os.take xs.length) + offset p = height xs + offset p' := by
  obtain ⟨p',c',pre,post,hp,hpost,hos⟩ := aScan_split xs ys os p q c d h
  obtain ⟨hl,hh⟩ := aScan_shape xs pre p p' c c' hp
  refine ⟨p',?_⟩
  rw [hos,← hl,List.take_left]
  exact hh

def phaseScan : Phase → List Token → Phase
  | p,[] => p
  | p,t::ts => phaseScan (phaseNext p t) ts

theorem synchronize (p : Phase) : phaseScan p [.B,.Z,.B,.Z] = .N := by
  cases p <;> rfl

#print axioms H117Extended.nextCycle_sound
#print axioms H117Extended.nonhalt_of_cycle_invariant
#print axioms H117Extended.aStep_shape
#print axioms H117Extended.aScan_shape
#print axioms H117Extended.nextCycle_shape
#print axioms H117Extended.aScan_prefix_height
#print axioms H117Extended.synchronize


def bitNat (b : Bool) : Nat := if b then 1 else 0
def bitToken (b : Bool) : Token := if b then .B else .Z
def bitValue : List Bool → Nat
  | [] => 0
  | b::bs => bitNat b + 2 * bitValue bs

theorem bitNat_mod (u : Nat) : bitNat (u%2 == 1) = u%2 := by
  unfold bitNat
  by_cases h : u%2=1
  · simp [h]
  · have h0 : u%2=0 := by omega
    simp [h0]

theorem bitValue_lt (bs : List Bool) : bitValue bs < 2^bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    cases b <;> simp [bitValue,bitNat,Nat.pow_succ] <;> omega

theorem down_eq_bit (v w : Nat) (h : v%2=w%2) :
    down v = bitToken (w%2 == 1) := by
  unfold down bitToken
  by_cases hz : w%2=0
  · simp [h,hz]
  · have h1 : w%2=1 := by omega
    simp [h,h1]

theorem nStep_bit (u : Nat) (b : Bool) (hu : 2≤u) :
    aStep .N (u-1) (bitToken b) =
      some (.N,(u+bitNat b)/2-1,bitToken ((u+bitNat b)%2==1)) := by
  cases b
  · have hc : 1≤u-1 := by omega
    simp only [bitToken, Bool.false_eq_true, if_false, aStep, if_pos hc, bitNat, Nat.add_zero]
    rw [down_eq_bit (u-1-1) u (by omega)]
    have he : (u-1-1)/2=u/2-1 := by omega
    rw [he]
    rfl
  · simp only [bitToken, if_true, bitNat, aStep]
    rw [down_eq_bit (u-1) (u+1) (by omega)]
    have he : (u-1)/2=(u+1)/2-1 := by omega
    rw [he]
    rfl

theorem nTail_exact (bs : List Bool) (u : Nat) (hu : 2^bs.length≤u) :
    ∃ c os, aScan .N (u-1) (bs.map bitToken) = some (.N,c,os.map bitToken) ∧
      os.length=bs.length ∧ u+bitValue bs=(c+1)*2^bs.length+bitValue os := by
  induction bs generalizing u with
  | nil =>
    refine ⟨u-1,[],rfl,rfl,?_⟩
    simp [bitValue] at hu ⊢
    omega
  | cons b bs ih =>
    have hu' : 2^bs.length*2 ≤ u := by simpa [Nat.pow_succ] using hu
    have hu2 : 2≤u := by have := Nat.two_pow_pos bs.length; omega
    let v := u+bitNat b
    have hv : 2^bs.length≤v/2 := by dsimp [v]; omega
    obtain ⟨c,os,hs,hl,he⟩ := ih (v/2) hv
    refine ⟨c,(v%2==1)::os,?_,by simp [hl],?_⟩
    · simp [aScan,nStep_bit u b hu2,show u+bitNat b=v from rfl,hs]
    · simp only [bitValue,List.length_cons,Nat.pow_succ,← Nat.mul_assoc,bitNat_mod]
      have hv' : v=u+bitNat b := rfl
      omega

theorem nTail_eight (bs : List Bool) (u : Nat)
    (hu : 2^bs.length≤u) (hub : u≤8*2^bs.length)
    (hlb : 8*2^bs.length≤u+bitValue bs) :
    ∃ os, aScan .N (u-1) (bs.map bitToken) = some (.N,7,os.map bitToken) ∧
      os.length=bs.length ∧ bitValue os = u+bitValue bs-8*2^bs.length := by
  obtain ⟨c,os,hs,hl,he⟩ := nTail_exact bs u hu
  have hvo := bitValue_lt os
  rw [hl] at hvo
  have hvi := bitValue_lt bs
  have hc : c+1=(u+bitValue bs)/2^bs.length := by
    rw [he,Nat.mul_comm,Nat.mul_add_div (Nat.two_pow_pos _)]
    simp [Nat.div_eq_of_lt hvo]
  have hdiv : (u+bitValue bs)/2^bs.length=8 := by
    apply Nat.div_eq_of_lt_le <;> omega
  have h7 : c=7 := by omega
  exact ⟨os,by simpa [h7] using hs,hl,by rw [h7] at he; omega⟩

#print axioms H117Extended.nTail_exact
#print axioms H117Extended.nTail_eight

end H117Extended
