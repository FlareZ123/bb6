import F368NestedFatal
import F368PolyDynamics
namespace F368
namespace ValuationHazard
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
open NestedFatal (U V B C word)

def AA : Tape := pre [false,true,false,true] blank

theorem Ablank (l : Tape) : run 4 (a l blank) = some (d l blank) := by
  simp [run,step,a,d,blank,moveR,moveL,cons,tail]
  constructor
  · funext i; rfl
  · funext i; cases i with
    | zero => rfl
    | succ i => cases i <;> rfl

theorem blankReturn (r : Tape) : run 7 (d blank r) = some (a AA r) := rfl

theorem pendingAA (r : Tape) : run 79 (d (pre V AA) r) =
    some (a (pre U (pre B AA)) r) := rfl

def pendingWord (w : List Bool) : List Bool := (blockScan false w).out ++ [false]

theorem word_append_U (w : List Bool) (l : Tape) :
    word (w++[false]) l = word w (pre U l) := by
  unfold word
  rw [bitWords_append,pairs_append]
  rfl

theorem phase_of_mulXPow (w : List Bool) (k H : Nat)
    (h : polyWord w = mulXPow (k+1) H) : (blockScan false w).phase = true := by
  rw [← polyPhase_word,polyPhase,h,mulXPow,polyParity_mulX]
  rfl

theorem pendingWord_code (w : List Bool) (k H : Nat)
    (h : polyWord w = mulXPow (k+1) H) : polyWord (pendingWord w) = mulXPow k (H <<< 1) := by
  have hp := phase_of_mulXPow w k H h
  have hd := divX_blockScan w
  rw [polyNumerator,polyPhase_word,hp,if_pos rfl,h,mulXPow,divX_mulX] at hd
  rw [pendingWord,polyWord_append,← hd,mulXPow_shift]
  simp [polyValue]

/-- A pending phase on the initial suffix instantiates one inner round. -/
theorem pendingAA_round (w : List Bool) (hp : (blockScan false w).phase = true) :
    ∃ n, run n (a (word w AA) blank) =
      some (a (word (pendingWord w) (pre B AA)) blank) := by
  have h : ∀ r : Tape, run 79 (d (blockLeft (blockScan false w).phase AA) r) =
      some (a (pre U (pre B AA)) r) := by
    intro r
    rw [hp]
    exact pendingAA r
  have hs := blockSuffixReturn w AA (pre U (pre B AA)) blank 79 h
  refine ⟨4+((blockScan false w).ticks+79+2*(bitWords (blockScan false w).out).length),?_⟩
  rw [pendingWord,word_append_U]
  exact run_comp (Ablank (word w AA)) hs

/-- One pending phase performs one complete round of the enclosed tape. -/
theorem pendingB_round (w : List Bool) (l l' : Tape) (t : Nat)
    (hp : (blockScan false w).phase = true)
    (hr : ∀ r, run t (d l r) = some (a l' r)) :
    ∃ n, run n (a (word w (pre B l)) blank) =
      some (a (word (pendingWord w) (pre B l')) blank) := by
  have h : ∀ r : Tape, run (56+t+14) (d (blockLeft (blockScan false w).phase (pre B l)) r) =
      some (a (pre U (pre B l')) r) := by
    intro r
    rw [hp]
    exact NestedFatal.pendingB_embed l l' t hr r
  have hs := blockSuffixReturn w (pre B l) (pre U (pre B l')) blank (56+t+14) h
  refine ⟨4+((blockScan false w).ticks+(56+t+14)+2*(bitWords (blockScan false w).out).length),?_⟩
  rw [pendingWord,word_append_U]
  exact run_comp (Ablank (word w (pre B l))) hs

/-- The genuine inner D-to-A orbit, with each round independent of the unread right tail. -/
inductive InnerPath : Nat → Tape → Tape → Prop where
  | nil (l : Tape) : InnerPath 0 l l
  | cons {n : Nat} {l m l' : Tape} {t : Nat} :
      (∀ r, run t (d l r) = some (a m r)) → InnerPath n m l' → InnerPath (n+1) l l'

/-- A prefix divisible by X^n executes n enclosed rounds. Its final
    polynomial is exactly z^n times the initial quotient by X^n. -/
theorem lift_path {n : Nat} {l l' : Tape} (hpath : InnerPath n l l')
    (w : List Bool) (H : Nat) (hw : polyWord w = mulXPow n H) :
    ∃ w' t, run t (a (word w (pre B l)) blank) =
      some (a (word w' (pre B l')) blank) ∧ polyWord w' = H <<< n := by
  induction hpath generalizing w H with
  | nil l => exact ⟨w,0,rfl,hw⟩
  | @cons n l m l' t hr hp ih =>
    have hphase := phase_of_mulXPow w n H hw
    obtain ⟨s,hs⟩ := pendingB_round w l m t hphase hr
    obtain ⟨w',u,hu,hcode⟩ := ih (pendingWord w) (H <<< 1) (pendingWord_code w n H hw)
    refine ⟨w',s+u,run_comp hs hu,?_⟩
    rw [hcode,← Nat.shiftLeft_add,Nat.add_comm]

/-- Clean phase exposes the nested fatal marker pattern, independent of
    the preceding word, its length, and any unused tail. -/
theorem clean_fatal (w u v : List Bool) (l : Tape)
    (hp : (blockScan false w).phase = false) :
    ∃ n, run n (a (word w (pre B (word u (pre C (word v (pre C l)))))) blank) = none := by
  have hs := blockScan_sound false w (pre B (word u (pre C (word v (pre C l))))) blank
  rw [hp] at hs
  change run (blockScan false w).ticks
    (d (word w (pre B (word u (pre C (word v (pre C l)))))) blank) =
      some (d (pre B (word u (pre C (word v (pre C l))))) (emit (bitWords (blockScan false w).out) blank)) at hs
  obtain ⟨n,hn⟩ := NestedFatal.BCC_fatal u v l (emit (bitWords (blockScan false w).out) blank)
  have h := run_comp (Ablank (word w (pre B (word u (pre C (word v (pre C l))))))) hs
  refine ⟨4+(blockScan false w).ticks+n,?_⟩
  rw [run_add,h]
  exact hn

/-- Uniform fatal valuation cylinder. If the genuine inner orbit reaches
    two C markers after k further rounds from AA, then *every* prefix
    of exact X-adic valuation k+1 above AA eventually queries D1.
    The quotient H is arbitrary subject to odd parity. -/
theorem valuation_hazard (k : Nat) (u v w : List Bool) (l : Tape) (H : Nat)
    (hpath : InnerPath k AA (word u (pre C (word v (pre C l)))))
    (hw : polyWord w = mulXPow (k+1) H) (hodd : polyParity H = true) :
    ∃ n, run n (a (word w AA) blank) = none := by
  obtain ⟨t,ht⟩ := pendingAA_round w (phase_of_mulXPow w k H hw)
  obtain ⟨w',s,hs,hcode⟩ := lift_path hpath (pendingWord w) (H <<< 1) (pendingWord_code w k H hw)
  have hp : (blockScan false w').phase = false := by
    rw [← polyPhase_word,polyPhase,hcode,polyParity_shift,polyParity_shift,hodd]
    rfl
  obtain ⟨n,hn⟩ := clean_fatal w' u v l hp
  refine ⟨t+s+n,?_⟩
  rw [run_add,run_comp ht hs]
  exact hn

#print axioms pendingAA_round
#print axioms lift_path
#print axioms clean_fatal
#print axioms valuation_hazard
end ValuationHazard
end F368
