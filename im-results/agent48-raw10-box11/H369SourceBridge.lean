import H369Separator
import SweepPumping

namespace BB6.Agent48H369
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open H369Separator (Mode Raw)

def codes : Array Nat := #[8,10,11,20,17,13,11,13,2,22,4,25]

def literal : PartialMachine
  | (0,false) => some (some ⟨true,true,1⟩)
  | (0,true) => some (some ⟨false,true,2⟩)
  | (1,false) => some (some ⟨true,false,2⟩)
  | (1,true) => some (some ⟨true,true,4⟩)
  | (2,false) => some (some ⟨false,false,4⟩)
  | (2,true) => some (some ⟨false,false,3⟩)
  | (3,false) => some (some ⟨true,false,2⟩)
  | (3,true) => some (some ⟨false,false,3⟩)
  | (4,false) => some (some ⟨false,true,0⟩)
  | (4,true) => some (some ⟨false,true,5⟩)
  | (5,false) => some (some ⟨true,true,0⟩)
  | _ => none

def mode : Fin 6 → Mode
  | 0 => .A
  | 1 => .B
  | 2 => .C
  | 3 => .D
  | 4 => .E
  | _ => .F

def bits : List Bool → Nat
  | [] => 0
  | b::bs => H369Separator.push b.toNat (bits bs)

@[simp] theorem hd_bits (bs : List Bool) : H369Separator.hd (bits bs) = (bs.headD false).toNat := by
  cases bs with
  | nil => rfl
  | cons b bs => cases b <;> simp [bits]
@[simp] theorem tl_bits (bs : List Bool) : H369Separator.tl (bits bs) = bits bs.tail := by
  cases bs with
  | nil => rfl
  | cons b bs => cases b <;> simp [bits]

def encode (z : Z0) : Raw := ⟨mode z.q,bits z.l,bits z.r⟩

theorem step_encode (z : Z0) : (step0 literal z).map encode = H369Separator.rawStep (encode z) := by
  rcases z with ⟨q,l,r⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases l with
    | nil => simp [step0,literal,encode,mode,H369Separator.rawStep,H369Separator.goL,H369Separator.goR,move0,bits]
    | cons b bs => cases b <;> simp [step0,literal,encode,mode,H369Separator.rawStep,H369Separator.goL,H369Separator.goR,move0,bits]

theorem run_encode (n : Nat) (z : Z0) : (run0 literal n z).map encode = H369Separator.run n (encode z) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    simp only [run0,H369Separator.run,← step_encode]
    cases step0 literal z with
    | none => rfl
    | some t => exact ih t

theorem raw_live_of_no_halt (h : ∀ n, ¬ H369Separator.MacroHalt n H369Separator.start) :
    ∀ n, H369Separator.run n (H369Separator.decode H369Separator.start) ≠ none := by
  intro n
  induction n with
  | zero => simp [H369Separator.run]
  | succ n ih =>
    intro hn
    exact h n ((H369Separator.exact_clock n).mp ⟨ih,hn⟩)

theorem never (h : ∀ n, ¬ H369Separator.MacroHalt n H369Separator.start)
    (m : Machine) (hm : compatible literal m) : NeverHalts m := by
  intro n
  have hr := raw_live_of_no_halt h n
  have hs : encode (project Agent31Pump.start) = H369Separator.decode H369Separator.start := rfl
  have hz : (zrun literal n Agent31Pump.start).map project = run0 literal n (project Agent31Pump.start) := run_project literal n Agent31Pump.start
  cases e : zrun literal n Agent31Pump.start with
  | none =>
    simp [e] at hz
    have H := run_encode n (project Agent31Pump.start)
    rw [← hz,hs] at H
    exact False.elim (hr H.symm)
  | some z =>
    have H := zrun_sound literal m hm n Agent31Pump.start z e
    rw [start_embed] at H
    rw [H]
    rfl

#print axioms step_encode
#print axioms run_encode
#print axioms never
end BB6.Agent48H369
