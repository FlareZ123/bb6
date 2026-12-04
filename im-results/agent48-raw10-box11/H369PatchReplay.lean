import H369BlockCheck
import PrefixPatchReplay

namespace H369Separator
open BB6.PrefixPatch

def asState (c : Config Mode Nat) : State := ⟨c.mode,c.left,c.right⟩
def patchPath (n : Nat) (s t : Config Mode Nat) : Prop := Path n (asState s) (asState t)

def checkInv (s : State) : Bool :=
  (if s.q = .A then s.u.isEmpty else true) &&
    s.l.all (fun d => d == 0 || d == 1 || d == 2 || d == 4 || d == 5)

theorem checkInv_sound {s : State} (h : checkInv s = true) : Inv s := by
  simp only [checkInv,Bool.and_eq_true,List.all_eq_true] at h
  refine ⟨?_,?_⟩
  · intro hq
    simpa [hq] using h.1
  · intro d hd
    simpa [allowed,or_assoc] using h.2 d hd

def pSource (p : Patch Mode Nat) : State := ⟨p.src,p.left.input,p.right.input⟩
def pTarget (p : Patch Mode Nat) : State := ⟨p.dst,p.left.output,p.right.output⟩
def baseCheck (n : Nat) (p : Patch Mode Nat) : Bool :=
  checkInv (pSource p) &&
    decide (evalFrame (!p.left.closed) (!p.right.closed) n (pSource p) = some (p.cost,pTarget p))

theorem baseCheck_sound (n : Nat) (p : Patch Mode Nat) (h : baseCheck n p = true) : p.Valid patchPath := by
  simp only [baseCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  have b := evalFrame_sound n (pSource p) (pTarget p) p.cost (checkInv_sound h.1) h.2
  intro l u hl hu
  have hL : (!p.left.closed) = false → l = [] := by
    intro e
    exact hl (by simpa using e)
  have hU : (!p.right.closed) = false → u = [] := by
    intro e
    exact hu (by simpa using e)
  exact b l u hL hU

def rootConfig : Config Mode Nat := ⟨.A,[],[]⟩

theorem checked_blank_path (code : List (Instr Mode Nat)) {bank : Array (Patch Mode Nat)}
    (h : validate baseCheck #[] code = some bank) (roots : List Nat)
    {n : Nat} {t : Config Mode Nat} (hr : replay bank roots rootConfig = some (n,t)) :
    Path n start (asState t) := by
  have H : patchPath n rootConfig t :=
    checked_replay (path := patchPath) (fun h g => path_append h g) (fun c => Path.nil (asState c)) baseCheck_sound code h roots hr
  exact H

theorem checked_blank_run (code : List (Instr Mode Nat)) {bank : Array (Patch Mode Nat)}
    (h : validate baseCheck #[] code = some bank) (roots : List Nat)
    {n : Nat} {t : Config Mode Nat} (hr : replay bank roots rootConfig = some (n,t)) :
    run n (decode start) = some (decode (asState t)) :=
  (path_sound start_inv (checked_blank_path code h roots hr)).2

theorem checked_blank_halt (code : List (Instr Mode Nat)) {bank : Array (Patch Mode Nat)}
    (h : validate baseCheck #[] code = some bank) (roots : List Nat)
    {n : Nat} {t : Config Mode Nat} (hr : replay bank roots rootConfig = some (n,t))
    (ht : next (asState t) = none) : RawHalt n (decode start) :=
  macroHalt_sound start_inv (path_halt (checked_blank_path code h roots hr) ht)

#print axioms baseCheck_sound
#print axioms checked_blank_path
#print axioms checked_blank_run
#print axioms checked_blank_halt
end H369Separator
