import F344C1DeepBank
import F344OffpathSweep
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent50F344DeepParent
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50TNFPilot
open BB6.Agent50F344DeepCert BB6.Agent50F344C1DeepBank

inductive Witness where
  | checked (l : Leaf)
  | external (p : PartialMachine) (h : ∀ m, compatible p m → WeightedBound 7014 m)

def witnessOK (p : PartialMachine) : Witness → Bool
  | .checked l => check p l
  | .external q _ => same p q

theorem witnessSound (p : PartialMachine) (w : Witness) (h : witnessOK p w = true) :
    ∀ m, compatible p m → WeightedBound 7014 m := by
  cases w with
  | checked l => exact sound p l h
  | external q H =>
    have he := same_sound p q h
    rw [he]
    exact H

theorem splitParent (p : PartialMachine) (n : Nat) (s : Slot) (w : Move → Witness)
    (h : reaches p n s && moves.all (fun mv => witnessOK (refine p s (some mv)) (w mv)) = true) :
    ∀ m, compatible p m → WeightedBound 7014 m := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨hf,c,hr,hs,hu,hw⟩ := reaches_sound p n s h.1
  intro m hm
  have hc := compatible_refine p m s hm
  cases ht : m s with
  | none =>
    apply first_hole_weighted_halt 7014 p n c hf hr
    · simpa only [hs] using hu
    · simpa only [hs] using hw
    · simpa only [hs,ht] using hc
  | some mv =>
    have hleaf := List.all_eq_true.mp h.2 mv (moves_mem mv)
    exact witnessSound _ _ hleaf m (by simpa only [ht] using hc)

def p7 : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,2⟩)
  | 1,false => some (some ⟨false,false,0⟩)
  | 2,false => some (some ⟨true,false,3⟩)
  | 3,false => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨true,true,5⟩)
  | 4,true => some (some ⟨false,false,1⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | 5,true => some (some ⟨false,true,5⟩)
  | _,_ => none

def p8 := c1Table ⟨false,true,1⟩
def f344 := b1Table ⟨false,false,2⟩
def F344Never := ∀ m, compatible f344 m → NeverHalts m

def b1Witness (h : F344Never) (mv : Move) : Witness :=
  match mv.write,mv.right,mv.next.val with
  | false,false,0 => .checked (.side 23 65 true (-4))
  | false,false,1 => .checked (.side 211 81 false (5))
  | false,false,5 => .checked (.side 95 129 true (1))
  | false,true,0 => .checked (.side 37 53 true (0))
  | false,true,1 => .checked (.side 59 38 true (3))
  | false,true,2 => .checked (.side 59 34 true (3))
  | false,true,3 => .checked (.side 59 32 true (3))
  | false,true,4 => .checked (.side 58 30 true (2))
  | false,true,5 => .checked (.side 31 57 true (-1))
  | true,false,0 => .checked (.side 59 42 true (3))
  | true,false,1 => .checked (.side 201 93 true (-3))
  | true,false,2 => .checked (.side 189 89 true (-3))
  | true,false,3 => .checked (.side 27 61 true (-4))
  | true,false,4 => .checked (.side 30 59 true (-2))
  | true,false,5 => .checked (.side 31 73 true (-1))
  | true,true,0 => .checked (.side 74 26 true (5))
  | true,true,1 => .checked (.side 59 36 true (3))
  | true,true,4 => .checked (.side 58 30 true (2))
  | true,true,5 => .checked (.side 31 57 true (-1))
  | false,false,4 => .checked (.side 79 382 false (9))
  | true,true,2 => .external (b1Table ⟨true,true,2⟩) boundB11RC
  | false,false,3 => .external (b1Table ⟨false,false,3⟩) boundB10LD
  | true,true,3 => .external (b1Table ⟨true,true,3⟩) boundB11RD
  | false,false,2 => .external f344 (fun m hm => weighted_never 7014 m (h m hm))
  | _,_,_ => .checked (.last 0 (0,false))

theorem p8_bound (h : F344Never) : ∀ m, compatible p8 m → WeightedBound 7014 m :=
  splitParent p8 87 (1,true) (b1Witness h) (by rfl)

def c1Witness (h : F344Never) (mv : Move) : Witness :=
  match mv.write,mv.right,mv.next.val with
  | false,false,0 => .checked (.side 9 25 false (4))
  | false,false,3 => .checked (.side 13 21 false (3))
  | false,true,3 => .checked (.side 48 20 true (2))
  | true,false,1 => .checked (.side 40 27 true (0))
  | true,false,3 => .checked (.side 13 21 false (3))
  | false,true,0 => .external (c1Table ⟨false,true,0⟩) bound0
  | true,false,0 => .external (c1Table ⟨true,false,0⟩) bound1
  | true,true,0 => .external (c1Table ⟨true,true,0⟩) bound2
  | false,false,1 => .external (c1Table ⟨false,false,1⟩) bound3
  | true,true,1 => .external (c1Table ⟨true,true,1⟩) bound4
  | false,false,2 => .external (c1Table ⟨false,false,2⟩) bound5
  | false,true,2 => .external (c1Table ⟨false,true,2⟩) bound6
  | true,false,2 => .external (c1Table ⟨true,false,2⟩) bound7
  | true,true,2 => .external (c1Table ⟨true,true,2⟩) bound8
  | true,true,3 => .external (c1Table ⟨true,true,3⟩) bound9
  | false,false,4 => .external (c1Table ⟨false,false,4⟩) bound10
  | true,true,4 => .external (c1Table ⟨true,true,4⟩) bound11
  | false,false,5 => .external (c1Table ⟨false,false,5⟩) bound12
  | true,false,5 => .external (c1Table ⟨true,false,5⟩) bound13
  | true,true,5 => .external (c1Table ⟨true,true,5⟩) bound14
  | false,true,4 => .external (BB6.Agent50F344OffpathSweep.table .re) (fun m hm => weighted_never 7014 m (BB6.Agent50F344OffpathSweep.never .re m hm))
  | false,true,5 => .external (BB6.Agent50F344OffpathSweep.table .rf) (fun m hm => weighted_never 7014 m (BB6.Agent50F344OffpathSweep.never .rf m hm))
  | true,false,4 => .external (BB6.Agent50F344OffpathSweep.table .le) (fun m hm => weighted_never 7014 m (BB6.Agent50F344OffpathSweep.never .le m hm))
  | false,true,1 => .external p8 (p8_bound h)
  | _,_,_ => .checked (.last 0 (0,false))

theorem p7_bound (h : F344Never) : ∀ m, compatible p7 m → WeightedBound 7014 m :=
  splitParent p7 33 (2,true) (c1Witness h) (by rfl)
#print axioms p8_bound
#print axioms p7_bound
end BB6.Agent50F344DeepParent
