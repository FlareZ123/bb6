import Box11Core
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent48Box11Branch
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent49BoxBridge BB6.Agent48Box12 BB6.Agent48PackedFinite
open BB6.Agent49Box (Fits)
open BB6.Agent49Box6 (code decode code_ok fromCodes partialEq_sound)

def entry (b e : Nat) : Array Nat := #[8,25,11,b,17,13,11,25,e,25,25,25]

theorem source_compatible (b e : Nat) (m : Machine) (hm : Fits raw10Remainder[11]! m)
    (hb : b < 25) (he : e < 25) (hq : m (1,true) = decode b) (hr : m (4,false) = decode e) :
    compatible (fromCodes (entry b e)) m := by
  have hdom := BB6.Agent48Box11.sourceMatch_sound _ BB6.Agent48Box11.sourceIndex11 m hm
  have hi := BB6.Agent48Box11.initial_compatible m hdom
  have h1 := compatible_refine BB6.Agent48Box11.initial m (4,false) hi
  have h2 := compatible_refine _ m (1,true) h1
  rw [hr,hq] at h2
  have hcheck : (List.range 25).all (fun b => (List.range 25).all (fun e => BB6.Agent49Box6.partialEq
    (refine (refine BB6.Agent48Box11.initial (4,false) (decode e)) (1,true) (decode b)) (fromCodes (entry b e)))) = true := by decide +kernel
  rw [partialEq_sound (List.all_eq_true.mp (List.all_eq_true.mp hcheck b (List.mem_range.mpr hb)) e (List.mem_range.mpr he))] at h2
  exact h2

structure NeverRow where
  p : PartialMachine
  never : ∀ m, compatible p m → NeverHalts m

def refines (p q : PartialMachine) : Bool :=
  slots.all fun s => match q s with | none => true | some t => decide (p s = some t)

theorem refines_sound {p q : PartialMachine} (h : refines p q = true)
    (m : Machine) (hm : compatible p m) : compatible q m := by
  intro s t ht
  have hs := List.all_eq_true.mp h s (slots_complete s)
  simp only [ht,decide_eq_true_eq] at hs
  exact hm s t hs

def ext (rows : List NeverRow) (p : PartialMachine) : Bool := rows.any fun row => refines p row.p

theorem ext_sound (rows : List NeverRow) (B : Nat) (p : PartialMachine) (h : ext rows p = true)
    (m : Machine) (hm : compatible p m) : DecidedBelow B m := by
  obtain ⟨r,_,hr⟩ := List.any_eq_true.mp h
  exact Or.inl (r.never m (refines_sound hr m hm))

theorem splitAll (B : Nat) (p : PartialMachine) (s : Slot)
    (h : ∀ v ∈ List.range 25, ∀ m, Fits BB6.Agent48Box11.baseBox m → compatible (refine p s (decode v)) m → DecidedBelow B m)
    (m : Machine) (hm : Fits BB6.Agent48Box11.baseBox m) (hp : compatible p m) : DecidedBelow B m := by
  have hc := code_ok (m s)
  apply h (code (m s)) (List.mem_range.mpr hc.1) m hm
  rw [hc.2]
  exact compatible_refine p m s hp

#print axioms source_compatible
#print axioms ext_sound
#print axioms splitAll
end BB6.Agent48Box11Branch
