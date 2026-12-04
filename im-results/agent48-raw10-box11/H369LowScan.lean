import H369Frames

namespace H369Separator
open Mode

/-- All 0,1,2 digits are consumed by the H369 leftward scan.  In contrast,
H013 reverses at digit 2.  The scan is an exact arbitrary-tail anti-homomorphism. -/
def lowCost : List Nat → Nat
  | [] => 0
  | d::ds => d+2 + lowCost ds

def lowPush : List Nat → List Nat
  | [] => []
  | d::ds => lowPush ds ++ [d+1]

theorem low_scan (ds L U : List Nat) (h : ∀ d ∈ ds, d ≤ 2) :
    Path (lowCost ds) ⟨D,ds++L,U⟩ ⟨D,L,lowPush ds++U⟩ := by
  induction ds generalizing U with
  | nil => exact Path.nil _
  | cons d ds ih =>
    have hd : d ≤ 2 := h d (by simp)
    have ht : ∀ x ∈ ds, x ≤ 2 := fun x hx => h x (by simp [hx])
    have hstep : next ⟨D,d::(ds++L),U⟩ =
        some (d+2,⟨D,ds++L,(d+1)::U⟩) := by
      have hh : d = 0 ∨ d = 1 ∨ d = 2 := by omega
      rcases hh with rfl|rfl|rfl <;> rfl
    have H := Path.cons hstep (ih ((d+1)::U) ht)
    simpa [lowCost,lowPush,List.append_assoc] using H

theorem A_low_sweep (ds L : List Nat) (h : ∀ d ∈ ds, d ≤ 2) :
    Path (3+lowCost ds) ⟨A,ds++L,[]⟩ ⟨D,L,lowPush ds++[1]⟩ :=
  Path.cons (k := 3) (t := ⟨D,ds++L,[1]⟩) rfl (low_scan ds L [1] h)

theorem A5_return (T : List Nat) : Path 13 ⟨A,5::T,[]⟩ ⟨A,1::0::1::T,[]⟩ := by
  exact Path.cons (s := ⟨A,5::T,[]⟩) (k := 3) (t := ⟨D,5::T,[1]⟩) rfl
    (Path.cons (k := 5) (t := ⟨C,0::1::T,[1]⟩) rfl
      (Path.cons (k := 4) (t := ⟨E,0::1::T,[]⟩) rfl
        (Path.cons (k := 1) rfl (Path.nil _))))

/-- A new obstruction specific to H369: the short prepared A word 200 halts.
It is not a blank-root witness. -/
def lowBad : State := ⟨A,[2,0,0],[]⟩

theorem low_bad_halt : RawHalt 87 (decode lowBad) := by
  apply macroHalt_sound (s := lowBad) (by simp [lowBad,Inv,allowed])
  have h : evalMacro 26 lowBad = some (87,⟨F,[1,4,0,0],[0,1]⟩) := by decide +kernel
  exact path_halt (evalMacro_sound 26 _ _ _ h) rfl

#print axioms low_scan
#print axioms A_low_sweep
#print axioms A5_return
end H369Separator
