import BinaryGrowthCore
import F02CorrelatedProof

namespace BB6.Agent10F22P111
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def whole : Machine := literal [
  some ⟨true,true,1⟩, some ⟨false,false,5⟩,
  some ⟨true,true,2⟩, some ⟨false,true,1⟩,
  some ⟨false,true,3⟩, some ⟨false,true,5⟩,
  some ⟨true,false,4⟩, some ⟨false,true,5⟩,
  some ⟨false,false,0⟩, none,
  some ⟨true,false,0⟩, some ⟨true,true,4⟩]
def parent : PartialMachine := forgetHaltRows whole

def z1 : Z := ⟨5,12,[false,true,true,false,true,true,false,false,true,false,true,false,false,true,true,false,true,true,false,true,true,false,true],[false,false,true,false,false,true,false,false,true]⟩
def z2 : Z := ⟨4,(-4),[false,true,false,true,true,false,true],[true,false,false,false,true,false,false,true,false,false,false,true,false,true,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true]⟩
def z3 : Z := ⟨5,(-10),[true,false,true],[false,true,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true]⟩
def z4 : Z := ⟨5,22,[false,true,true,false,true,true,false,true,false,true,false,true,true,false,true,false,false,true,true,false,true,true,false,false,true,true,false,true,true,false,true,true,false,true,true,false,true],[false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true]⟩
def z5 : Z := ⟨5,40,[true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,true,true,false,true,true,false,true,true,true,false,true,true,false,false,true,true,false,true,true,false,true,true,false,true,true,false,true],[false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true]⟩
def z6 : Z := ⟨5,26,[false,false,true,false,true,true,false,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,false,true,false,true,false,true,true,true,false,true,true,false,true,true,false,true,true,false,true],[false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true]⟩
def z7 : Z := ⟨1,28,[false,false,true,true,false,true,true,false,true,true,false,false,true,false,true,false,false,true,true,false,true,true,false,false,true,true,false,false,true,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true],[true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true]⟩
def z8 : Z := ⟨5,62,[true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,true,false,true,false,false,true,true,false,true,true,false,false,true,true,false,false,true,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true],[false,true,false,false,true,false,false,true,false,false,true]⟩
def z9 : Z := ⟨4,34,[false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,false,true,true,false,true,true,false,true,true,true,false,true,true,false,false,true,true,false,false,true,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true],[true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true]⟩
def z10 : Z := ⟨2,12,[false,true,false,true,false,true,false,true,true,true,false,false,true,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true],[true,false,false,true,false,false,false,true,false,true,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true]⟩
def z11 : Z := ⟨1,42,[false,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,false,true,false,true,false,true,true,true,false,false,true,false,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true],[true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true]⟩
def z12 : Z := ⟨1,(-14),[true,true,true,false,true],[false,true,false,false,true,false,false,true,false,false,true,false,true,false,false,true,false,false,true,true,false,true,false,true,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true]⟩
def z13 : Z := ⟨5,52,[true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,false,true,false,true,false,false,true,false,true,false,false,true,true,false,false,true,true,false,true,true,false,false,true,true,false,true,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true],[false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true]⟩
def z14 : Z := ⟨0,44,[true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,true,false,true,false,false,true,false,true,false,false,true,true,false,false,true,true,false,true,true,false,false,true,true,false,true,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true],[false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true]⟩
def z15 : Z := ⟨5,50,[false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,false,true,true,false,true,true,false,true,true,false,true,false,false,true,true,false,false,true,true,false,true,true,false,false,true,true,false,true,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true],[false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true]⟩
def z16 : Z := ⟨5,52,[true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,true,true,false,true,true,false,true,true,false,true,false,false,true,true,false,false,true,true,false,true,true,false,false,true,true,false,true,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true],[false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true]⟩
def z17 : Z := ⟨0,86,[true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,false,true,false,true,false,true,true,false,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true,true,false,false,true,true,false,true,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true],[false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true]⟩
def z18 : Z := ⟨0,100,[true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,false,true,false,true,true,false,true,false,true,true,false,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true,true,false,false,true,true,false,true,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true],[true,false,false,true,false,false,true,false,false,true,false,false,true]⟩
def z19 : Z := ⟨2,(-8),[true,true,false,true,true,false,true,true,false,true,true,false,true],[false,false,true,false,false,false,true,false,false,false,true,false,true,false,true,false,true,false,true,false,true,false,false,false,true,false,false,true,false,false,true,false,true,false,false,true,false,true,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true]⟩
def z20 : Z := ⟨5,6,[false,true,true,true,false,true,true,true,false,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true],[false,true,false,true,false,false,true,false,true,false,false,false,true,true,false,false,true,false,true,false,false,true,false,true,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true]⟩
def z21 : Z := ⟨4,20,[true,true,false,false,true,false,true,true,false,true,false,false,true,true,false,false,true,false,true,false,true,true,true,false,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true,true,false,true],[false,false,true,false,true,false,false,true,false,true,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true]⟩

theorem block1 : zrun parent 256 start = some z1 := by decide +kernel
theorem block2 : zrun parent 256 z1 = some z2 := by decide +kernel
theorem block3 : zrun parent 256 z2 = some z3 := by decide +kernel
theorem block4 : zrun parent 256 z3 = some z4 := by decide +kernel
theorem block5 : zrun parent 256 z4 = some z5 := by decide +kernel
theorem block6 : zrun parent 256 z5 = some z6 := by decide +kernel
theorem block7 : zrun parent 256 z6 = some z7 := by decide +kernel
theorem block8 : zrun parent 256 z7 = some z8 := by decide +kernel
theorem block9 : zrun parent 256 z8 = some z9 := by decide +kernel
theorem block10 : zrun parent 256 z9 = some z10 := by decide +kernel
theorem block11 : zrun parent 256 z10 = some z11 := by decide +kernel
theorem block12 : zrun parent 256 z11 = some z12 := by decide +kernel
theorem block13 : zrun parent 256 z12 = some z13 := by decide +kernel
theorem block14 : zrun parent 256 z13 = some z14 := by decide +kernel
theorem block15 : zrun parent 256 z14 = some z15 := by decide +kernel
theorem block16 : zrun parent 256 z15 = some z16 := by decide +kernel
theorem block17 : zrun parent 256 z16 = some z17 := by decide +kernel
theorem block18 : zrun parent 256 z17 = some z18 := by decide +kernel
theorem block19 : zrun parent 256 z18 = some z19 := by decide +kernel
theorem block20 : zrun parent 256 z19 = some z20 := by decide +kernel
theorem block21 : zrun parent 226 z20 = some z21 := by decide +kernel

theorem first_query : zrun parent 5346 start = some z21 := by
  have h1 := block1
  have h2 := join h1 block2
  have h3 := join h2 block3
  have h4 := join h3 block4
  have h5 := join h4 block5
  have h6 := join h5 block6
  have h7 := join h6 block7
  have h8 := join h7 block8
  have h9 := join h8 block9
  have h10 := join h9 block10
  have h11 := join h10 block11
  have h12 := join h11 block12
  have h13 := join h12 block13
  have h14 := join h13 block14
  have h15 := join h14 block15
  have h16 := join h15 block16
  have h17 := join h16 block17
  have h18 := join h17 block18
  have h19 := join h18 block19
  have h20 := join h19 block20
  have h21 := join h20 block21
  exact h21

theorem root_query (m : Machine) (hm : compatible parent m) :
    ∃ c, BB6Coverage.run m 5346 blank = some c ∧ readSlot c = (4,true) := by
  have hr := zrun_sound parent m hm 5346 start z21 first_query
  rw [start_embed] at hr
  exact ⟨_,hr,by rw [read_embed]; rfl⟩

theorem halt_exact (m : Machine) (hm : compatible parent m)
    (hh : m (4,true) = none) : HaltsAfter m 5346 := by
  obtain ⟨c,hc,hs⟩ := root_query m hm
  constructor
  · rw [hc]; rfl
  · rw [BB6Coverage.run,hc]
    simp [rawStep,hs,hh]

theorem whole_halt : HaltsAfter whole 5346 :=
  halt_exact whole ((parentCheck_iff parent whole).mp (by decide +kernel)) rfl

theorem exact_weighted_max (B : Nat) :
    Cover (WeightedBound B) parent ↔ 5348 ≤ B := by
  change Cover (WeightedBound B) (forgetHaltRows whole) ↔ _
  rw [cover_iff_of_checks whole (4,true) [0,1] 1 B
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro d hd; simp at hd; omega)]
  constructor
  · intro h
    have hh := h _ whole_halt
    omega
  · intro hb k hk
    have h := halting_time_unique whole k 5346 hk whole_halt
    omega

theorem cover : Cover (WeightedBound 5348) parent :=
  (exact_weighted_max _).2 (by decide)

theorem cover_million : Cover (WeightedBound 1000000) parent :=
  (exact_weighted_max _).2 (by decide)

#print axioms first_query
#print axioms root_query
#print axioms halt_exact
#print axioms exact_weighted_max
#print axioms cover
#print axioms cover_million
end BB6.Agent10F22P111
