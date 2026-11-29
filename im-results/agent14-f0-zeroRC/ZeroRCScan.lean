import F0SiblingCover
import SweepPumping

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6.Agent14F0ZeroRC
open BB6Coverage BB6Coverage.Agent31Pump

def ctr : PartialMachine := FAR.fromCodes [7,13,11,24,14,21,3,16,12,11,9,17]
abbrev lead : List Bool := [true,false,true]
abbrev queue : List Bool := [true,true,false,true,false,true]
abbrev image : List Bool := [false,false,true,true,false,false]

theorem queue_micro (L R : List Bool) :
    run0 ctr 10 ⟨3,lead++queue++L,R⟩ = some ⟨3,lead++L,image++R⟩ := by rfl

theorem queue_scan (n : Nat) (L R : List Bool) :
    run0 ctr (10*n) ⟨3,lead++rep queue n++L,R⟩ = some ⟨3,lead++L,rep image n++R⟩ := by
  simpa only [List.nil_append] using sweepL ctr 3 lead [] queue image 10 (by intro L R; simpa only [List.nil_append] using queue_micro L R) n L R

def bits (s : String) : List Bool := s.toList.map (· == '1')

def counterexample : Z0 := ⟨5,bits "001110101110101110101111001111111001001111110111",[]⟩

theorem synthetic_reaches_hole : run0 ctr 1742 counterexample = none := by decide +kernel

#print axioms queue_scan
#print axioms synthetic_reaches_hole
end BB6.Agent14F0ZeroRC
