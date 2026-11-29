import Raw56LE0LAReplay
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent4Raw56.LE0LALate
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47CanonicalFrontier
open BB6.Agent4Raw56.LE0LAMacro BB6.Agent4Raw56.LE0LAReplay

namespace M592
abbrev p := table .ld
def trace : List Cmd := [.raw 17,.transferEnd 1,.raw 10,.scanBlank 3,.raw 13,.popP 3,.transfer 4,.raw 10,.scanBlank 7,.raw 13,.popP 7,.transfer 8,.raw 10,.transfer 15,.raw 10,.transferEnd 25,.raw 10,.scanBlank 43,.raw 13,.popP 43,.transfer 44,.raw 10,.transfer 75,.raw 10,.transferEnd 125,.raw 10,.transferEnd 210,.raw 10,.scanBlank 351,.raw 29,.popP 351,.transfer 352,.raw 10,.scanBlank 586,.raw 6]
theorem checked : check .ld trace 1171436 (1,true) = true := by decide
theorem query : (knownRun p 1171436).map readSlot = some (1,true) := check_sound checked
theorem bound : ∀ m, compatible p m → WeightedBound 9000000000 m := lastBound .ld trace 1171436 9000000000 checked (by decide)
theorem cover : Cover (WeightedBound 9000000000) p := .leaf p bound
#print axioms query
#print axioms cover
end M592

namespace M593
abbrev p := table .le
def trace : List Cmd := [.raw 17,.transferEnd 1,.raw 10,.scanBlank 3,.raw 15,.popP 3,.transfer 5,.raw 10,.scanBlank 8,.raw 15,.popP 8,.transfer 10,.raw 10,.scanBlank 16,.raw 29,.popP 16,.transfer 17,.raw 10,.scanBlank 28,.raw 15,.popP 28,.transfer 30,.raw 10,.transferEnd 52,.raw 10,.scanBlank 88,.raw 15,.popP 88,.transfer 90,.raw 10,.transferEnd 150,.raw 10,.scanBlank 251,.raw 29,.popP 251,.transfer 252,.raw 10,.transfer 421,.raw 10,.scanBlank 703,.raw 29,.popP 703,.transfer 704,.raw 10,.scanBlank 1173,.raw 15,.popP 1173,.transfer 1175,.raw 10,.scanBlank 1960,.raw 15,.popP 1960,.transfer 1962,.raw 10,.transferEnd 3270,.raw 10,.scanBlank 5451,.raw 29,.popP 5451,.transfer 5452,.raw 10,.scanBlank 9086,.raw 6]
theorem checked : check .le trace 278813018 (1,true) = true := by decide
theorem query : (knownRun p 278813018).map readSlot = some (1,true) := check_sound checked
theorem bound : ∀ m, compatible p m → WeightedBound 9000000000 m := lastBound .le trace 278813018 9000000000 checked (by decide)
theorem cover : Cover (WeightedBound 9000000000) p := .leaf p bound
#print axioms query
#print axioms cover
end M593

namespace M594
abbrev p := table .lf
def trace : List Cmd := [.raw 17,.transferEnd 1,.raw 10,.scanBlank 3,.raw 21,.popP 3,.transfer 3,.raw 10,.scanBlank 6,.raw 25,.popP 6,.transfer 6,.raw 10,.scanBlank 11,.raw 49,.popP 11,.transfer 11,.raw 10,.scanBlank 20,.raw 47,.popP 20,.transfer 21,.raw 10,.transfer 36,.raw 10,.transfer 61,.raw 10,.transferEnd 105,.raw 10,.scanBlank 176,.raw 29,.popP 176,.transfer 177,.raw 10,.transfer 296,.raw 10,.scanBlank 495,.raw 21,.popP 495,.transfer 495,.raw 10,.scanBlank 826,.raw 25,.popP 826,.transfer 826,.raw 10,.transfer 1379,.raw 10,.transferEnd 2300,.raw 10,.transferEnd 3835,.raw 10,.scanBlank 6393,.raw 21,.popP 6393,.transfer 6393,.raw 10,.scanBlank 10656,.raw 25,.popP 10656,.transfer 10656,.raw 10,.scanBlank 17761,.raw 49,.popP 17761,.transfer 17761,.raw 10,.transfer 29605,.raw 10,.scanBlank 49341,.raw 6]
theorem checked : check .lf trace 8217051053 (1,true) = true := by decide
theorem query : (knownRun p 8217051053).map readSlot = some (1,true) := check_sound checked
theorem bound : ∀ m, compatible p m → WeightedBound 9000000000 m := lastBound .lf trace 8217051053 9000000000 checked (by decide)
theorem cover : Cover (WeightedBound 9000000000) p := .leaf p bound
#print axioms query
#print axioms cover
end M594

namespace M595
abbrev p := table .rc
def trace : List Cmd := [.raw 17,.transferEnd 1,.raw 10,.scanBlank 3,.raw 17,.popP 3,.transfer 4,.raw 10,.scanBlank 8,.raw 17,.popP 8,.transfer 9,.raw 10,.scanBlank 16,.raw 29,.popP 16,.transfer 17,.raw 10,.scanBlank 28,.raw 41,.popP 28,.scanBlank 31,.raw 29,.popP 31,.transfer 32,.raw 10,.scanBlank 53,.raw 41,.popP 53,.scanBlank 56,.raw 29,.popP 56,.transfer 57,.raw 10,.transfer 96,.raw 10,.transferEnd 162,.raw 10,.scanBlank 271,.raw 29,.popP 271,.transfer 272,.raw 10,.scanBlank 453,.raw 41,.popP 453,.scanBlank 456,.raw 29,.popP 456,.transfer 457,.raw 10,.scanBlank 761,.raw 6]
theorem checked : check .rc trace 1968669 (1,true) = true := by decide
theorem query : (knownRun p 1968669).map readSlot = some (1,true) := check_sound checked
theorem bound : ∀ m, compatible p m → WeightedBound 9000000000 m := lastBound .rc trace 1968669 9000000000 checked (by decide)
theorem cover : Cover (WeightedBound 9000000000) p := .leaf p bound
#print axioms query
#print axioms cover
end M595

namespace M597
abbrev p := table .re
def trace : List Cmd := [.raw 17,.transferEnd 1,.raw 10,.scanBlank 3,.raw 23,.popP 3,.transfer 5,.raw 10,.scanBlank 9,.raw 23,.popP 9,.transfer 11,.raw 10,.scanBlank 19,.raw 23,.popP 19,.transfer 21,.raw 10,.transferEnd 36,.raw 10,.scanBlank 61,.raw 29,.popP 61,.transfer 62,.raw 10,.scanBlank 103,.raw 23,.popP 103,.transfer 104,.raw 10,.scanBlank 173,.raw 23,.popP 173,.transfer 174,.raw 10,.transfer 291,.raw 10,.scanBlank 488,.raw 23,.popP 488,.transfer 490,.raw 10,.scanBlank 817,.raw 29,.popP 817,.transfer 818,.raw 10,.scanBlank 1363,.raw 23,.popP 1363,.transfer 1364,.raw 10,.scanBlank 2273,.raw 23,.popP 2273,.transfer 2274,.raw 10,.transfer 3791,.raw 10,.scanBlank 6321,.raw 29,.popP 6321,.transfer 6322,.raw 10,.scanBlank 10536,.raw 6]
theorem checked : check .re trace 374778864 (1,true) = true := by decide
theorem query : (knownRun p 374778864).map readSlot = some (1,true) := check_sound checked
theorem bound : ∀ m, compatible p m → WeightedBound 9000000000 m := lastBound .re trace 374778864 9000000000 checked (by decide)
theorem cover : Cover (WeightedBound 9000000000) p := .leaf p bound
#print axioms query
#print axioms cover
end M597

namespace M603
abbrev p := table .oneRC
def trace : List Cmd := [.raw 17,.transferEnd 1,.raw 10,.scanBlank 3,.raw 19,.popP 3,.transferEnd 5,.raw 10,.transferEnd 10,.raw 10,.scanBlank 18,.raw 19,.popP 18,.transferEnd 20,.raw 10,.transferEnd 35,.raw 10,.transferEnd 60,.raw 10,.scanBlank 101,.raw 29,.popP 101,.transfer 102,.raw 10,.transfer 171,.raw 10,.transferEnd 287,.raw 10,.transferEnd 480,.raw 10,.scanBlank 801,.raw 29,.popP 801,.transfer 802,.raw 10,.scanBlank 1336,.raw 6]
theorem checked : check .oneRC trace 6049216 (1,true) = true := by decide
theorem query : (knownRun p 6049216).map readSlot = some (1,true) := check_sound checked
theorem bound : ∀ m, compatible p m → WeightedBound 9000000000 m := lastBound .oneRC trace 6049216 9000000000 checked (by decide)
theorem cover : Cover (WeightedBound 9000000000) p := .leaf p bound
#print axioms query
#print axioms cover
end M603
end BB6.Agent4Raw56.LE0LALate
