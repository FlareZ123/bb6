import D1PackedTree
import D9C2Parent
import D9C6Parent
import D9C16Parent
import D9C17Parent
import D9C18Parent
import D9C19Parent
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BB6.Agent6D1D9
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent6NormalizedPrefix BB6.Agent6D1TreeTools
def tree : Tree 3000 := .split 8 (2,true) (kids #[.closed (.cycle 0 9 true (0)),.closed (.cycle 0 9 true (0)),.covered (FAR.fromCodes [7,24,11,24,14,2,9,13,24,24,24,24]) D9C2.cover,.closed (.cycle 0 9 true (0)),.closed (.cycle 1 8 true (1)),.closed (.cycle 1 8 true (1)),.covered (FAR.fromCodes [7,24,11,24,14,6,9,13,24,24,24,24]) D9C6.cover,.closed (.cycle 1 8 true (1)),.closed (.cycle 19 3 false (3)),.closed (.cycle 6 3 true (3)),.closed (.cycle 22 3 false (6)),.closed (.cycle 2 7 true (1)),.closed (.cycle 5 4 true (3)),.closed (.cycle 5 4 true (3)),.closed (.cycle 7 2 true (3)),.closed (.cycle 5 4 true (3)),.covered (FAR.fromCodes [7,24,11,24,14,16,9,13,24,24,24,24]) D9C16.cover,.covered (FAR.fromCodes [7,24,11,24,14,17,9,13,24,24,24,24]) D9C17.cover,.covered (FAR.fromCodes [7,24,11,24,14,18,9,13,24,24,24,24]) D9C18.cover,.covered (FAR.fromCodes [7,24,11,24,14,19,9,13,24,24,24,24]) D9C19.cover])
theorem cover : Cover (WeightedBound 3000) (FAR.fromCodes [7,24,11,24,14,24,9,13,24,24,24,24]) :=
  BB6.Agent6D1PackedTree.cover 3000 [7,24,11,24,14,24,9,13,24,24,24,24] 4 tree (by decide) (by decide) (by decide) (by decide +kernel)
#print axioms cover
end BB6.Agent6D1D9
