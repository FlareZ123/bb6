import Raw132RFLE0LFRoot

namespace BB6.Agent20Raw132RFLE0LF
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut

theorem exact_cover : Cover (WeightedBound 3000) (FAR.fromCodes [7, 24, 11, 24, 13, 24, 17, 24, 21, 24, 18, 20]) :=
  Cover.leaf _ cover

#print axioms exact_cover
end BB6.Agent20Raw132RFLE0LF
