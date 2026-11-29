import H272FinalStretch0
import H272FinalStretch1
import H272FinalStretch2
import H272FinalStretch3
import H272FinalStretch4
import H272FinalStretch5
import H272FinalStretch6
import H272FinalStretch7
import H272FinalStretch8
namespace H272FinalStretch
open H272Affine
theorem checkedPath : Rch (22, 2166395068749415480946728222) (1083197534374707740536733690, 1083197534374707740536733693) :=
  (rch_trans (rch_trans (rch_trans (rch_trans H272FinalStretch0.checkedPath H272FinalStretch1.checkedPath) (rch_trans H272FinalStretch2.checkedPath H272FinalStretch3.checkedPath)) (rch_trans (rch_trans H272FinalStretch4.checkedPath H272FinalStretch5.checkedPath) (rch_trans H272FinalStretch6.checkedPath H272FinalStretch7.checkedPath))) H272FinalStretch8.checkedPath)
#print axioms checkedPath
end H272FinalStretch
