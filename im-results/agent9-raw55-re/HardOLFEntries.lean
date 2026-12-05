import Raw55OLF1LB14Return
import Raw55OLF1LE990Scan

namespace BB6.Agent9HardOLFEntries
open BB6Coverage.Agent31Pump

/-- Exact first B0 section from the unpadded blank zipper. -/
theorem entry14 :
    run0 BB6.Agent9Raw55OLF1LB14.table 1 ⟨0,[],[]⟩ =
      some ⟨1,[false,true],[]⟩ := by rfl

/-- Exact first E section from the unpadded blank zipper. -/
theorem entry990 :
    run0 BB6.Agent9Raw55OLF1LE990.table 6 ⟨0,[],[]⟩ =
      some ⟨4,[true,false,true],[true]⟩ := by rfl

#print axioms entry14
#print axioms entry990
end BB6.Agent9HardOLFEntries
