import Raw56LE24607

namespace BB6.Agent11Raw56.LE23042
open BB6Coverage

abbrev table : PartialMachine := BB6.Agent4Raw56.LE24607.table23042

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent4Raw56.LE24607.never23042 m hm

#print axioms never
end BB6.Agent11Raw56.LE23042
