import OneLAPair
namespace BB6.Agent50OneLA17176
open BB6Coverage
def table : PartialMachine := BB6.Agent50OneLAPair.tab false
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent50OneLAPair.never false m hm
#print axioms never
end BB6.Agent50OneLA17176
