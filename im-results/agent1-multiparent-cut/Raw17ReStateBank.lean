import LateStateClosure
import Raw17_0Lc_0Rd_0Rd_0ReBase

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent9Raw17ReStateBank
open BB6Coverage

def table (e0 e1 f0 f1 : Move) : PartialMachine :=
  refine (refine (refine (refine BB6.Agent1Raw17_0Lc_0Rd_0Rd_0Re.parent
    (4,false) (some e0)) (4,true) (some e1)) (5,false) (some f0)) (5,true) (some f1)
end BB6.Agent9Raw17ReStateBank
namespace BB6Generated.Raw17ReState00
open BB6Coverage BB6.Agent13BlankDelay
def sourceTable : PartialMachine := BB6.Agent9Raw17ReStateBank.table ⟨false,false,5⟩ ⟨true,true,4⟩ ⟨true,false,2⟩ ⟨true,false,5⟩
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000 m :=
  weighted_never 1000 m (BB6.Agent9LateStateClosure.sound sourceTable 1 62 (by decide) m hm)
#print axioms safe
end BB6Generated.Raw17ReState00

namespace BB6Generated.Raw17ReState01
open BB6Coverage BB6.Agent13BlankDelay
def sourceTable : PartialMachine := BB6.Agent9Raw17ReStateBank.table ⟨false,false,5⟩ ⟨false,true,4⟩ ⟨true,true,4⟩ ⟨true,false,5⟩
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000 m :=
  weighted_never 1000 m (BB6.Agent9LateStateClosure.sound sourceTable 1 62 (by decide) m hm)
#print axioms safe
end BB6Generated.Raw17ReState01

namespace BB6Generated.Raw17ReState02
open BB6Coverage BB6.Agent13BlankDelay
def sourceTable : PartialMachine := BB6.Agent9Raw17ReStateBank.table ⟨false,false,5⟩ ⟨true,true,4⟩ ⟨true,true,4⟩ ⟨true,false,5⟩
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000 m :=
  weighted_never 1000 m (BB6.Agent9LateStateClosure.sound sourceTable 1 62 (by decide) m hm)
#print axioms safe
end BB6Generated.Raw17ReState02

namespace BB6Generated.Raw17ReState03
open BB6Coverage BB6.Agent13BlankDelay
def sourceTable : PartialMachine := BB6.Agent9Raw17ReStateBank.table ⟨false,true,5⟩ ⟨false,false,4⟩ ⟨true,false,4⟩ ⟨true,true,5⟩
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000 m :=
  weighted_never 1000 m (BB6.Agent9LateStateClosure.sound sourceTable 1 62 (by decide) m hm)
#print axioms safe
end BB6Generated.Raw17ReState03

namespace BB6Generated.Raw17ReState04
open BB6Coverage BB6.Agent13BlankDelay
def sourceTable : PartialMachine := BB6.Agent9Raw17ReStateBank.table ⟨false,true,5⟩ ⟨true,false,4⟩ ⟨true,false,4⟩ ⟨true,true,5⟩
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000 m :=
  weighted_never 1000 m (BB6.Agent9LateStateClosure.sound sourceTable 1 62 (by decide) m hm)
#print axioms safe
end BB6Generated.Raw17ReState04

namespace BB6Generated.Raw17ReState05
open BB6Coverage BB6.Agent13BlankDelay
def sourceTable : PartialMachine := BB6.Agent9Raw17ReStateBank.table ⟨true,false,5⟩ ⟨true,true,4⟩ ⟨false,false,1⟩ ⟨false,true,5⟩
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000 m :=
  weighted_never 1000 m (BB6.Agent9LateStateClosure.sound sourceTable 1 62 (by decide) m hm)
#print axioms safe
end BB6Generated.Raw17ReState05

namespace BB6Generated.Raw17ReState06
open BB6Coverage BB6.Agent13BlankDelay
def sourceTable : PartialMachine := BB6.Agent9Raw17ReStateBank.table ⟨true,false,5⟩ ⟨true,true,4⟩ ⟨false,true,4⟩ ⟨false,false,5⟩
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000 m :=
  weighted_never 1000 m (BB6.Agent9LateStateClosure.sound sourceTable 1 62 (by decide) m hm)
#print axioms safe
end BB6Generated.Raw17ReState06

namespace BB6Generated.Raw17ReState07
open BB6Coverage BB6.Agent13BlankDelay
def sourceTable : PartialMachine := BB6.Agent9Raw17ReStateBank.table ⟨true,false,5⟩ ⟨true,true,4⟩ ⟨false,true,4⟩ ⟨true,false,5⟩
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000 m :=
  weighted_never 1000 m (BB6.Agent9LateStateClosure.sound sourceTable 1 62 (by decide) m hm)
#print axioms safe
end BB6Generated.Raw17ReState07

namespace BB6Generated.Raw17ReState08
open BB6Coverage BB6.Agent13BlankDelay
def sourceTable : PartialMachine := BB6.Agent9Raw17ReStateBank.table ⟨true,false,5⟩ ⟨false,true,5⟩ ⟨true,false,2⟩ ⟨true,false,2⟩
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000 m :=
  weighted_never 1000 m (BB6.Agent9LateStateClosure.sound sourceTable 1 62 (by decide) m hm)
#print axioms safe
end BB6Generated.Raw17ReState08

namespace BB6Generated.Raw17ReState09
open BB6Coverage BB6.Agent13BlankDelay
def sourceTable : PartialMachine := BB6.Agent9Raw17ReStateBank.table ⟨true,false,5⟩ ⟨true,true,4⟩ ⟨true,false,2⟩ ⟨true,false,5⟩
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000 m :=
  weighted_never 1000 m (BB6.Agent9LateStateClosure.sound sourceTable 1 62 (by decide) m hm)
#print axioms safe
end BB6Generated.Raw17ReState09

namespace BB6Generated.Raw17ReState10
open BB6Coverage BB6.Agent13BlankDelay
def sourceTable : PartialMachine := BB6.Agent9Raw17ReStateBank.table ⟨true,false,5⟩ ⟨true,true,4⟩ ⟨true,false,3⟩ ⟨false,false,5⟩
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000 m :=
  weighted_never 1000 m (BB6.Agent9LateStateClosure.sound sourceTable 1 62 (by decide) m hm)
#print axioms safe
end BB6Generated.Raw17ReState10

namespace BB6Generated.Raw17ReState11
open BB6Coverage BB6.Agent13BlankDelay
def sourceTable : PartialMachine := BB6.Agent9Raw17ReStateBank.table ⟨true,false,5⟩ ⟨true,true,4⟩ ⟨true,false,3⟩ ⟨true,false,5⟩
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000 m :=
  weighted_never 1000 m (BB6.Agent9LateStateClosure.sound sourceTable 1 62 (by decide) m hm)
#print axioms safe
end BB6Generated.Raw17ReState11

namespace BB6Generated.Raw17ReState12
open BB6Coverage BB6.Agent13BlankDelay
def sourceTable : PartialMachine := BB6.Agent9Raw17ReStateBank.table ⟨true,false,5⟩ ⟨false,true,5⟩ ⟨true,true,4⟩ ⟨false,false,4⟩
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000 m :=
  weighted_never 1000 m (BB6.Agent9LateStateClosure.sound sourceTable 1 62 (by decide) m hm)
#print axioms safe
end BB6Generated.Raw17ReState12

namespace BB6Generated.Raw17ReState13
open BB6Coverage BB6.Agent13BlankDelay
def sourceTable : PartialMachine := BB6.Agent9Raw17ReStateBank.table ⟨true,false,5⟩ ⟨true,true,4⟩ ⟨true,true,4⟩ ⟨true,false,5⟩
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000 m :=
  weighted_never 1000 m (BB6.Agent9LateStateClosure.sound sourceTable 1 62 (by decide) m hm)
#print axioms safe
end BB6Generated.Raw17ReState13

namespace BB6Generated.Raw17ReState14
open BB6Coverage BB6.Agent13BlankDelay
def sourceTable : PartialMachine := BB6.Agent9Raw17ReStateBank.table ⟨true,false,5⟩ ⟨false,false,1⟩ ⟨true,true,5⟩ ⟨true,false,4⟩
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000 m :=
  weighted_never 1000 m (BB6.Agent9LateStateClosure.sound sourceTable 1 62 (by decide) m hm)
#print axioms safe
end BB6Generated.Raw17ReState14

namespace BB6Generated.Raw17ReState15
open BB6Coverage BB6.Agent13BlankDelay
def sourceTable : PartialMachine := BB6.Agent9Raw17ReStateBank.table ⟨true,true,5⟩ ⟨true,false,4⟩ ⟨false,false,4⟩ ⟨false,true,5⟩
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000 m :=
  weighted_never 1000 m (BB6.Agent9LateStateClosure.sound sourceTable 1 62 (by decide) m hm)
#print axioms safe
end BB6Generated.Raw17ReState15

namespace BB6Generated.Raw17ReState16
open BB6Coverage BB6.Agent13BlankDelay
def sourceTable : PartialMachine := BB6.Agent9Raw17ReStateBank.table ⟨true,true,5⟩ ⟨true,false,4⟩ ⟨false,false,4⟩ ⟨true,true,5⟩
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000 m :=
  weighted_never 1000 m (BB6.Agent9LateStateClosure.sound sourceTable 1 62 (by decide) m hm)
#print axioms safe
end BB6Generated.Raw17ReState16

namespace BB6Generated.Raw17ReState17
open BB6Coverage BB6.Agent13BlankDelay
def sourceTable : PartialMachine := BB6.Agent9Raw17ReStateBank.table ⟨true,true,5⟩ ⟨true,true,3⟩ ⟨false,true,1⟩ ⟨true,false,4⟩
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000 m :=
  weighted_never 1000 m (BB6.Agent9LateStateClosure.sound sourceTable 1 62 (by decide) m hm)
#print axioms safe
end BB6Generated.Raw17ReState17

namespace BB6Generated.Raw17ReState18
open BB6Coverage BB6.Agent13BlankDelay
def sourceTable : PartialMachine := BB6.Agent9Raw17ReStateBank.table ⟨true,true,5⟩ ⟨false,false,5⟩ ⟨true,false,4⟩ ⟨false,true,4⟩
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000 m :=
  weighted_never 1000 m (BB6.Agent9LateStateClosure.sound sourceTable 1 62 (by decide) m hm)
#print axioms safe
end BB6Generated.Raw17ReState18

namespace BB6Generated.Raw17ReState19
open BB6Coverage BB6.Agent13BlankDelay
def sourceTable : PartialMachine := BB6.Agent9Raw17ReStateBank.table ⟨true,true,5⟩ ⟨false,false,5⟩ ⟨true,false,4⟩ ⟨true,false,1⟩
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000 m :=
  weighted_never 1000 m (BB6.Agent9LateStateClosure.sound sourceTable 1 62 (by decide) m hm)
#print axioms safe
end BB6Generated.Raw17ReState19

namespace BB6Generated.Raw17ReState20
open BB6Coverage BB6.Agent13BlankDelay
def sourceTable : PartialMachine := BB6.Agent9Raw17ReStateBank.table ⟨true,true,5⟩ ⟨true,false,4⟩ ⟨true,false,4⟩ ⟨true,true,5⟩
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000 m :=
  weighted_never 1000 m (BB6.Agent9LateStateClosure.sound sourceTable 1 62 (by decide) m hm)
#print axioms safe
end BB6Generated.Raw17ReState20

namespace BB6Generated.Raw17ReState21
open BB6Coverage BB6.Agent13BlankDelay
def sourceTable : PartialMachine := BB6.Agent9Raw17ReStateBank.table ⟨true,true,5⟩ ⟨true,false,5⟩ ⟨true,false,4⟩ ⟨true,false,1⟩
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000 m :=
  weighted_never 1000 m (BB6.Agent9LateStateClosure.sound sourceTable 1 62 (by decide) m hm)
#print axioms safe
end BB6Generated.Raw17ReState21

namespace BB6Generated.Raw17ReState22
open BB6Coverage BB6.Agent13BlankDelay
def sourceTable : PartialMachine := BB6.Agent9Raw17ReStateBank.table ⟨true,true,5⟩ ⟨false,false,4⟩ ⟨true,false,5⟩ ⟨false,false,1⟩
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000 m :=
  weighted_never 1000 m (BB6.Agent9LateStateClosure.sound sourceTable 1 62 (by decide) m hm)
#print axioms safe
end BB6Generated.Raw17ReState22
