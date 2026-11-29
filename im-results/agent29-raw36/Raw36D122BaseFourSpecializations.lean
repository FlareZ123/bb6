import Raw36D122BaseFourVariants

set_option maxRecDepth 100000
set_option maxHeartbeats 0

open BB6Coverage

/-!
Specialize the five parameterized base-four variant theorems to the exact
literal tables used by the D122 residual bank. The recent-cover generator
expects each manual witness to expose a fixed `table` and `never` theorem.
-/

namespace BB6.Agent29D122BaseFourSpecializations

namespace LC
def table : PartialMachine := BB6.Agent29D122BaseFourVariants.table_lc
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  exact BB6.Agent29D122BaseFourVariants.never .lc m
    (by simpa [table, BB6.Agent29D122BaseFourVariants.table] using hm)
end LC

namespace LD
def table : PartialMachine := BB6.Agent29D122BaseFourVariants.table_ld
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  exact BB6.Agent29D122BaseFourVariants.never .ld m
    (by simpa [table, BB6.Agent29D122BaseFourVariants.table] using hm)
end LD

namespace LE
def table : PartialMachine := BB6.Agent29D122BaseFourVariants.table_le
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  exact BB6.Agent29D122BaseFourVariants.never .le m
    (by simpa [table, BB6.Agent29D122BaseFourVariants.table] using hm)
end LE

namespace RD
def table : PartialMachine := BB6.Agent29D122BaseFourVariants.table_rd
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  exact BB6.Agent29D122BaseFourVariants.never .rd m
    (by simpa [table, BB6.Agent29D122BaseFourVariants.table] using hm)
end RD

namespace RE
def table : PartialMachine := BB6.Agent29D122BaseFourVariants.table_re
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  exact BB6.Agent29D122BaseFourVariants.never .re m
    (by simpa [table, BB6.Agent29D122BaseFourVariants.table] using hm)
end RE

end BB6.Agent29D122BaseFourSpecializations
