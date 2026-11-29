import F368ExcursionGroup00
import F368ExcursionGroup01
import F368ExcursionGroup02
import F368ExcursionGroup03
import F368ExcursionGroup04
import F368ExcursionGroup05
import F368ExcursionGroup06
import F368ExcursionGroup07
import F368ExcursionGroup08
import F368ExcursionGroup09
import F368ExcursionGroup10
import F368ExcursionGroup11
import F368ExcursionGroup12
import F368ExcursionGroup13
import F368ExcursionGroup14
import F368ExcursionGroup15
import F368ExcursionGroup16
import F368ExcursionGroup17
import F368ExcursionGroup18
import F368ExcursionGroup19
import F368ExcursionGroup20
import F368ExcursionGroup21
import F368ExcursionGroup22
import F368ExcursionGroup23
import F368ExcursionGroup24
import F368ExcursionGroup25
import F368ExcursionGroup26
import F368ExcursionGroup27
import F368ExcursionGroup28
namespace F368.Excursion302
open Grammar BoundedExcursion
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem allRows_checked : allBuckets.all (fun b => b.all rowCheck) = true := by
  simp only [allBuckets,List.all_append,group00_checked,group01_checked,group02_checked,group03_checked,group04_checked,group05_checked,group06_checked,group07_checked,group08_checked,group09_checked,group10_checked,group11_checked,group12_checked,group13_checked,group14_checked,group15_checked,group16_checked,group17_checked,group18_checked,group19_checked,group20_checked,group21_checked,group22_checked,group23_checked,group24_checked,group25_checked,group26_checked,group27_checked,group28_checked,Bool.and_true]

theorem allRows_safe : ∀ s ∈ cleanStates, RowSafe cleanStates sourceRule 302 s :=
  closure_of_checks allRows_checked

theorem bounded_phase_trace (ps : List Bool) (h : Allowed 302 0 ps) :
    ∃ s, runTrace sourceRule [] ps = some s :=
  allowed_succeeds allRows_safe ps [] 0 (init allRows_safe root_mem) h

#print axioms allRows_safe
#print axioms bounded_phase_trace
end F368.Excursion302
