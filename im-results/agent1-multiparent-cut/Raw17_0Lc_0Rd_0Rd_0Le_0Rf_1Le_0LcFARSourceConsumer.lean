import BlockFARBridge
import Raw17_0Lc_0Rd_0Rd_0Le_0Rf_1Le_0LcFARProof
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6Generated.Raw17_0Lc_0Rd_0Rd_0Le_0Rf_1Le_0LcFAR
def literal : BB6BlockFAR.Table := fun q b =>
  ([some ⟨true,true,1⟩, none,
    some ⟨true,true,2⟩, some ⟨false,false,2⟩,
    some ⟨true,false,1⟩, some ⟨false,true,3⟩,
    some ⟨false,true,3⟩, some ⟨false,false,4⟩,
    some ⟨false,true,5⟩, none,
    some ⟨true,false,4⟩, some ⟨false,false,2⟩] : List (Option BB6BlockFAR.Move))[2*q.val+b.toNat]?.getD none
theorem exact_table : BB6BlockFAR.Raw17_0Lc_0Rd_0Rd_0Le_0Rf_1Le_0LcFAR.machine = literal := by
  funext q b
  have h : ∀ q : Fin 6, ∀ b : Bool,
      BB6BlockFAR.Raw17_0Lc_0Rd_0Rd_0Le_0Rf_1Le_0LcFAR.machine q b = literal q b := by decide
  exact h q b
def sourceTable : BB6Coverage.PartialMachine := BB6BlockFAR.partialTable literal
theorem source_never (m : BB6Coverage.Machine)
    (hm : BB6Coverage.compatible sourceTable m) : BB6Coverage.NeverHalts m := by
  apply BB6BlockFAR.transfer_never literal m hm
  rw [← exact_table]
  exact BB6BlockFAR.Raw17_0Lc_0Rd_0Rd_0Le_0Rf_1Le_0LcFAR.never
#print axioms exact_table
#print axioms source_never
end BB6Generated.Raw17_0Lc_0Rd_0Rd_0Le_0Rf_1Le_0LcFAR
