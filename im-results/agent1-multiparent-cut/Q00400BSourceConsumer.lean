import BlockFARBridge
import Q00400BMirrorConsumer
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6Generated.Q00400B
def literal : BB6BlockFAR.Table := fun q b =>
  ([some ⟨true,true,1⟩, some ⟨true,false,0⟩,
    some ⟨true,true,2⟩, some ⟨true,true,3⟩,
    some ⟨false,false,1⟩, some ⟨false,true,4⟩,
    some ⟨false,false,4⟩, some ⟨false,true,5⟩,
    none, some ⟨true,false,0⟩,
    some ⟨true,true,0⟩, some ⟨true,true,2⟩] : List (Option BB6BlockFAR.Move))[2*q.val+b.toNat]?.getD none
theorem exact_table : BB6BlockFAR.Q00400BMirrorConsumer.originalMachine = literal := by
  funext q b
  have h : ∀ q : Fin 6, ∀ b : Bool, BB6BlockFAR.Q00400BMirrorConsumer.originalMachine q b = literal q b := by decide
  exact h q b
def sourceTable : BB6Coverage.PartialMachine := BB6BlockFAR.partialTable literal
theorem source_never (m : BB6Coverage.Machine) (hm : BB6Coverage.compatible sourceTable m) :
    BB6Coverage.NeverHalts m := by
  apply BB6BlockFAR.transfer_never literal m hm
  rw [← exact_table]
  exact BB6BlockFAR.Q00400BMirrorConsumer.never_original
theorem cover (B : Nat) : BB6Coverage.Cover (BB6Coverage.DecidedBelow B) sourceTable :=
  .leaf sourceTable (fun m hm => Or.inl (source_never m hm))
#print axioms exact_table
#print axioms source_never
#print axioms cover
end BB6Generated.Q00400B
