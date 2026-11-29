import Q00400BProof
import MirrorTransport
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6BlockFAR.Q00400BMirrorConsumer
open BB6BlockFAR
def originalMachine : Table := mirrorTable BB6BlockFAR.Q00400B.machine
theorem never_original : ∀ n, ∃ c, run originalMachine n primBlank = some c := by
  apply never_of_mirror originalMachine
  intro n
  simpa [originalMachine, mirrorTable_involutive] using BB6BlockFAR.Q00400B.never n
#print axioms never_original
end BB6BlockFAR.Q00400BMirrorConsumer
