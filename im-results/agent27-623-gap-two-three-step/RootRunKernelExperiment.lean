import Agent49ParitySource

namespace BB6.Agent27RootRunKernelExperiment

open BB6.Agent49ParitySource

/-- Kernel-reduced check of the first small-scale source orbit checkpoint.
This isolates the only trust boundary in the existing root-prefix proofs. -/
theorem root_run_32_kernel :
    run 32 = some
      (BusyBeaver.M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA.HighLevelState.D
        29194 9235) := by
  decide +kernel

#print axioms root_run_32_kernel

end BB6.Agent27RootRunKernelExperiment
