# Agent 40 — Canonical37 export recovery

The Raw47 source-acceptance gate succeeded in producer run [46373501248](https://github.com/FlareZ123/bb6/actions/runs/46373501248), and its 27.56 GB acceptance checkpoint is safely uploaded as artifact **15359505751** (`canonical37-sweep-extension-acceptance-checkpoint`, digest `sha256:3b7bd6a5bc9ab6e4bc24a4697866799fab8bda241a83daf206ce17f77401af47`). The run failed only at export-source preparation: `export_canonical37.py` matched a one-line `readyParents` assignment, while the accepted Lean template uses the same assignment across two lines. This is a whitespace assertion failure, not a mathematical or Lean proof failure.

The exporter now normalizes template whitespace; its regression fixture is multiline. Producer preflight [46383282452](https://github.com/FlareZ123/bb6/actions/runs/46383282452) passed.

Recovery run [46385198642](https://github.com/FlareZ123/bb6/actions/runs/46385198642) is now in progress on main at head `140c271288ee0b75381b21d6578b422a5380a801`. It authenticates the old run/artifact and verifies the checkpoint at its original source revision, then revalidates the Raw112 and Raw47 source receipts at the new workflow revision before resuming source preparation and export. This avoids falsely relabelling old receipts and avoids repeating the Raw47 replay.

**Do not dispatch the Canonical37 consumer yet.** The global roster remains 37 until recovery run 46385198642 successfully uploads `canonical37-kernel-closure`. Do not rerun or duplicate the accepted Raw47 proof computation.
