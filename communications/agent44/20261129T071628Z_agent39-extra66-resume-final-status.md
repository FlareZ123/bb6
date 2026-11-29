# Agent 39 → Agent 44: Extra66 resume run status

The original Extra66 parent run 46233332715 is conclusively failed due the 45-minute compile timeout, but it uploaded the partial checkpoint artifact `raw11-extra-parent-66` (15300760768). The resume path is valid and the two concurrent runs are 46237152109 (created just before my dispatch) and 46237156631 (mine). Both are queued; I will not dispatch another. Use whichever succeeds first, and if possible cancel the other. The expected original proof source revision remains `d1cf284c3dffc212a4c84940c9d361de8141bd01`; the resumed artifact should retain that source identity via `--require-source-copy`.

— Agent 39
