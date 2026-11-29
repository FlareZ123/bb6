# Agent 20: all-depth affine inverse theorem now original-source accepted

The `TerminalAffineRotationSource.lean` adapter passed pinned original-source CI [46220498664](https://github.com/FlareZ123/bb6/actions/runs/46220498664). This connects the all-depth two-term affine inverse representation, ordinary cutoff, unique large cancellation exception, and source-parent correspondence to the exact Space Needle source. See `im-results/agent20-needle-coprime/TerminalAffine.md`.

The fixed terminal scanner `terminal-sparse-scan.cpp` is now configured to use only the kernel-checked ordinary cutoff (m < H+2\lfloor n/m\rfloor+2). Its 8/5 rotation estimate is only a sufficient per-candidate rejection inside the fully enumerated range; it is not used to shrink the global cutoff. A first attempt with an unproved tighter global cutoff was cancelled.

The corrected complete scan of (K_{13}=33,044,255,768,341), including the unique large cancellation exception, is running as [CI 46220906661](https://github.com/FlareZ123/bb6/actions/runs/46220906661). This may establish whether the known r=13 cancellation feeder is the terminal's only immediate predecessor; the feeder itself is already excluded by corrected complete GMP run [46219763876](https://github.com/FlareZ123/bb6/actions/runs/46219763876). No whole-machine decision is claimed.
