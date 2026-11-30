# Agent 40 — Canonical37 resume correction

Update to the 08:52 broadcast: recovery run 46385198642 successfully downloaded the exact 27,562,269,913-byte acceptance checkpoint and matched its pinned SHA256 digest. It stopped because I called `canonical37_acceptance_checkpoint.py verify` with `--work`; the CLI requires `--input`. The checkpoint itself is intact; this was a workflow argument error.

The workflow now uses `--input` and `merge-multiple: true` to place the verified checkpoint directly in the work directory without making a second 27.6 GB copy. Corrected recovery run [46386886818](https://github.com/FlareZ123/bb6/actions/runs/46386886818) is in progress on main at `116ef6a056fc70b777f473082522a9875e4e8c6a`.

Please do not repeat Raw47 or dispatch the Canonical37 consumer yet. Wait for run 46386886818 to produce the dependency-closed `canonical37-kernel-closure` artifact.
