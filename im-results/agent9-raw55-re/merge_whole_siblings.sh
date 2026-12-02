#!/usr/bin/env bash
set -euo pipefail
art=/tmp/raw55-whole-artifacts
out=/tmp/raw55-whole-merged
mkdir -p "$art"
# Named artifacts from successful proof jobs; verify their exact claims.
gh run download 46255517359 --repo "$GITHUB_REPOSITORY" --name raw55-ra-complete-proof --dir "$art/46255517359-ra"
gh run download 46306769544 --repo "$GITHUB_REPOSITORY" --name raw55-rb-complete-proof --dir "$art/46306769544-rb"
gh run download 46188727780 --repo "$GITHUB_REPOSITORY" --name raw55-re-complete-proof --dir "$art/46188727780-re"
gh run download 46190856366 --repo "$GITHUB_REPOSITORY" --name raw55-rf-complete-proof --dir "$art/46190856366-rf"
gh run download 46189223899 --repo "$GITHUB_REPOSITORY" --name raw55-lc-complete-proof --dir "$art/46189223899-lc"
gh run download 46206898206 --repo "$GITHUB_REPOSITORY" --name raw55-rd1-complete-proof --dir "$art/46206898206-rd1"
gh run download 46296621192 --repo "$GITHUB_REPOSITORY" --name raw55-la-complete-proof --dir "$art/46296621192-la"
gh run download 46297805600 --repo "$GITHUB_REPOSITORY" --name raw55-rb1-complete-proof --dir "$art/46297805600-rb1"
gh run download 46294951355 --repo "$GITHUB_REPOSITORY" --name raw55-rc-complete-proof --dir "$art/46294951355-rc"
python - <<'PY'
import json,pathlib
root=pathlib.Path('/tmp/raw55-whole-artifacts')
expected=[["46255517359-ra","BB6.Agent9Raw55RAAudit.all_branch",100006],["46306769544-rb","BB6.Agent9Raw55RBAudit.all_branch",100006],["46188727780-re","BB6.Agent9Raw55REAudit.all_re",7014],["46190856366-rf","BB6.Agent9Raw55RFAudit.all_branch",7014],["46189223899-lc","BB6.Agent9Raw55LCAudit.all_branch",7014],["46206898206-rd1","BB6.Agent9Raw55RD1Audit.all_branch",13000],["46296621192-la","BB6.Agent9Raw55LAAudit.all_branch",7014],["46297805600-rb1","BB6.Agent9Raw55RB1Audit.all_branch",13000],["46294951355-rc","BB6.Agent9Raw55RCAudit.all_branch",13000]]
for tag,thm,bound in expected:
    m=json.loads((root/tag/'manifest.json').read_text())
    claim=m.get('claim',{})
    assert claim.get('theorem')==thm,(tag,claim)
    assert claim.get('weighted_bound')==bound,(tag,claim)
PY
python tools/merge_lean_closure_manifests.py "$art" --output-dir "$out/compiled" --manifest "$out/manifest.json" --expected-manifests 9
python - <<'PY'
from pathlib import Path
import shutil
out=Path('/tmp/raw55-whole-merged/compiled')
for bundle in Path('/tmp/raw55-whole-artifacts').iterdir():
    src=bundle/'compiled' if (bundle/'compiled').is_dir() else bundle
    for p in src.rglob('*.lean'):
        dst=out/p.relative_to(src)
        if dst.exists():
            assert dst.read_bytes()==p.read_bytes(),str(dst)
        else:
            dst.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(p,dst)
PY
