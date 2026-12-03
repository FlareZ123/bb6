#!/usr/bin/env bash
# Exact literal pilot beyond E0=1LD. Uses the existing Raw132 source gate.
set -euo pipefail
REPO="$(cd "${GITHUB_WORKSPACE:-$PWD}" && pwd)"
ROOT="$REPO/im-results/agent2-raw132"
TOOLS="$REPO/im-results/agent20-raw132/raw132-packed-tools.tar.gz"
HELP="$REPO/im-results/agent47-raw132-rfla"
prefix="$1"
case "$prefix" in
  Raw132E01LCD1[01][LR][A-F]) move="${prefix#Raw132E01LCD1}"; table="1RB---1RC---0RD---0RE${move}1LC---------"; cut=5
    [[ "$move" != *F ]] || cut=6 ;;
  *) echo "unknown literal root: $prefix" >&2; exit 2 ;;
esac
tag="$prefix"
WORK="${RUNNER_TEMP:-/tmp}/raw132-branch"
mkdir -p "$WORK"; cd "$WORK"
trap 'rm -f "$WORK/deps" "$WORK/packed"' EXIT
echo "21ba040da6d75dcf9742e63df636423bb07678cf40b0557b03b5efc2c6d992cf  $TOOLS" | sha256sum -c -
tar -xzf "$TOOLS"
depsdir="$(find /tmp/raw132-deps -name BB6Coverage.olean -printf '%h\n' | head -n 1)"
packdir="$(find /tmp/raw132-raw30 -name PackedCut.olean -printf '%h\n' | head -n 1)"
scanner="$(find /tmp/raw132-raw133 -name discover -type f -print -quit)"
test -n "$depsdir"; test -n "$packdir"; test -n "$scanner"
cp "$scanner" ./discover; chmod +x ./discover
ln -sfn "$depsdir" deps; ln -sfn "$packdir" packed
cp "$REPO/im-results/agent32-raw42/run42.py" .
cp "$ROOT"/{emit_e0_branch.py,emit_ld_sibling.py} .
cp "$HELP"/{group_trees.py,build_rfla.py} .
# All seven unresolved LC branch discoveries and the pilot completed; reuse their exact diagnostic artifacts instead
# of rescanning. The artifact digest identifies the whole original zip.
artifact_id=""; artifact_sha=""
case "$prefix" in
  Raw132E01LCD10RF) artifact_id="15464149047"; artifact_sha="135e61db405840858d34018c0ffa76ddeca1dfd5c854f13fa48f7da6621e31c3" ;;
  Raw132E01LCD11RF) artifact_id="15464883157"; artifact_sha="31359dc3e9cf182164d44b6a322f403c44b53b9d973e7b4282c47a9ee1a06327" ;;
  Raw132E01LCD11LF) artifact_id="15465472203"; artifact_sha="00b13054c797c62237e31ca7b2927428f5762f468fe72119a188d75df89909d7" ;;
  Raw132E01LCD11RE) artifact_id="15466470434"; artifact_sha="18d968f3205eb9af865f4aba27fd3ddaa28bff6175c324bb4e98ddac9a5fb129" ;;
  Raw132E01LCD11LE) artifact_id="15465546775"; artifact_sha="4b8f7eb085ab17b24d1c57876ff6ba577baf5aac7eca0beb4443dcf8b510a3e0" ;;
  Raw132E01LCD10LE) artifact_id="15465636511"; artifact_sha="ffbbd8de8d8052dfa8abe09904443e809cf37e74eb5f4087f29e4101b1cafc5e" ;;
  Raw132E01LCD11LB) artifact_id="15464938531"; artifact_sha="7f0ca3069c318785726d3c185e12221dbb5ee57abde7b7e0d30c06b6e7418cdc" ;;
  Raw132E01LCD11LA) artifact_id="15464444457"; artifact_sha="99dc4e56fa19ea3ba99a25b5edb573738fc445c8f4b6298cdd3f0469c6f8f896" ;;
esac
if [[ -n "$artifact_id" ]]; then
  gh api "repos/FlareZ123/bb6/actions/artifacts/$artifact_id/zip" > "$WORK/discovery-pilot.zip"
  echo "$artifact_sha  $WORK/discovery-pilot.zip" | sha256sum -c -
  unzip -q "$WORK/discovery-pilot.zip" -d "$WORK/recovered"
  recovered="$(find "$WORK/recovered" -type f -name "$tag.final" -printf '%h\n' | head -n 1)"
  test -n "$recovered"
  for f in "$tag.tsv" "$tag-input.txt" "$tag.ngram" "$tag.run" "$tag.extra-ngram" "$tag.final" discovery.sha256; do
    cp "$recovered/$f" .
  done
  sha256sum -c discovery.sha256
else
  g++ -O3 -std=c++17 "$REPO/im-results/agent1-ngram/ngram.cpp" -o ngram
  ./discover "$table" "$cut" 10000 6 - - "$tag"
  awk '{print NR-1,$1}' "$tag.open" > "$tag-input.txt"
  ./ngram 10 < "$tag-input.txt" > "$tag.ngram" 2> "$tag.remaining"
  python3 run42.py < "$tag.remaining" > "$tag.run" 2> "$tag.run-open"
  ./ngram 12 < "$tag.run-open" > "$tag.extra-ngram" 2> "$tag.final"
  sha256sum "$tag.tsv" "$tag-input.txt" "$tag.ngram" "$tag.run" "$tag.extra-ngram" "$tag.final" > discovery.sha256
fi
wc -l "$tag.tsv" "$tag-input.txt" "$tag.ngram" "$tag.run" "$tag.extra-ngram" "$tag.final"
cat "$tag.final"
# The generator enforces exact roster equality. No unproved residual can
# be silently dropped; the shared workflow retains the discovery artifact
# even on failure. For the initial pilot no hard-map is supplied.
hardmap="$ROOT/$prefix.hard.tsv"
python3 emit_e0_branch.py --tag "$tag" --prefix "$prefix" --table "$table" --out proof --hard-map "$hardmap"
mkdir -p hardproof
# Resume timed-out builds from their immutable, authenticated source-prefix
# artifacts. Discovery is still reconstructed and the hard-map gate still runs.
resume=""
case "$prefix" in
  Raw132E01LCD11LF) resume_id=15578662671; resume_sha=f63aca1bea9daaf145c190313a31b21d402c4a3bedc565b4598126e7fc63083a ;;
  Raw132E01LCD11RE) resume_id=15578916900; resume_sha=1d74835b625aa00b24b4e2671826819f34dfa83f88613f7793521cf1da204979 ;;
  Raw132E01LCD11LE) resume_id=15710658888; resume_sha=c756958876f6272a1b879ab79b5571edf58da116239fd79faaad566c848f9637 ;;
  Raw132E01LCD11RF) resume_id=15709908328; resume_sha=587cf72e4fd927ff9f3116bd63ccc6a2c23d8af4be077d4a8cd1517eeaa65179 ;;
  *) resume_id="" ;;
esac
if [[ -n "$resume_id" ]]; then
  gh api "repos/FlareZ123/bb6/actions/artifacts/$resume_id/zip" > "$WORK/resume-prefix.zip"
  echo "$resume_sha  $WORK/resume-prefix.zip" | sha256sum -c -
  # Extract only the source DAG, its logs/objects, and the hardproof manifests.
  unzip -q "$WORK/resume-prefix.zip" -d "$WORK/resume-prefix"
  rm "$WORK/resume-prefix.zip"
  resume="$(find "$WORK/resume-prefix" -name sources.sha256 -printf '%h\n' | head -n 1)"
  test -n "$resume"; test -f "$resume/proof/order.txt"
  test -d "$resume/hardproof"
  (cd "$resume/proof"; sha256sum -c "$resume/sources.sha256") > "$WORK/resume-source-audit.log"
fi
# Resolve the pinned compiler serially before spawning parallel Lean jobs.
# Elan's lazy installer races when multiple children invoke its shim.
(cd "$REPO"; elan run leanprover/lean4:v4.36.0-rc2 lean --version)
export LEAN="$(cd "$REPO"; elan which lean)"
test -x "$LEAN"
"$LEAN" --version | grep -F '4.36.0-rc2'
if [[ "$prefix" == Raw132E01LCD10RF ]]; then
  # The exact two hard leaves have an accepted original-source closure.
  # Authenticate and reuse its compiled dependencies, not another proof search.
  gh api repos/FlareZ123/bb6/actions/artifacts/15464019780/zip > "$WORK/lc-hard.zip"
  echo "24637aed23486c420863d8b0afe2ecb8a6b75766b280f4f6263cd271622e72f8  $WORK/lc-hard.zip" | sha256sum -c -
  unzip -q "$WORK/lc-hard.zip" -d "$WORK/lc-hard"
  src="$(find "$WORK/lc-hard" -type f -name Raw132LCRunPair.olean -printf '%h\n' | head -n 1)"
  test -n "$src"
  cp -a "$src"/. "$WORK/hardproof/"
elif [[ -s "$hardmap" ]]; then
  mapfile -t roots < <(awk '{print $3}' "$hardmap" | sort -u)
  for mod in "${roots[@]}"; do
    reuse=()
    if [[ -n "$resume" && -f "$resume/hardproof-$mod.json" ]]; then
      reuse=(--precompiled-manifest "$resume/hardproof-$mod.json" --precompiled-dir "$resume/hardproof")
    fi
    (cd "$REPO"; python tools/lean_compile_closure.py --lean "$LEAN" --workdir "$WORK/hardproof" --jobs 2 --manifest "$WORK/hardproof-$mod.json" "${reuse[@]}" "$ROOT/$mod.lean") 2>&1 | tee "$WORK/hardproof-$mod.log"
  done
fi
python3 group_trees.py proof 90000
(cd proof; sha256sum $(sed 's/$/.lean/' order.txt)) > sources.sha256
jobs=2
if [[ $(awk '/MemTotal/{print $2}' /proc/meminfo) -ge 12000000 ]]; then jobs=3; fi
if [[ -n "$resume" ]]; then
  cmp "$WORK/sources.sha256" "$resume/sources.sha256"
  python3 "$ROOT/resume_e0_build.py" proof "$jobs" "$resume/proof" | tee build.log
  # The old ZIP is not part of the new source-closure artifact.
  rm -rf "$WORK/resume-prefix"
else
  python3 build_rfla.py proof "$jobs" | tee build.log
fi
export LEAN_PATH="$WORK/proof:$depsdir:$packdir:$WORK/hardproof"
cp "$ROOT/$prefix.lean" "$WORK/$prefix.lean"
"$LEAN" -j1 -o "$WORK/$prefix.olean" "$WORK/$prefix.lean" 2>&1 | tee root.log
python3 - "$prefix" <<'PY'
import re,sys
name=f'BB6.Agent20{sys.argv[1]}.exact_cover'
log=open('root.log').read()
m=re.search(r"'"+re.escape(name)+r"' depends on axioms: \[([^\]]*)\]",log)
assert m,(name,log)
assert set(x.strip() for x in m.group(1).split(',') if x.strip()) <= {'propext','Classical.choice','Quot.sound'}
assert 'sorryAx' not in log
print('PASS',name,m.group(1))
PY
