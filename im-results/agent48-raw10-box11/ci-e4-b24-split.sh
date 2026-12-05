#!/usr/bin/env bash
# Exact-source resumable prepare/shard/join for B24 (conditional), B18 and B22.
# A previous 65-minute monolithic gate timed out at Shard826; keep the hard
# bank and distribute independent shards instead of increasing a timeout.
set -euo pipefail
stage="${1:?package|shard|join}"
WORK=/tmp/box11-e2
Z=/tmp/box11-zips
b="${B:-24}"
e="${E:-4}"
[[ ( "$e" == 4 && ( "$b" == 18 || "$b" == 22 || "$b" == 24 ) ) || ( "$e" == 2 && ( "$b" == 4 || "$b" == 20 || "$b" == 22 || "$b" == 24 ) ) ]]
P="E${e}B$b"
export P
ROOT="${GITHUB_WORKSPACE:?}"
D="$ROOT/im-results/agent48-raw10-box11"
if [[ "$stage" == package ]]; then
  cd "$WORK"
  test -s "$P"External.olean
  mkdir -p /tmp/box11-b24-prepared
  # The exact base archives are separately recovered by every consumer.
  # Keep all newly compiled work-root dependencies and the entire source DAG.
  find . -maxdepth 1 -type f \( -name '*.lean' -o -name '*.olean' -o -name '*.log' -o -name 'compile_e2.py' \) -print0 | sort -z > /tmp/box11-b24-files
  xargs -0 sha256sum < /tmp/box11-b24-files > /tmp/box11-b24-prepared/FILES.sha256
  tar czf /tmp/box11-b24-prepared/prepared.tar.gz --null -T /tmp/box11-b24-files
  sha256sum /tmp/box11-b24-prepared/prepared.tar.gz | cut -d' ' -f1 > /tmp/box11-b24-prepared/PACKAGE.sha256
  find . -maxdepth 1 -name "$P"'Shard*.lean' | wc -l > /tmp/box11-b24-prepared/SHARDS
  git -C "$ROOT" rev-parse HEAD > /tmp/box11-b24-prepared/SOURCE_REV
  printf '%s\n' "$e/$b" > /tmp/box11-b24-prepared/BRANCH
  exit 0
fi
: "${GH_TOKEN:?GitHub Actions token}"
prep=/tmp/box11-b24-prepared
branch_record="$(cat "$prep/BRANCH")"
# The exact pre-E2 prepare artifact stored only B; permit it only for a pinned E4 recovery.
[[ "$branch_record" == "$e/$b" || ( "$branch_record" == "$b" && "$e" == 4 && -n "${EXPECTED_SOURCE_REV:-}" ) ]]
[[ "$(cat "$prep/SOURCE_REV")" == "${EXPECTED_SOURCE_REV:-$(git -C "$ROOT" rev-parse HEAD)}" ]]
[[ "$(sha256sum "$prep/prepared.tar.gz" | cut -d' ' -f1)" == "$(cat "$prep/PACKAGE.sha256")" ]]
mkdir -p "$WORK/deps" "$Z"
for id in 15158192432 15250836225; do
  gh api "repos/$GITHUB_REPOSITORY/actions/artifacts/$id/zip" > "$Z/$id.zip"
done
printf '%s\n' \
 '783b0daa58f8d42e6bc49bb29b6cb743b70acc6070337faa2686aa02379c55e9  /tmp/box11-zips/15158192432.zip' \
 'bf8ed92ad5dc8a2ef10c0c86df6602c82afcf027d2cf149ff960239ef5b33706  /tmp/box11-zips/15250836225.zip' | sha256sum -c -
unzip -q "$Z/15158192432.zip" -d "$WORK/deps"
unzip -p "$Z/15250836225.zip" | tar xz -C "$WORK"
cd "$WORK"
tar xzf "$prep/prepared.tar.gz"
sha256sum --quiet -c "$prep/FILES.sha256"
export LEAN_PATH="$WORK:$WORK/deps/tmp/a49-raw10-box6-probe:$WORK/deps/tmp/a49-box6-proof"
n="$(cat "$prep/SHARDS")"
[[ "$n" =~ ^[0-9]+$ && "$n" -gt 8 ]]
if [[ "$stage" == shard ]]; then
  i="${2:?matrix index}"
  [[ "$i" =~ ^[0-7]$ ]]
  start=$((n*i/8))
  end=$((n*(i+1)/8))
  if [[ -n "${RESCUE_PART:-}" ]]; then
    [[ "$e" == 4 && ( "$b" == 18 || "$b" == 22 ) ]]
    g="${RESCUE_GROUP:-1}"
    a="${RESCUE_HEAVY_A:-131}"
    b2="${RESCUE_HEAVY_B:-138}"
    echo "Rescue group=$i range=[$start,$end) heavy=$a,$b2"
    if [[ "$b" == 22 && "$i" == 5 ]]; then
      [[ "$RESCUE_PART" =~ ^chunk[0-7]$ ]]
      k="${RESCUE_PART#chunk}"; lo="$start"; len=$((end-lo))
      start=$((lo+len*k/8)); end=$((lo+len*(k+1)/8))
    elif [[ "$b" == 22 ]]; then
      [[ "$i" == 2 && "$start" -lt 377 && "$end" -gt 377 ]]
      case "$RESCUE_PART" in
        low0|low1|low2|low3)
          k="${RESCUE_PART#low}"; lo="$start"; len=$((377-lo))
          start=$((lo+len*k/4)); end=$((lo+len*(k+1)/4));;
        shard377) start=377; end=378;;
        high) start=378;;
        *) exit 2;;
      esac
    else
    [[ "$i" == "$g" && "$start" -le "$a" && "$end" -ge "$((b2+1))" && "$a" -lt "$b2" ]]
    case "$RESCUE_PART" in
      low) end="$a";;
      "shard$a") start="$a"; end=$((a+1));;
      middle) start=$((a+1)); end="$b2";;
      "shard$b2") start="$b2"; end=$((b2+1));;
      high) start=$((b2+1));;
      *) exit 2;;
    esac
    fi
  fi
  export start end
  python3 - <<'PY'
import os, pathlib, subprocess
from concurrent.futures import ThreadPoolExecutor
start,end=map(int,(os.environ['start'],os.environ['end']))
def compile_one(i):
    p=pathlib.Path(f'{os.environ["P"]}Shard{i}.lean')
    assert p.is_file(), p
    with p.with_suffix('.log').open('w') as log:
        proc=subprocess.run(['lean','-j1','-o',str(p.with_suffix('.olean')),str(p)],stdout=log,stderr=subprocess.STDOUT)
    if proc.returncode:
        print(p.with_suffix('.log').read_text(),flush=True)
        raise RuntimeError(f'{p} failed ({proc.returncode})')
    print(f'{p} checked',flush=True)
with ThreadPoolExecutor(max_workers=int(os.environ.get("SHARD_THREADS","2"))) as pool:
    list(pool.map(compile_one,range(start,end)))
PY
  out=/tmp/box11-b24-shard
  mkdir -p "$out"
  files=()
  for ((j=start;j<end;j++)); do
    test -s "$P"Shard"$j".olean
    files+=("$P"Shard"$j".olean "$P"Shard"$j".log)
  done
  if ((${#files[@]})); then
    tar czf "$out/shards.tar.gz" "${files[@]}"
  else
    tar czf "$out/shards.tar.gz" -T /dev/null
  fi
  printf '%s\n' "$i" "$start" "$end" "$(cat "$prep/PACKAGE.sha256")" "$(sha256sum "$out/shards.tar.gz" | cut -d' ' -f1)" > "$out/RECEIPT"
  exit 0
fi
[[ "$stage" == join ]]
for i in {0..7}; do
  a="/tmp/box11-b24-shards/box11-e${e}-b${b}-shard-$i"
  mapfile -t r < "$a/RECEIPT"
  [[ "${#r[@]}" == 5 && "${r[0]}" == "$i" && "${r[1]}" == "$((n*i/8))" && "${r[2]}" == "$((n*(i+1)/8))" && "${r[3]}" == "$(cat "$prep/PACKAGE.sha256")" ]]
  [[ "${r[4]}" == "$(sha256sum "$a/shards.tar.gz" | cut -d' ' -f1)" ]]
  tar xzf "$a/shards.tar.gz"
done
for ((j=0;j<n;j++)); do test -s "$P"Shard"$j".olean; done
njoin="$(find . -maxdepth 1 -name "$P"'JoinPack*.lean' | wc -l)"
[[ "$njoin" -gt 0 ]]
python3 compile_e2.py "$P" JoinPack 0 "$njoin" 1 | tee "$P"Join.log
lean -j1 -o "$P"Cover.olean "$P"Cover.lean | tee "$P"Cover.log
if [[ ( "$e" == 4 && "$b" == 24 ) || ( "$e" == 2 && "$b" != 22 ) ]]; then
  grep -F "source_weighted_conditional' depends on axioms: [propext, Classical.choice, Quot.sound]" "$P"Cover.log
else
  grep -F "source_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]" "$P"Cover.log
fi
if grep -E 'sorryAx|Lean.ofReduceBool|Lean.trustCompiler' "$P"Cover.log; then exit 1; fi
mkdir -p /tmp/box11-e2-output
tar czf /tmp/box11-e2-output/"$P".tar.gz "$P"*.lean "$P"*.olean "$P"Cover.log Box11Core.{lean,olean} Box11BranchCore.{lean,olean} Box11Join.{lean,olean} OneRASparse*.lean OneRASparse*.olean
if [[ ( "$e" == 4 && "$b" == 24 ) || ( "$e" == 2 && "$b" != 22 ) ]]; then
  tar czf /tmp/box11-e2-output/"$P"-conditional-deps.tar.gz Box11Conditional.{lean,olean,log}
  if [[ -f RootShift.olean ]]; then
    tar czf /tmp/box11-e2-output/"$P"-sweep-deps.tar.gz RootShift.{lean,olean,log} SparseZipper.{lean,olean,log} SweepPumping.{lean,olean,log}
  fi
fi
if [[ -f GenericBlock.olean ]]; then
  tar czf /tmp/box11-e2-output/"$P"-generic-deps.tar.gz Generic{Block,SparseBlock}.{lean,olean,log}
fi
cp "$P"Cover.log /tmp/box11-e2-output/
cp "$prep/SOURCE_REV" "$prep/PACKAGE.sha256" /tmp/box11-e2-output/
