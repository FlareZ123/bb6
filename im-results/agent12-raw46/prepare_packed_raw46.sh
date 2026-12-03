#!/usr/bin/env bash
# Reproduce one packed Raw46 proof plan with pinned dependency closures.
# Run from a clean checkout using bash; pass the three exact artifact ZIPs.
set -euo pipefail
repo=$(git rev-parse --show-toplevel)
here="$repo/im-results/agent12-raw46"
mv="$1"; branch="$2"; work=$(realpath -m "$3")
bulk=$(realpath "$4"); packed=$(realpath "$5"); accepted=$(realpath "$6")
case "$mv" in 1LE|1RE|0RE|1RA|0LE|1LA) ;; *) exit 2 ;; esac
case "$branch" in common|all|[0-9]|1[0-9]|2[0-3]) ;; *) exit 2 ;; esac
printf '%s  %s\n' \
  834d12300be226cdbcd3d47a8592d00ba973dfef4500a2b8ec2c6fc48b3d43a2 "$bulk" \
  10c723efc5db5cfba581811e58fe41880f4d545f5a248f9d0b968fef39dabd5d "$packed" \
  bc46571a0b25dfdff36b05e8c26e7d9b7f8f44918dc5f1d2e3b78fdcbf659bf6 "$accepted" | sha256sum -c
mkdir -p "$work"/{new,bulkdeps,packed,accepted}
unzip -oq "$bulk" -d "$work/bulkdeps"
unzip -oq "$packed" -d "$work/packed"
unzip -oq "$accepted" 'tmp/a46-raw13/*' -d "$work/accepted"
cd "$work"
# The newer 0RA closure MUST precede bulkdeps for late-entry state closure.
export LEAN_PATH="$work/new:$work/packed:$work/accepted/tmp/a46-raw13:$work/bulkdeps"
printf '%s\n' "$LEAN_PATH" > lean-path.txt
lean --version
cp "$here"/{classify_raw46.cjs,packed_scan.cjs,packed_learner.cpp,emit_packed_raw46.py} .
cp "$repo/im-results/agent1-multiparent-cut"/Raw46_1{Le,Re,Ra}Base.lean new/
cp "$repo/im-results/agent1-multiparent-cut"/Raw46_0ReBase.lean new/
cp "$repo/im-results/agent1-multiparent-cut"/Raw46_0LeBase.lean new/
cp "$repo/im-results/agent1-multiparent-cut"/Raw46_1LaBase.lean new/
cp "$repo/im-results/agent1-multiparent-cut/raw19-0la-0rd/MixedListCut.lean" new/
cp "$here"/{Raw46Ternary,Raw46HardLE,Raw46HardRE,Raw46E0BaseRefine,Raw46RootAt,Raw46ZeroRECounter,Raw46Hard0RE,Raw46OneRACounters,Raw46Hard1RA}.lean new/
needhard=0
if [[ "$branch" == common ]]; then
  needhard=1
else
  g++ -std=c++17 -O3 -o packed_learner packed_learner.cpp
  node packed_scan.cjs "$mv" "$branch"
  stem="packed-$mv-$branch"
  ./packed_learner "$stem.open" "$stem.cert" "$stem.missing"
  test ! -s "$stem.missing"
  if awk '$3==5 {found=1} END{exit !found}' "$stem.tsv"; then needhard=1; fi
fi
names=(MixedListCut)
case "$mv" in
  1LE|1RE) names+=(Raw46_1LeBase Raw46_1ReBase) ;;
  0RE) names+=(Raw46_0ReBase) ;;
  1RA) names+=(Raw46_1RaBase) ;;
  0LE) names+=(Raw46_0LeBase) ;;
  1LA) names+=(Raw46_1LaBase) ;;
esac
if [[ "$needhard" == 1 ]]; then
  case "$mv" in
  0RE) names+=(Raw46ZeroRECounter Raw46Hard0RE) ;;
  1RA) names+=(Raw46OneRACounters Raw46Hard1RA) ;;
  1LE)
    names+=(Raw46Ternary)
    for i in 0 1 2 3; do
      python "$here/generate_late_raw46.py" --index "$i" --out "new/Raw46Late$i.lean"
      names+=("Raw46Late$i")
    done
    names+=(Raw46HardLE) ;;
  1RE) names+=(Raw46Ternary Raw46HardRE) ;;
  esac
fi
(
  cd new
  for name in "${names[@]}"; do
    lean -j1 -o "$name.olean" "$name.lean" | tee "$name.log"
  done
)
if [[ "$branch" == common ]]; then exit 0; fi
python emit_packed_raw46.py "$mv" "$branch" --budget ${7:-600}
