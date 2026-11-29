#!/usr/bin/env bash
# Compile exactly one frozen A1=0LB child so the ten independent source
# closures can run in separate GitHub Actions jobs.  The trusted Lean
# checker and original discovery inputs are unchanged.
set -euo pipefail

child=${1:?usage: reproduce_a0lb_child.sh CHILD}
case "$child" in
  0LC|0LE|0RC|0RE|1LB|1LC|1LE|1RB|1RC|1RE) ;;
  *) echo "unsupported A0LB child: $child" >&2; exit 2 ;;
esac
: "${LEAN_DEPS:?set LEAN_DEPS to the accepted Canonical77 dependency directory}"
: "${OUT_DIR:?set OUT_DIR to the artifact staging directory}"
LEAN=${LEAN:-lean}
WORKERS=${WORKERS:-4}
root="$(cd "$(dirname "$0")/../agent19-raw40-cut" && pwd)"
export LEAN_PATH="$root:$LEAN_DEPS"
cd "$root"
mkdir -p "$OUT_DIR/$child/root" "$OUT_DIR/$child/shards"

check() {
  local f="$1"
  "$LEAN" -j1 -o "${f%.lean}.olean" "$f"
}

"$LEAN" --version
for module in CanonicalPartial Raw40Nores Raw40A0LBBase; do
  check "$module.lean"
done
cp ../agent46-raw13-cut/Agent46AutoPump.lean Agent46AutoPump.lean
check Agent46AutoPump.lean
(cd ../agent32-raw59; "$LEAN" -j1 -o "$root/FastBiDFA.olean" FastBiDFA.lean)

python3 prepare_a0lb.py "$child"
shard_dir="$root/a0lb/$child/shards"
test -s "$root/a0lb/$child/imports.txt"
while read -r module || [[ -n "$module" ]]; do
  test -n "$module"
  check "$module.lean"
done < <(tr ' ' '\n' < "$root/a0lb/$child/imports.txt")

LEAN_DEPS="$LEAN_DEPS" LEAN="$LEAN" WORKERS="$WORKERS" python3 build_manifests.py "$shard_dir"

# Keep the compiled root modules and the independently manifested shard
# closure separate.  The parent job will merge all ten exact child closures.
while read -r module || [[ -n "$module" ]]; do
  test -s "$root/$module.olean"
  cp "$root/$module.olean" "$OUT_DIR/$child/root/"
done < <(tr ' ' '\n' < "$root/a0lb/$child/imports.txt")
for module in CanonicalPartial Raw40Nores Raw40A0LBBase Agent46AutoPump FastBiDFA; do
  test -s "$root/$module.olean"
  cp "$root/$module.olean" "$OUT_DIR/$child/root/"
done
cp "$shard_dir"/*.olean "$OUT_DIR/$child/shards/"
cp "$shard_dir/manifest.json" "$OUT_DIR/$child/shards/"
cp "$root/a0lb/$child/imports.txt" "$OUT_DIR/$child/"
cp "$root/a0lb/$child/enum.log" "$OUT_DIR/$child/" 2>/dev/null || true

echo "PASS: A1=0LB child $child compiled; $(find "$OUT_DIR/$child/shards" -name '*.olean' | wc -l) shard modules exported."
