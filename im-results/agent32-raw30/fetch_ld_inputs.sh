#!/usr/bin/env bash
# Import only the immutable, accepted leaf proof modules. Shared checker
# dependencies are compiled once from the source pin by the parent preparation.
set -euo pipefail
w=${1:?working directory}
d=${2:?source directory}
mkdir -p "$w/ld-inputs"
: > "$w/ld-inputs/block-accepted.manifest"
fetch() {
  local id=$1 digest=$2 mode=$3
  local stage="$w/ld-inputs/$id"
  mkdir -p "$stage"
  gh api "repos/FlareZ123/bb6/actions/artifacts/$id/zip" > "$stage.zip"
  echo "$digest  $stage.zip" | sha256sum -c -
  unzip -q "$stage.zip" -d "$stage"
  rm "$stage.zip"
  if [[ "$mode" == block ]]; then
    cat "$stage/manifest.tsv" >> "$w/ld-inputs/block-accepted.manifest"
  fi
  local f dst name
  while IFS= read -r -d '' f; do
    name="$(basename "$f")"
    case "$name" in
      Raw30ZeroRELD*|Raw30ZeroREOneLDBlock*|Raw30ZeroREPacketGap.*|Raw30ZeroREAdditionalPumps.*|Raw30ZeroREBinaryCounter.*)
        dst="$w/$name"
        if [[ -e "$dst" ]]; then cmp "$f" "$dst"; else cp "$f" "$dst"; fi ;;
    esac
  done < <(find "$stage" -maxdepth 1 -type f \( -name '*.lean' -o -name '*.olean' \) -print0)
  rm -rf "$stage"
}
while read -r id digest mode; do fetch "$id" "$digest" "$mode"; done < "$d/ld-manual-accepted.tsv"
while read -r id digest mode; do fetch "$id" "$digest" "$mode"; done < "$d/ld-block-accepted.tsv"
test "$(wc -l < "$w/ld-inputs/block-accepted.manifest")" = 140
test "$(sort -u "$w/ld-inputs/block-accepted.manifest" | wc -l)" = 140
for r in 17 50 57 135 217 222 238 243 280 284 290 313; do
  test -s "$w/Raw30ZeroRELD$r.olean"
done
for r in 66 69 101 117 118 179; do
  test -s "$w/Raw30ZeroRELDLate${r}Cover.olean"
done
for mod in Raw30ZeroREPacketGap Raw30ZeroREAdditionalPumps Raw30ZeroREBinaryCounter; do
  test -s "$w/$mod.olean"
done
