#!/usr/bin/env bash
# Exact source-accepted artifacts. Do not silently substitute a new object for a pin.
set -euo pipefail
w=${1:?working directory}
d=${2:?source directory}
mkdir -p "$w/lf-inputs"
: > "$w/lf-inputs/block-accepted.manifest"
fetch() {
  local id=$1 digest=$2 mode=$3
  local dir="$w/lf-inputs/$id"
  mkdir -p "$dir"
  gh api "repos/FlareZ123/bb6/actions/artifacts/$id/zip" > "$dir.zip"
  echo "$digest  $dir.zip" | sha256sum -c -
  unzip -q "$dir.zip" -d "$dir"
  rm "$dir.zip"
  if [[ "$mode" == block ]]; then
    cat "$dir/manifest.tsv" >> "$w/lf-inputs/block-accepted.manifest"
  fi
  while IFS= read -r -d '' f; do
    local dst="$w/$(basename "$f")"
    if [[ -e "$dst" ]]; then cmp "$f" "$dst"; else cp "$f" "$dst"; fi
  done < <(find "$dir" -maxdepth 1 -type f \( -name '*.lean' -o -name '*.olean' \) -print0)
  rm -rf "$dir"
}
while read -r id digest mode; do fetch "$id" "$digest" "$mode"; done <<'EOF'
15732186881 d43480a294ab070fe135cc44c3782522eb10e5288ec1092e7dad20cb921e6a81 cover
15730563751 728a4f99853fc2d252c853d9fc91c267eaaca715fa2aeacd33f62e7236d99964 block
15730774929 4b91c283b7d4dc9caba3714da4982e6930a2f326b05ddf39fc1dd269acd936fd block
15730854969 b6d176e1ff984a0c03dac6c168e1a7819c60454edf1c962a4efeb4d06e4386f5 block
15730439082 60be56d813d3c1384c6cc1b72c8dba8af815dcb06353a84d3bc737cbf484c1e4 block
15732481907 00282cdd80643c0bff3513c0ad6c41517d055e2f44d307e8013e4322dc562269 block
15732037376 bada6187702b9b663fc5fb02f8b7c878d102d6f62fd823a0a87a2100ae1937df block
15733610166 4f78f03f2ee272c9b6a2089b3421a3bed08c35ec4186245a61cc4d34ad4c7e0c block
15734000167 4dd14e00cc6cc797ecd87cf1bd76e493e8ae78b9f8b5961a103ce0d205182819 block
15732327514 f497eaa1104d4452d9b023da9fab07d8869f6001d1b739a4735d0462474617ec block
EOF
test "$(wc -l < "$w/lf-inputs/block-accepted.manifest")" = 82
# LF34/LF124 must be consumed only after their independent source gates pass.
while read -r id digest mode; do fetch "$id" "$digest" "$mode"; done < "$d/lf-growth-accepted.tsv"
test -s "$w/Raw30ZeroRELF34.olean"
test -s "$w/Raw30ZeroRELF124.olean"
test -s "$w/Raw30ZeroRELF91Cover.olean"
