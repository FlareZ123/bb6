#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
for archive in g16-proof-model g16-proof-generator g16-compute; do tar -xJf "$archive.tar.xz"; done
export LEAN_PATH="$PWD:$PWD/generated${LEAN_PATH:+:$LEAN_PATH}"
for f in G16Bridge G16Trap G16Flux G16Word G16Tower G16PrefixBridge G16TopMod; do lean -o "$f.olean" "$f.lean"; done
limit=${1:-10}
python3 g16_cert.py g16-u12855.txt "$limit" generated
for ((k=1;k<=limit;k++)); do
  f="generated/G16Event$k"
  if (( k>=10 )); then
    python3 g16_shard.py "$f.lean" 6000
    while IFS= read -r module; do lean -o "generated/$module.olean" "generated/$module.lean"; done < "$f.modules"
  else
    lean -o "$f.olean" "$f.lean"
  fi
done
lean generated/G16Prefix.lean
