#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$here/../.." && pwd)"
route="$root/im-results/agent32-d-route-dag"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cd "$work"

base64 -d "$route/route-proof.tar.xz.b64" > route-proof.tar.xz
echo '8541613dfcd228fed738f28def38ba759ec7e9002f6b7f741b74a9592f86a4c3  route-proof.tar.xz' | sha256sum -c
tar -xJf route-proof.tar.xz
base64 -d "$root/im-results/agent31-cryptid-boundary/Boundary.lean.xz.b64" | xz -d > Boundary.lean
echo '0d9f160644d919adf7239b49857fa6cd62ee6cdecadfe0a75ec312a612194883  Boundary.lean' | sha256sum -c
cp "$root/im-results/agent32-cryptid-padding/Generic.lean" \
   "$root/im-results/agent32-cryptid-padding/BoundaryPadding.lean" \
   "$route/EQ1TerminalBlank.lean" "$route/RouteMembership.lean" .

# Preserve the caller's already-compiled I5 source closure while putting the
# exact RouteBridge source/oleans first.
abs_paths=()
IFS=: read -r -a input_paths <<< "${LEAN_PATH:-}"
for p in "${input_paths[@]}"; do
  [[ -z "$p" ]] && continue
  if [[ "$p" = /* ]]; then abs_paths+=("$p"); else abs_paths+=("$root/$p"); fi
done
export LEAN_PATH="$work:$(IFS=:; echo "${abs_paths[*]}")"
lean --version

for mod in Boundary Generic BoundaryPadding EQ1TerminalBlank RouteFront RouteGraphChunks RouteArithmetic RouteBridge RouteMembership; do
  echo "=== compiling $mod ==="
  lean -o "$work/$mod.olean" "$work/$mod.lean" 2>&1 | tee "/tmp/i5-a108-$mod.log"
  if grep -Eq 'sorryAx|native_decide' "/tmp/i5-a108-$mod.log"; then
    echo "Rejected forbidden proof dependency in $mod" >&2
    exit 1
  fi
done

cat > "$work/I5D3A108SourceProbe.lean" <<'LEAN'
import I5D3Tail
import RouteMembership

namespace BB6.Agent32I5A108SourceProbe
open BB6.Agent35I5Continuation
open BB6.Agent35I5Eleven BB6.Agent35I5Twelve
open BB6.Agent35I5Thirteen BB6.Agent35I5Tail
open BB6.Agent32Route

def sourceSuffix (s : DRegular.L) : List Bool :=
  DRegularSource.oppairs s.q ++ List.replicate s.b true

#eval IO.println s!"S11: residue={s11.a % 3^108}, q={s11.q}, b={s11.b}, suffix={sourceSuffix s11}, route={routeTest (smallParameter s11.a 108) (sourceSuffix s11) graph}"
#eval IO.println s!"S12: residue={s12.a % 3^108}, q={s12.q}, b={s12.b}, suffix={sourceSuffix s12}, route={routeTest (smallParameter s12.a 108) (sourceSuffix s12) graph}"
#eval IO.println s!"S13: residue={s13.a % 3^108}, q={s13.q}, b={s13.b}, suffix={sourceSuffix s13}, route={routeTest (smallParameter s13.a 108) (sourceSuffix s13) graph}"
#eval IO.println s!"S14: residue={s14.a % 3^108}, q={s14.q}, b={s14.b}, suffix={sourceSuffix s14}, route={routeTest (smallParameter s14.a 108) (sourceSuffix s14) graph}"
#eval IO.println s!"S15: residue={s15.a % 3^108}, q={s15.q}, b={s15.b}, suffix={sourceSuffix s15}, route={routeTest (smallParameter s15.a 108) (sourceSuffix s15) graph}"

end BB6.Agent32I5A108SourceProbe
LEAN

echo "=== evaluating exact source-certified I5 endpoints with their actual suffixes ==="
lean "$work/I5D3A108SourceProbe.lean" 2>&1 | tee /tmp/i5-a108-source-probe.log

echo "=== compiling generic source-to-route transport ==="
lean -o "$work/I5D3A108SourceBridge.olean" \
  "$here/I5D3A108SourceBridge.lean" 2>&1 | tee /tmp/i5-a108-source-transport.log
echo "=== evaluating source-certified I5 endpoints against the 108-layer route DAG ==="
lean "$work/I5D3A108SourceProbe.lean" 2>&1 | tee /tmp/i5-a108-source-probe.log

echo "=== compiling the source-to-blank D3 halting bridge ==="
lean -o "$work/I5D3A108SourceBridge.olean" \\
  "$here/I5D3A108SourceBridge.lean" 2>&1 | tee /tmp/i5-a108-source-bridge.log
