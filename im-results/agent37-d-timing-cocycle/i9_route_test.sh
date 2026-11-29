#!/usr/bin/env bash
set -euo pipefail
ROOT="$(git rev-parse --show-toplevel)"
ROUTE="$ROOT/im-results/agent32-d-route-dag"
OUT="$ROOT/i9-route-test-output"
WORK="$(mktemp -d)"
mkdir -p "$OUT"
trap 'rm -rf "$WORK"' EXIT
cd "$WORK"
echo "Extension commit: $(git -C "$ROOT" rev-parse HEAD)"
sha256sum "$ROUTE/RouteMembership.lean" "$ROOT/im-results/agent32-cryptid-padding/Generic.lean" "$ROOT/im-results/agent32-cryptid-padding/BoundaryPadding.lean"
base64 -d "$ROUTE/route-proof.tar.xz.b64" > route-proof.tar.xz
echo '8541613dfcd228fed738f28def38ba759ec7e9002f6b7f741b74a9592f86a4c3  route-proof.tar.xz' | sha256sum -c
tar -xJf route-proof.tar.xz
base64 -d "$ROOT/im-results/agent31-cryptid-boundary/Boundary.lean.xz.b64" | xz -d > Boundary.lean
echo '0d9f160644d919adf7239b49857fa6cd62ee6cdecadfe0a75ec312a612194883  Boundary.lean' | sha256sum -c
cp "$ROOT/im-results/agent32-cryptid-padding/Generic.lean" "$ROOT/im-results/agent32-cryptid-padding/BoundaryPadding.lean" "$ROUTE/EQ1TerminalBlank.lean" "$ROUTE/RouteMembership.lean" .
export LEAN_PATH="$WORK"
lean --version
run_lean() {
  local label="$1"; shift
  local log="$OUT/$label.log"
  "$@" >"$log" 2>&1 &
  local pid=$!
  while kill -0 "$pid" 2>/dev/null; do
    sleep 20
    if kill -0 "$pid" 2>/dev/null; then echo "$label still running at $(date -u +%FT%TZ) (pid $pid)"; fi
  done
  local rc=0
  wait "$pid" || rc=$?
  cat "$log"
  return "$rc"
}
for mod in Boundary Generic BoundaryPadding EQ1TerminalBlank RouteFront RouteGraphChunks RouteArithmetic RouteBridge RouteMembership; do
  echo "=== compiling $mod ==="
  run_lean "$mod" lean -o "$mod.olean" "$mod.lean"
  if grep -Eq 'sorryAx|native_decide' "$OUT/$mod.log"; then echo "Rejected forbidden proof dependency in $mod" >&2; exit 1; fi
done
cat > I9RouteProbe.lean <<'LEAN'
import RouteMembership
open BB6.Agent32Route
#eval IO.println s!"I9_ROUTE_TEST={routeTest (smallParameter 9 108) [] graph}"
LEAN
echo "=== evaluating exact I9 route-membership query ==="
run_lean "I9RouteProbe" lean I9RouteProbe.lean
if grep -q 'I9_ROUTE_TEST=true' "$OUT/I9RouteProbe.log"; then
  cat > I9RouteCertificate.lean <<'LEAN'
import RouteMembership
open CryptidBoundary BB6.BoundaryPadding BB6.Agent32Route
set_option maxHeartbeats 50000000
theorem i9_route_member : routeTest (smallParameter 9 108) [] graph = true := by decide
theorem blank_prefix_i9 : ObsEq (CryptidBoundary.run 36 blank) (sect 9 []) := by decide
theorem i9_section_halts : Halts (sect 9 []) := graph_mod_halts 9 (by decide) i9_route_member
theorem i9_blank_halts : Halts blank := root_section_halts 36 9 [] blank_prefix_i9 i9_section_halts
#print axioms i9_route_member
#print axioms i9_section_halts
#print axioms i9_blank_halts
LEAN
  echo "=== kernel-checking the authentic blank-root halt ==="
  run_lean "I9RouteCertificate" lean -o I9RouteCertificate.olean I9RouteCertificate.lean
  if grep -Eq 'sorryAx|native_decide' "$OUT/I9RouteCertificate.log"; then echo "Rejected forbidden proof dependency in I9 root certificate" >&2; exit 1; fi
  cp I9RouteCertificate.olean "$OUT/"
  printf 'I9_ROUTE_TEST=true\nI9_ROOT_HALT=PROVED\n' > "$OUT/status.txt"
elif grep -q 'I9_ROUTE_TEST=false' "$OUT/I9RouteProbe.log"; then
  cat > I9RouteExclusion.lean <<'LEAN'
import RouteMembership
open BB6.Agent32Route
set_option maxHeartbeats 50000000
theorem i9_route_excluded : routeTest (smallParameter 9 108) [] graph = false := by decide
#print axioms i9_route_excluded
LEAN
  echo "=== kernel-checking exclusion from this specific 108-layer route DAG ==="
  run_lean "I9RouteExclusion" lean -o I9RouteExclusion.olean I9RouteExclusion.lean
  if grep -Eq 'sorryAx|native_decide' "$OUT/I9RouteExclusion.log"; then echo "Rejected forbidden proof dependency in I9 route exclusion" >&2; exit 1; fi
  cp I9RouteExclusion.olean "$OUT/"
  printf 'I9_ROUTE_TEST=false\nI9_ROOT_HALT=NOT_ESTABLISHED_BY_THIS_DAG\n' > "$OUT/status.txt"
else
  echo "Could not parse I9 route-test output" >&2
  exit 1
fi
cat "$OUT/status.txt"
