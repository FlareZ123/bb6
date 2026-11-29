#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
repo="$(cd "$here/../.." && pwd)"
work="${1:-/tmp/d-four-root-total-replay}"
route_mode="${2:-minimal}"
rm -rf "$work"
mkdir -p "$work"
cd "$work"

# Source/return graph, counted evaluator, and total-replay theorem archive.
for a in route-proof route-block-lean counted-blocks counted-source total-replay; do
  base64 -d "$repo/im-results/agent32-d-route-dag/$a.tar.xz.b64" > "$a.tar.xz"
done

# CompleteReplay depends on the original one-sided stack/rank and guard
# source closure, not just the counted-source modules.
base64 -d "$repo/im-results/agent32-d-onesided-total/OneSided.tar.xz.b64" > OneSided.tar.xz
cat "$repo/im-results/agent32-d-onesided-total"/OneSidedAll.b64.part{00,01,02} | base64 -d > OneSidedAll.tar.xz
base64 -d "$repo/im-results/agent32-d-route-dag/guard-source.tar.xz.b64" > guard-source.tar.xz

cat <<'EOF' | sha256sum -c
8541613dfcd228fed738f28def38ba759ec7e9002f6b7f741b74a9592f86a4c3  route-proof.tar.xz
3b96983829a6da14cbdfd0db93216031d9891227b81467a84f742b3124cc7c3b  route-block-lean.tar.xz
f789c7348e3b3e0a4a014c475b7d05ed92911c7e9da3ba568ff7bdc6beda9c7c  counted-blocks.tar.xz
93b8a03168cb877bbc732c34230163433e4ca8f71ad87bd240c6888fd8a7f945  counted-source.tar.xz
c11d6e571c5bdd2c963a65b3bd34fecfec1d65cf52d6b79b4ada7c3195ee4c40  OneSided.tar.xz
06286109fd7afbfa611f23a551bc0fc8d774bdfde18481aa666310e77cf9caa8  OneSidedAll.tar.xz
f5d6941c80576e05dfd37c05e2bd500cf584e9c26cc01152141d243b25211d80  guard-source.tar.xz
f699312fc82e65161d2084c15d7f8c72b093d006133da9d29a4363510e5b84ba  total-replay.tar.xz
EOF
for a in route-proof route-block-lean counted-blocks counted-source OneSided OneSidedAll guard-source total-replay; do
  tar -xJf "$a.tar.xz"
done
base64 -d "$repo/im-results/agent31-cryptid-boundary/Boundary.lean.xz.b64" | xz -d > Boundary.lean
echo '0d9f160644d919adf7239b49857fa6cd62ee6cdecadfe0a75ec312a612194883  Boundary.lean' | sha256sum -c

cp "$repo/im-results/agent31-cryptid-boundary/BoundaryExtra.lean" .
cp "$repo/im-results/agent32-cryptid-padding/Generic.lean" "$repo/im-results/agent32-cryptid-padding/BoundaryPadding.lean" .
cp "$repo/im-results/agent3-portfolio-raw-conjugacy/MachineConjugacy.lean" "$repo/im-results/agent3-portfolio-raw-conjugacy/DTableWitness.lean" .
cp "$repo/im-results/agent36-cryptid-trace/DAllBlankSource.lean" "$repo/im-results/agent36-cryptid-trace/DAllBlankHalting.lean" .
cp "$repo/im-results/agent3-d-boundary-portfolio/BoundaryPortfolio.lean" "$repo/im-results/agent3-d-boundary-portfolio/DRootTransfer.lean" .
cp "$repo/im-results/agent36-cryptid-trace/DTotalReplayRoots.lean" .
cp "$repo/im-results/agent32-d-route-dag/RouteMembership.lean" RouteMembership.full.lean

if [[ "$route_mode" == "full" ]]; then
  cp RouteMembership.full.lean RouteMembership.lean
elif [[ "$route_mode" == "minimal" ]]; then
  python3 - <<'PY'
  from pathlib import Path
  g = Path("RouteGraphChunks.lean").read_text()
  m = Path("RouteMembership.full.lean").read_text()
  a = g.index("def Halts (")
  b = g.index("\n", a)
  x = m.index("theorem root_section_halts ")
  y = m.index("\n#print axioms", x)
  Path("RouteMembership.lean").write_text(
      "import RouteFront\nnamespace BB6.Agent32Route\nopen CryptidBoundary BB6.Padding BB6.BoundaryPadding\n"
      + g[a:b] + "\n\n" + m[x:y] + "\nend BB6.Agent32Route\n"
  )
  PY
else
  echo "Unknown route-membership mode: $route_mode" >&2
  exit 2
fi

python3 split_guard9.py
echo 'b8af28fd6aa90a6368c4ea7e215d451dd44372fe7115696eafe0bfcfcca7f204  Guard9Cert.lean' | sha256sum -c

test -s TotalAffine.lean
test -s SearchGuard.lean
test -s TotalEdge.lean
test -s CompleteReplay.lean
test -s CountedSource.lean
test -s DRootTransfer.lean
test -s RouteMembership.lean
echo "Prepared D four-root total/count replay source closure in $work"
