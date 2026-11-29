#!/usr/bin/env bash
# Independent exact-source reproduction of Agent26's regular/NFA invariant bound.
# Uses the pinned Boundary, DRegular, and RouteBlock source bundles already in bb6.
set -euo pipefail

ROOT=$(git rev-parse --show-toplevel)
HERE="$ROOT/im-results/agent26-d-halting-density"
WORK=$(mktemp -d)
trap 'rm -rf "$WORK"' EXIT

python3 -m pip install --quiet filelock
python3 "$ROOT/im-results/agent31-cryptid-boundary/unpack.py"
python3 "$ROOT/im-results/agent25-cryptid-doublezero/unpack.py"
python3 "$ROOT/im-results/agent35-d-regular-certificate/restore_sources.py"
python3 "$ROOT/im-results/agent2-cryptid-continuity/restore_a_regular.py"
python3 "$ROOT/im-results/agent2-cryptid-continuity/restore_e_regular.py"

B="$ROOT/im-results/agent31-cryptid-boundary"
A="$ROOT/im-results/agent25-cryptid-doublezero"
C="$ROOT/im-results/agent35-cryptid-code"
S="$ROOT/im-results/agent32-cryptid-third"
P="$ROOT/im-results/agent32-cryptid-padding"
R="$ROOT/im-results/agent31-d-exceptional"
H="$ROOT/im-results/agent35-d-regular-certificate"
D="$ROOT/im-results/agent2-cryptid-continuity"
G="$ROOT/im-results/agent37-d-timing-cocycle"
E="$ROOT/im-results/agent26-cryptid-e-gate"
Q="$ROOT/im-results/agent37-echain"
ROUTE="$ROOT/im-results/agent32-d-route-dag"

export LEAN_PATH="$WORK:$B:$A:$C:$S:$P:$R:$H:$D:$G:$E:$Q:$ROUTE:$HERE"

# Restore the exact route graph and counted source-replay modules.
base64 -d "$ROUTE/route-proof.tar.xz.b64" > "$WORK/route-proof.tar.xz"
base64 -d "$ROUTE/route-block-lean.tar.xz.b64" > "$WORK/route-block-lean.tar.xz"
echo '8541613dfcd228fed738f28def38ba759ec7e9002f6b7f741b74a9592f86a4c3  '"$WORK"'/route-proof.tar.xz' | sha256sum -c
echo '3b96983829a6da14cbdfd0db93216031d9891227b81467a84f742b3124cc7c3b  '"$WORK"'/route-block-lean.tar.xz' | sha256sum -c
tar -xJf "$WORK/route-proof.tar.xz" -C "$WORK"
tar -xJf "$WORK/route-block-lean.tar.xz" -C "$WORK"
base64 -d "$B/Boundary.lean.xz.b64" | xz -d > "$WORK/Boundary.lean"
echo '0d9f160644d919adf7239b49857fa6cd62ee6cdecadfe0a75ec312a612194883  '"$WORK"'/Boundary.lean' | sha256sum -c
cp "$P/Generic.lean" "$P/BoundaryPadding.lean" "$ROUTE/EQ1TerminalBlank.lean" "$ROUTE/RouteMembership.lean" "$WORK/"
cp "$HERE/HaltCylinders.lean" "$HERE/PeriodicObstruction.lean" "$HERE/SourceDensity.lean" "$HERE/DRouteDensity.lean" "$WORK/"

# Compile the exact DRegular source contract used by the 1,024-return witnesses.
cd "$WORK"
: > axioms.log
lean --version
lean -o Boundary.olean Boundary.lean
lean -o A1100.olean "$B/A1100.lean"
for module in DoubleZero TripleUniversalBase TripleUniversalCore TripleUniversalWalk TripleUniversal TenPump TokenCode; do
  lean -o "$module.olean" "$A/$module.lean"
done
lean -o ABridgeCode.olean "$C/ABridgeCode.lean"
lean -o DRegular.olean "$H/DRegular.lean"
lean -o DTransport.olean "$H/DTransport.lean"
lean -o DObservedTransport.olean "$H/DObservedTransport.lean"
lean -o Generic.olean Generic.lean
lean -o BoundaryPadding.olean BoundaryPadding.lean
lean -o DObsSourceCandidate.olean "$H/DObsSourceCandidate.lean"
for module in BRegularSource AZeroSource EZeroSource AOneSource AWordAlgebra ATwoSource ARegularFull; do
  lean -o "$module.olean" "$D/$module.lean"
done
lean -o CryptidSix.olean "$S/CryptidSix.lean"
lean -o CryptidPairs.olean "$S/CryptidPairs.lean"
lean -o CryptidTriplePairs.olean "$S/CryptidTriplePairs.lean"
lean -o ERemaining.olean "$D/ERemaining.lean"
lean -o DRegularShift.olean "$D/DRegularShift.lean"
lean -o DRegularDurationShift.olean "$D/DRegularDurationShift.lean"
lean -o DRegularTimedShift.olean "$D/DRegularTimedShift.lean"
lean -o DRegularSourceShift.olean "$D/DRegularSourceShift.lean" | tee -a axioms.log

# Compile the independently pinned source-certified halting-cylinder dependency.
for module in EQ1TerminalBlank RouteFront RouteGraphChunks RouteArithmetic RouteBridge RouteMembership RouteTokens RouteAllFront RouteBlock RoutePartial RouteReplayExact RouteHalt; do
  lean -o "$module.olean" "$WORK/$module.lean"
done
lean -o HaltCylinders.olean HaltCylinders.lean
lean -o PeriodicObstruction.olean PeriodicObstruction.lean
lean -o SourceDensity.olean SourceDensity.lean
lean -o DRouteDensity.olean DRouteDensity.lean | tee -a axioms.log

# The automata archive is the exact bundle identified in Agent26's dossier.
base64 -d "$HERE/automata.tar.xz.b64" > "$WORK/automata.tar.xz"
echo '39907f2e66b5f8145683a04076901d1e998762dd06fa44f4ead0707c90ab25c4  '"$WORK"'/automata.tar.xz' | sha256sum -c
tar -xJf "$WORK/automata.tar.xz" -C "$WORK"
test -s "$WORK/RegularInvariantBound.lean"
test -s "$WORK/NfaInvariantBound.lean"
test -s "$WORK/UnboundedRegular.lean"
test -s "$WORK/NfaUnbounded.lean"
test -s "$WORK/GenerateRoot.lean"
test -s "$WORK/RootNfaBounds.lean"

lean -o RegularInvariantBound.olean RegularInvariantBound.lean | tee -a axioms.log
lean -o UnboundedRegular.olean UnboundedRegular.lean | tee -a axioms.log
lean -o NfaInvariantBound.olean NfaInvariantBound.lean | tee -a axioms.log
lean -o NfaUnbounded.olean NfaUnbounded.lean | tee -a axioms.log
# GenerateRoot writes the four finite, kernel-checkable witness modules.
lean GenerateRoot.lean | tee -a axioms.log
for seed in 5 9 15 39; do
  test -s "Root${seed}DfaWitness.lean"
  lean -o "Root${seed}DfaWitness.olean" "Root${seed}DfaWitness.lean" | tee -a axioms.log
done
lean -o RootNfaBounds.olean RootNfaBounds.lean | tee -a axioms.log

if grep -E 'sorryAx|_native.native_decide|native_decide' axioms.log; then
  echo "Forbidden axiom or native_decide dependency in regular/NFA bound closure" >&2
  exit 1
fi

echo "PASS: exact-source regular/NFA invariant bound reproduced"
