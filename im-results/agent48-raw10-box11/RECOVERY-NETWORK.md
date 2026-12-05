# H013 arbitrary recovery-chain theorem (2026-12-05)

Status: new source candidate, pending exact-import CI. No Cover discharge.
The local Lean 4.36.0-rc2 proof-body preflight used explicit signature-only
stubs for the already accepted imported definitions/lemmas. The committed
module imports actual H013Recovery; it contains no sorry or new axioms.

Let a C layer of width n and phase x be bitsL(x) ++ [0,1]. For r C
normalizations it requests 2q deeper C normalizations, q=floor((x+r)/2^n),
and leaves phase (x+r) mod 2^n. Its local exact clock satisfies
K+10*pop(out)=15*r+2*q+10*pop(in)+tail clock. This includes width zero.
CRecoveryUpdate and cChain_range compose any number of such layers
and cChain_binary_range handles the bottom if the demanded C calls fit.

After an even-bottom overflow the bottom is all 4, i.e. value zero at
expanded width W. Every pending even-ones token (11)^(j+1)0 installs a
zero-valued C layer of width j, after two C normalizations of the existing
network. If t such tokens precede the first 12, their entire execution is
safe at W>=t+1, and including 12 is safe at W>=t+2. The resulting mode is
respectively C0 or F2, with a precise chain of t layers and a bottom value
at most 2^(t+1)-2 or 2^(t+2)-2. Arbitrary token widths, including zero,
are allowed. This is a sufficient uniform bound, not a necessity or an
all-time invariant. It follows because each layer at most doubles the
number of downstream requests. The cumulative bound with initial depth d
is recoveryBudget(d,t)=2^(d+t+1)-2^(d+1).

Next: F2/ordinary-F continuation and its interaction with the actual
pending-token grammar; prove enough capacity at authentic exceptional
entries. The full pending stack may contain several 12 tokens, and the
arithmetic capacity hypotheses above are not yet a global orbit invariant.
