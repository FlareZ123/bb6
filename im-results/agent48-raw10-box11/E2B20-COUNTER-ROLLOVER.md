# D8/D16/D17: complete nested counter rollover

Three remaining E2/B20 one-hole cylinders have common codes
`[8,10,11,20,17,13,11,d,2,22,4,25]` with d=8,16,17.
The missing hole F1 is never read. This is a new arbitrary-width
argument, not a long finite trace. The generator e2b20-counter.cjs
derives independent symbolic certificates for all three variants;
E2B20Counter.lean is its output, and E2B20CounterInvariant.lean is the
all-time receiving proof (Lean gate pending at this checkpoint).

Let P=11010, Q=10110, Z=1010, O=0110. The left list includes the head,
nearest cell first, and all checkpoint states are A. Juxtaposition is
concatenation and exponents denote repetitions. Define configurations
(left;right):
- C(p,w) = (0011010 P^p 10 w; empty)
- H(p,w) = (001010 w; 0 Q^p 1)
- K(p,k,w) = (0010110 Q^p Z w; 0 Q^k 1)
- G(p,w) = (010110 Q^p w; empty)
- J(p,w) = (0010110 Q^p w; empty).

Every row below is verified by opaque-tail, arbitrary-length symbolic
transfer, with costs (d=8/16; d=17). T is any untouched bit-list suffix.

| Exact rewrite | Cost 8/16 | Cost 17 |
|---|---:|---:|
| C(p,Z^h O T) → C(p+1,O^h Z T) | 59+28p+10h | 63+32p+10h |
| C(p,Z^h) → H(p,O^(h+1)) | 33+7p+10h | 35+9p+10h |
| H(k+1,O^(h+1)) → K(0,k,Z O^h) | 47 | 49 |
| K(p,k+1,Z^h O T) → K(p+1,k,O^h Z T) | 75+28p+10h | 81+32p+10h |
| K(p,0,Z^h O T) → G(p+1,O O^h Z T) | 38+14p+10h | 40+16p+10h |
| G(p,O Z^h O) → J(p,O^(h+1) Z) | 55+28p+10h | 61+32p+10h |
| J(p,O^(h+1) Z) → C(p+1,O^h Z) | 27+14p | 29+16p |

The seed is C(1,O Z) after 264 steps for d=8/16 and 280 for d=17.
Interpret a word of Z/O blocks as a little-endian binary integer x
of width j, allowing leading zero blocks. The invariant is
j>=2 and p+x=2^j-2. Ordinary decrement replaces p,x by p+1,x-1.

At x=0, put n=p=2^j-2. The overflowInit and overflowFirst rules reach
K(0,n-1,Z O^j). Its binary word has width j+1 and value 2^(j+1)-2.
The Kstep rule decrements this value and the right unary reservoir while
incrementing the left reservoir. After n-1 steps it reaches K(n-1,0,w)
where val(w)=2^j+1, so w=O Z^(j-1) O. Every intermediate word is nonzero
because this endpoint is positive. Kend with h=0 then reaches
G(n,O Z^j O), and postG/postJ reach C(n+1,O^j Z).
The new width is j+1 and value 2^j-1; the invariant is preserved:
(n+1)+(2^j-1)=2^(j+1)-2. All macro costs are positive.
Thus arbitrary live time is possible from the blank tape for every
completion of the three cylinders. The exact macro source is separately
kernel checked before the formal invariant proof is accepted. No global
frontier decrement until the source-weighted receiving theorem passes.

Reproduce generator with node e2b20-counter.cjs. Its proof derivation
does not sample parameter values. It simulates literal local frames
and pumps transfers over arbitrary repetitions. It treats T as an
opaque symbol and rejects any attempted read of T.
