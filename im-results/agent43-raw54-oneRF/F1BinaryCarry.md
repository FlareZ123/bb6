# Final Raw54 E1=1RF F1 cylinder: binary carry

**Original-source Lean-certified nonhalting proof.** [Raw54RootOneRFBinaryCarry.lean](Raw54RootOneRFBinaryCarry.lean) passed [Lean audit 46328944768](https://github.com/FlareZ123/bb6/actions/runs/46328944768), exact source revision 33c50d38188b7490c7dc5d67d7d9ae334aa44247; the exported uniform theorem is BB6.Agent43.Raw54RootOneRF.BinaryCarry.cover B. For 1RB0LD_1RC1LA_0RD0RE_1LD0LE_1RA1RF_0RA---, every compatible completion avoids F1 forever from the blank tape. This resolves the last exceptional one-hole cylinder at the mathematical level (25 completions). The complete E1=1RF parent still requires ordinary-bank replay and source composition.

## Coordinates and finite evidence

C(L,R) is A scanning 0, nearest-first left and right stacks, excluding the scanned cell. For gap list s, G(s)=1 followed by 0^g 1 for each g in s. Write d(s) for subtracting two from its first gap (defined if first gap >=2). Juxtaposition is concatenation.

[verify-f1-binary-carry.mjs](verify-f1-binary-carry.mjs), run with Node, checks all 20 exact finite-window identities; all passed in the invocation JavaScript runtime. Every read and the final head must stay in the given window, every output bit is checked, and F1 is rejected. Consequently each row holds for arbitrary untouched tails L,R. A row (l,r,k,l',r') denotes C(l L,r R) -> C(l' L,r' R) in k original transitions.

| Rule | l | r | k | l' | r' |
|---|---|---|---:|---|---|
| setup | 10 | 1 | 5 | 1 | 01 |
| scan3 | 1 | 0G(3) | 4 | 10111 | 01 |
| pop3 | 11110 | 1 | 22 | 1 | G(3) |
| turn6 | 1 | 0G(6) | 21 | 1111 | G(2,1) |
| turn8 | 1 | 0G(8) | 21 | 1111 | G(2,3) |
| turn21 | 10 | 0G(2,1)00 | 63 | 1 | G(8) |
| turn23 | 1 | 0G(2,3) | 13 | 10111111 | 01 |
| pop6 | 11111110 | 1 | 37 | 1 | G(6) |
| carry0 | 10 | 0G(1)00 | 39 | 1 | G(5) |

## Closed grammar

Define ten terminals B_i, cyclically ordered; the exact F identity for each is C(10 L,0G(d(B_i)) 0^p R) -> C(1 L,G(T(B_i)) R) at the following cost c.

| i | B_i | T(B_i) | c | p |
|---:|---|---|---:|---:|
| 0 | 2,2,2 | 3,1,2 | 33 | 0 |
| 1 | 3,1,2 | 11 | 79 | 3 |
| 2 | 11 | 3,2,4 | 43 | 0 |
| 3 | 2,4 | 3,1,4 | 71 | 3 |
| 4 | 3,1,4 | 8,1 | 59 | 0 |
| 5 | 8,1 | 3,2,1,1 | 43 | 0 |
| 6 | 2,1,1 | 3,2 | 31 | 0 |
| 7 | 2 | 3,1,1 | 51 | 5 |
| 8 | 3,1,1 | 9,2 | 85 | 5 |
| 9 | 9,2 | 3,2,2,2 | 43 | 0 |

A grammar derivation is a terminal B_i, or Z(s)=3::s, or O(s)=5::d(s) for an already encoded s. Every constructed list starts with a gap >=2. Define T structurally on derivations: T(Z(s))=O(s), T(O(s))=Z(T(s)); T(B_i)=B_(i+1 mod10) except i=2,5,6,9 when T(B_i)=Z(B_(i+1 mod10)). This is binary carry with a ten-terminal cycle; closure is by construction, not empirical.

## All-depth carry lemma

For every grammar derivation s, there exist c>0 and p<=5 such that for all tails L,R,

    C(10 L,0G(d(s)) 0^p R) --c--> C(1 L,G(T(s)) R).

Induction on the derivation: terminals are the ten finite rows. For Z(s), d(Z(s))=1::s, and the first gap of s is >=2. carry0 consumes two zeros of that first gap, yielding G(5::d(s))=G(O(s)), cost39 and p=0. For O(s), d(O(s))=3::d(s). scan3 changes left 10 L to 101110 L and removes the first gap 3. Apply induction with left tail 1110 L, obtaining left 11110 L and right G(T(s)) R. pop3 returns left 1 L and prepends gap3 to the right, giving G(Z(T(s))). Cost c+26; same p. No uniqueness of parsing is needed.

## Expanding epoch

Let S(n,s,L,R)=C(1 L,G(3^n,6,s) R), with 3^n denoting n copies of gap3. The four phases each consume two leading left padding zeros; only IV uses p right padding zeros.

| Phase | Input gaps | Output gaps | Cost |
|---|---|---|---:|
| I | 3^n,6,s | 3^(n+1),2,1,s | 48+26n |
| II | 3^n,2,1,s | 3^n,8,d(s) | 68+26n |
| III | 3^n,8,d(s) | 3^(n+1),2,3,d(s) | 48+26n |
| IV | 3^n,2,3,d(s) | 3^n,6,T(s) | 55+26n+c(s) |

Derivation: setup consumes the first left zero. Repeating scan3 n times produces left 1(0111)^n followed by the remaining left padding and right 0G(unscanned suffix). In I and III, turn6/turn8 produces leading 1111; n+1 pop3 repetitions restore the prefix with one extra gap3. In II, turn21 consumes the top left delimiter and two zeros of the first gap of s; n pop3 repetitions restore the n gaps. In IV, turn23 produces left 10111111 followed by (0111)^n and right 0G(d(s)). Apply the carry lemma to this left prefix, obtaining seven leading ones. pop6 then n pop3 repetitions restore anchor6 and the n gaps. In all cases the last pop or turn consumes the second left padding zero, including n=0. All steps preserve arbitrary untouched tails.

Composing with n,n+1,n+1,n+2 gives

    S(n,s,0^8 L,0^p R) --(323+104n+c(s))--> S(n+2,T(s),L,R).

Thus each positive epoch advances the outer counter by two and consumes eight left and at most five right zeros.

## Authentic blank entry

The seed row checks 700 original transitions from C(0^15 L,0^15 R) to S(3,B_0,L,R). The final head is -14, left prefix 1, right prefix 10001000100010000001001001001 (gaps 3,3,3,6,2,2,2). All reads lie in the 31-cell window. For any j choose initial blank padding of 15+8j left and 15+5j right cells; after the seed, j successive positive epochs are possible by grammar closure and the padding bounds. Hence the authentic infinite blank tape has arbitrarily long defined runs, all avoiding F1. Every completion follows them by determinism and is nonhalting.

## Integration

The source port implements the bitword of the gap grammar after deleting its initial 100. The zero and one constructors prepend 0100 and 0001 respectively, making the carry induction literal. The twenty finite-window rules, scans, pops, four phases, epoch, seed, and original-machine nonhalting bridge are now accepted. Complete ordinary-bank replay and parent composition remain necessary before claiming the whole E1=1RF Cover. No global Canonical37 decrement or exact BB(6) is established by this leaf alone.
