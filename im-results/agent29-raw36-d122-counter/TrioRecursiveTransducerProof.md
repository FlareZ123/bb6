# Three D122 residuals: recursive run-token transducer, certified closed regular language

Exact literals (transition order A0,A1,...,F0,F1):
- I: `1RB0LF_1RC0RB_0RD0RF_0LD1RE_1LA---_1LA0LF`
- II: `1RB0LF_1RC0RB_0RD0RF_0LD1RE_1LF---_1LA0LF`
- III: `1RB0LE_1RC0RB_0RD0RE_0LD1RE_1LA1RF_0LA---`

**Status: original-source Lean nonhalting proof accepted.** [Run 46328767011](https://github.com/FlareZ123/bb6/actions/runs/46328767011) compiles the entire source dependency closure at revision `01157cd3aee9e541b9d70b9b3275c588fed6b26f` on pinned Lean 4.36.0-rc2 and passes the `.never` theorem axiom gate. The new [normalized source checker](TrioNormalizedSourceCertificate.cjs) checks 48 arbitrary-context primitive windows (16 per literal), 280 reachable macro-boundary product states, 350 macro edges and 412 accepted three-token lookaheads. It also certifies termination of every active all-zero-tail scan and derives exact primitive costs of the root map. Independent 64-epoch literal replays agree with the costs. The three compatible-completion theorems are source accepted; the parent Cover remains a separate integration obligation. These are the three remaining keys of remaining-4.json other than E1RFColumnTransducer.md.

## 1. Original local evaluator

All tape words below are in physical left-to-right order. A local call starts in original state C at position x, with a 1 at x-1, right word s beginning at x, arbitrary further left context, and eventual blank on the right. A successful return stops with head at x-1 on that unchanged 1. For I and II the return state is A or F, which agree on a 1 (clear it and move left to F). For III the return state is A or E, which can effect the corresponding boundary clear as explained below. No cell left of x-1 is visited by the call. Define H(s) as the new word starting at x after such a return.

The following are sufficient original-source identities for I:

* H(00u)=10u: C0 D0 D0 D1 E0; the preceding 1 is read by D1 but preserved. 
* H(010u)=101u: C0 D1 E0 A1 F0.
* H(11u)=10u: C1 F1 F0. For transfer to III restrict this case to u beginning 0.
* H(100u)=010 H(u).
* H(1010u)=0010 H(H(u)).
* H(10110u)=01010 H(H(u)).

The last three are conditional on existence of their indicated recursive calls. Here is the arbitrary-context derivation. Starting C on 10 1^k 0 u, for k=0,1,2, C1 F0 moves to A on the first cell after clearing its 1 and setting the next bit to 1. A0 B1^(k+1) B0 then enters C on u, leaving the physical frame 1 0^(k+1) 1. Evaluate H(u). Its boundary return on the final 1 clears that bit in one transition (A1 or F1); F0 writes 1 on the preceding zero and moves A left. For k=0 this A reads the initial 1, so A1 clears it and moves F onto the original boundary. Frame 101 becomes 010. For k=1 or 2 the A instead reads a zero inside the frame, with right prefix 10. A0 B1 B0 leaves frame 101 and starts C on H(u) at the same suffix position as the first call. Evaluate H(H(u)); clear/unwind that 101 to 010 with the same three-transition sequence. For k=1, F is now on the initial 1 of the larger frame, so F1 clears it and returns on the original boundary, leaving 0010. For k=2, F is on a zero just to the right of the initial 1; F0 A1 writes 10 in reverse traversal, giving 01010, and returns F on the original boundary. These derivations do not assume a particular finite suffix, and use only defined transitions when the recursive calls exist. No rule for 011 or 10 1^k 0 with k>2 is asserted.

For II the only difference is E0=1LF. At the 00 base return this gives F on the unchanged boundary 1, rather than A; both clear a 1 identically when the caller resumes. At the 010 base, substitute F1 for A1 after E0. No other change.

For III replace the leftward sweep state F of I by E, not the scratch state F of III. The identities F0 -> E0, A1 -> A1 (moving into E), C1 -> C1 (moving into E) are direct. Where I would execute F1 with a zero immediately to its right, III executes E1 F0 A1, which clears the original 1, restores the right zero, and moves one cell left into E. The scratch F therefore reads only 0. This replacement applies after an A1 clear or prior leftward F1 clear, and in the C1 F1 F0 base because the encoding below guarantees a zero to the right of the two ones. At a local return in E on its unchanged boundary 1, the cell to its right has just been cleared (as with a return in F); hence this same three-step substitute can clear the boundary when the caller resumes. The direct E0 base of III returns A as in I. Other C0, D0, D1, B and A0 transitions agree with I. This proves the same six identities for III, without ever reading its F1 hole.

## 2. Run tokens and the paired evaluator K

Encode a token j in {0,1,2} by e(j)=1^j 0. Thus 0,1,2 encode 0,10,110. The right infinite words used below are eventually token 0, and no triple run of ones is admitted. Write H also for the induced local word map on tokens; write K for two successive H calls. Token concatenation is implicit. Let up(w) raise the first token by 1, defined for first token 0 or 1. At the bit level this prepends a single 1.

The following mutually recursive, partial transformations are sufficient. A row with no recursive symbol terminates the active scan and copies w. In other rows there is a single recursive call on the strictly later suffix w.

| H input | H output |
|---|---|
| 00w | 1w |
| 010w | 11w |
| 011w | 12w |
| 2w | 10w |
| 10w | 01 H(w) |
| 11w | 001 K(w) |
| 12w | 011 K(w) |

| K input | K output |
|---|---|
| 000w | 01 H(w) |
| 001w | 001 K(w) |
| 002w | 011 K(w) |
| 010w | 001 K(w) |
| 011w | 011 K(w) |
| 2w | 01 H(w) |
| 10w | 1 up(H(w)) |
| 11w | 11 K(w) |
| 12w | 12 K(w) |

These equations are simultaneously sound by induction on the finite active recursive scan. The H rows are exactly the six physical identities above, splitting the bit prefix 010 by the first following token (0 or 1, excluding 2 because its output would create a triple run). The 2w row uses physical 110 and therefore meets the right-zero condition for III. For H(11w) and H(12w) the induction hypothesis supplies both successive calls on the suffix through K(w). For K, apply H twice: 00zw first becomes 1zw and then the relevant 1z rule; 010 and 011 first become 11 and 12; 2 first becomes 10; 10 first becomes 01 H(w), whose second call uses the 010 or 011 row because H outputs always start 0 or 1; 11 first becomes 001 K(w), whose second call uses 00; 12 first becomes 011 K(w), whose second call uses 011. This last row gives 12 K(w) without inspecting that suffix. Every H/K output begins 0 or 1, as seen in the displayed rows. The proof does not assume H can be applied on arbitrary words outside these partial domains.

For an eventually-zero stream, any defined active scan terminates: each recursive rule consumes at least one token and the all-zero tail leads H to its 00 base, K through 000 to H, and then copy. Thus the induction just used is well-founded for all accepted inputs, even though H(H(w)) need not reduce ordinary physical word length.

## 3. Root two-return map

A root configuration R(p,w) is original state A reading a blank 0, entirely blank to its left, with right-of-head word

    10 (100)^p 010 e(w).

The blank start reaches R(0,0^infinity) in 10 transitions for I/II or 12 for III: A0 B0 C0 D0 D0 D1 E0 followed by the appropriate leftward clear of the two 1s and a step writing 1 on the left blank. The right-of-head word is 1001 followed by zeros.

For any root with right word 10(100)^p s, A0 B1 B0 enters C on the first 100 block or s, leaving physical 101. Each 100 block is traversed by C1 F0 A0 B1 B0 (C1 E0 A0 B1 B0 in III), leaving another 101. The local H(s) then returns on the final 1 of these p+1 frames. The boundary clear, F0 A1 (E0 A1 for III), and repeated F1 F0 A1 unwind each frame 101 to 010, until F (E for III) is on the left blank. One further step writes 1 and leaves A on the next left blank. The new right-of-head word is 1(010)^(p+1) H(s) = 10(100)^p 10 H(s). Each unwind F1 in III has a cleared zero on its right. This derivation uses only the defined local evaluation, so it applies to every successful H call.

Starting with s=010 e(w), the first root return uses the physical 010 base and gives suffix 10101 e(w), with p unchanged. The second return uses the physical 1010 recursive case, its remaining suffix being 1 e(w)=e(up(w)). Consequently it gives new suffix 10 0010 e(K(up(w))) = 100 010 e(K(up(w))). Thus two returns give exactly R(p+1,G(w)), where G=K composed with up. We require G to be defined for every iterate from all zero tokens.

The direct rules for G are:
- G(1w)=01 H(w).
- G(00w)=1 up(H(w)).
- G(01w)=11 K(w).
- G(02w)=12 K(w).
- Leading 2 is undefined.

## 4. Finite certificate of unbounded closure

The H, K, G equations are deterministic sequential transductions with finite control: buffer the at most three input tokens required to select a row; emit the indicated constant output prefix; then call H/K on the remaining suffix or enter the inert copy state. To implement up(H(w)), use a flag that increments only the first nonempty output token, then clears. The H output-leading invariant ensures that token is at most 1. All undefined patterns lead to error. The explicit transition table and flag implementation are in [TrioRecursiveTransducerCertificate.cjs](TrioRecursiveTransducerCertificate.cjs), commit 48de6be9a65ccc0cc222eb1d8ba46445a523ae9b.

The same file contains an untrusted synthesized 224-state partial deterministic automaton D, initial state 0, alphabet {0,1,2}. A finite prefix is accepted exactly when all its transitions exist; an infinite stream is in the language when every finite prefix is accepted. No terminal/accepting bit is needed. The certificate checker is independent of the automaton search:
1. Follow the zero transition from D's start until a repeated state, rejecting any missing edge. This proves the all-zero stream lies in D.
2. Breadth-first search triples (input-D state, output-D state, transducer state), starting (0,0,G). For each existing input-D transition on a token, execute the indicated transducer edge; reject error or any missing output-D edge while consuming every emitted token, then visit the new triple. No edge is skipped except a missing input-D edge.

The verified counts are 224 DFA states, 3 states on the seed path, 476 reachable triples and 545 checked edges. Reproduce with node TrioRecursiveTransducerCertificate.cjs. These finite checks imply for every eventually-zero D stream that G is defined and its output lies in D, since every finite consumed input prefix and each emitted output prefix follows a checked product path; defined eventual-zero inputs reach copy and produce eventual-zero outputs. Inductively G^n(0^infinity) is defined for all n, regardless of finite simulation horizon. By sections 1-3 the actual blank run has arbitrarily many positive-length pairs of root returns for all three exact source tables. Every completion of their sole hole follows these same prefixes and hence never halts.

## 5. Normalized exact source bridge and weighted macro theorem

A useful strengthening is to extend every H call through the clearing of its
left boundary 1. Use a cut between the left and right rays, write the known
left word nearest-first and the right word nearest-first, and designate the
head side L or R. The normalized call is

    (C,R; 1 L, s) --> (f,L; L, 0 H(s)),

where f=F for I/II and f=E for III. The head at the end is on the first
cell of L, which need not have been read. This removes the variable return
state from the earlier bridge and is valid for arbitrary outer tape rays.
The first three base windows are C,R;1|00 -> f,L;empty|010,
C,R;1|010 -> f,L;empty|0101, and C,R;1|110 -> f,L;empty|0100.
Their respective costs are (6,6,4) for I/II and (6,6,6) for III.

The recursive 100,1010,10110 cases enter the inner C call with left
prefixes 1011,10011,100011 respectively, in 5,6,7 transitions.
For 100, after the normalized inner call the window f,L;011|0
unwinds to f,L;empty|0010 in 3 or 5 transitions.
For 1010 and 10110 the first normalized call leaves f,L;0011|0 or
f,L;00011|0; both reenter C in 4 transitions, with left prefix
10111 or 101011. The second normalized call leaves f,L;0111|0
or f,L;01011|0, which unwind to f,L;empty|00010 and
f,L;empty|001010 in 4/5 transitions for I/II or 8/7 for III.
All unknown contexts are preserved.

Let h(s) be the number of primitive transitions of the normalized H
call; k(s)=h(s)+h(H(s)). Write (a,b,c,z,f)=(8,14,16,4,3)
for I/II and (10,18,18,6,5) for III. Here f is the cost of
clearing and unwinding one additional root frame. The H macro rows
from section 2 have additive costs, in their listed order,

    6, 6, 6, z, a+h(w), b+k(w), c+k(w).

The K rows have costs

    6+a+h(w), 6+b+k(w), 6+c+k(w), 6+b+k(w),
    6+c+k(w), z+a+h(w), a+6+h(w), b+6+k(w), c+6+k(w).

The four G rows have costs z+a+h(w), a+6+h(w), b+6+k(w),
c+6+k(w). The flag U raises the leading output token of H without
any additional primitive machine call. These identities follow by
composing the normalized windows; every cost is positive for an
active H or K call.

For the authentic root, enter the first frame in 3 transitions, each
100 block in 5, execute the normalized H, unwind the first frame in 2,
unwind each additional frame in f, then write the new left 1 in 1.
One root return therefore costs 6+(5+f)p+h(s).
The two-return map R(p,w)->R(p+1,G(w)) has exact cost

    18+b+2(5+f)p+k(up(w)).

This equals 32+16p+k(up(w)) for I/II and
36+20p+k(up(w)) for III. The seed cost is 10 or 12.

### Macro-boundary certificate

Instead of scanning buffered single-token states, the normalized checker
uses G,H,K,U,D, where D is the identity on the remaining stream.
For each reachable triple (input DFA state, output DFA state, mode),
it checks (i) every accepted length-three lookahead has exactly one
matching macro rule and (ii) every allowed rule prefix leads to a
valid output prefix and another reachable triple. The complete graph has
280 vertices and 350 edges; 412 accepted lookaheads are checked.
The six DFA states permitting an infinite zero suffix are
0,1,3,117,125,220. From every reachable macro triple with such an
input state, at most five additional zero tokens reach D, and the
output state then permits an infinite zero suffix. Copy-mode closure
checks all three possible digits. Thus for every accepted eventually-zero
input, the scan is finite, the output remains accepted and eventually
zero, and the exact source calls have finite positive primitive costs.
This is an unbounded induction, not a finite-epoch observation.

Run `node TrioNormalizedSourceCertificate.cjs`. It uses the earlier
untrusted DFA as data, reconstructs the macro product, and independently
checks every literal source window with opaque tails. The exact output
of the separate 64-epoch regression is 57,376 primitive transitions for
I/II and 70,076 for III, ending with token-prefix length 111 in each.
The regression is supplementary, not a premise of the proof.

## 6. Scope and reproducibility

The automaton was obtained by forward regular-language widening: union the seed/current prefix language with the exact G image, merge states with equal 12-step future behavior, determinize and minimize, iterate to a fixed point. Search is not trusted; the independent small finite product check is the certificate. The 224-state table is deliberately retained verbatim rather than asserted from observed words. The verified source is [TrioMacroModel.lean](TrioMacroModel.lean) (finite DFA/product, kernel `decide`, and total stream evaluation by measure `3*k + rank mode`), [TrioNormalizedTape.lean](TrioNormalizedTape.lean) (16 arbitrary-ray primitive windows per variant, H-call composition, two authentic root returns, and a quotient of the original zipper), and [TrioMacroSound.lean](TrioMacroSound.lean) (inductive macro soundness and original-machine `NeverHalts`). The exact bank interfaces are `BB6.Agent7TrioSound.I.table` / `I.never`, `II.table` / `II.never`, and `III.table` / `III.never` in that namespace. All three use a common mathematical certificate. Compiled closure artifact 15337496725, ZIP SHA-256 `c10663d13526bfb958db4684d388a140293849d426713c772f030985567b0dea`; source/audit artifact 15337071767, ZIP SHA-256 `58c874eb56181e871e21c9eeecf61c5d3ebaf996228b536c720b953509817af2`. The exact positive-cost nonhalting proof is kernel accepted; the sharper numerical cost identities in section 5 are independently executable mathematical derivations, not separately stated Lean theorems. No global decrement or enclosing parent Cover is claimed.
