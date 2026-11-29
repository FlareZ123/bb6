# F1=0RC row 2065: a finite inductive language for an unbounded run-length transducer

**Claim (original-source Lean accepted).** Every completion of the exact partial machine
`1RB0RC_0LA---_1LD0RE_1LE0LD_1RF1LD_1RA0RC`
runs forever on the blank tape. The sole undefined query B1 is never reached. This is the unresolved direct leaf 2065 in the F1=0RC sibling inventory, not the entire five-hole sibling or a global Canonical37 decrement.

## Root word and exact return

Use nearest-first left stack and an infinite implicit-zero right tail. At primitive step 105 the machine is in E scanning the zero immediately left of the right word

    1111 00000000 111111

with entirely blank tape to its left (also exactly the empty left list in the repository's sparse zipper). Write a root word as

    E [blank-left] (0) 1^4 0^r1 1^a1 ... 0^rm 1^am [blank-right]

and identify it with the finite list W of pairs (r_i,a_i), omitting the initial (1,4). The seed is [(8,6)]. All words in the certificate have positive r and a>=3.

Let P be the maximal prefix of W with r=1 or 2. Let (r,a) be the first remaining pair if any, and V the untouched suffix. Define

    Q = [(2,3)] ++ [(r_i+a_i-3,3) : (r_i,a_i) in P].

Change its last pair (p,3) to (p,6). If there is a remaining pair:
- r=3 reaches B1 and is unsafe;
- r=4 increases the last one's run from 6 to 6+a, then appends V;
- r>4 appends (r-4,a) followed by V.

If W is exhausted, append nothing (the right blank tail serves as the next zero run). For the safe cases this gives exactly the next left-blank E root, at strictly positive primitive cost

    38 + sum_{(r_i,a_i) in P} (6*a_i + 2*r_i - 4).

### Derivation from literal transitions

Use E(L;R) with L the physical left-of-head stack and R the right word including the scanned zero. Lists are written in order away from the head. The following identities involve arbitrary untouched suffixes and left stacks:

1. E(L;0111S) -> E(1L;011S) in 5 steps.
2. E(L;0110S) -> E(001L;0S) in 3 steps.
3. E(L;00111S) -> E(11L;011S) in 6 steps.
4. E(L;00110S) -> E(0011L;0S) in 4 steps.

Repeated use of 1 then 2 scans a pair (1,a), a>=2, pushes 00 1^(a-1) onto L, leaves the head on the next zero, and costs 5a-7. Use 3 followed by that scan for (2,a), a>=3, or use 4 for a=2; the push is 00 1^a and the cost is 5a-6. The same identities apply at the implicit right blank. Thus after scanning the initial (1,4) and P, the stack is a reversed sequence of blocks 00 1^k, k=a+r-2>=2; its bottom block is 00 111.

At an E head on 0001, the first three transitions are E0,F0,A0, placing B on the one; this is the only failure branch in the root algorithm. At 0000S, the first nine transitions instead leave D scanning the top of the physical left stack, with right tail 0111S. D0 writes 1 and moves left into E on the second zero of the top 00, costing one more step. Hence the initial turn costs 10 and yields E with right word 010111S and left stack beginning 1^k.

For E on 010T, five transitions leave D scanning the physical left stack with right tail 111T. D1 consumes each of the k leading ones, writing zero, then D0 writes one on the first zero and moves left into E on the second zero. This costs k+6 and yields E with right word 01 0^k 111T; the left stack has lost 1^k00. For the bottom block, the two zeros are implicit blanks, so the resulting physical left stack is blank. Since every k>=2, the new right word begins 010, allowing the next identical pop without a B1 query. After the final pop, one more six-step 010 turn with blank-left stack replaces the leading singleton one by four ones and consumes one following zero. 

Consequently the output contains the k_i-1 zero runs in original scan order, each followed by three ones except the rightmost one, followed by six ones (the initial turn produced an extra triple). For a finite unscanned pair r>=4, the remaining S is 0^(r-4)1^a V, merging its ones exactly when r=4. For an infinite right blank, there is no finite remaining pair. This proves the stated rewrite for every finite root word with the indicated safe prefix and positive runs. The cost is 10+6 for the initial and final turns plus, for each scanned pair including (1,4), (5a+r-8)+(k+6)=6a+2r-4. The implicit initial pair contributes 22, so the total is 38 plus the sum over P. Every used raw query is defined.

## Inductive certificate

`zero_rc_2065.py` constructs a finite language L by recording the boundary-padded 6-grams in the first 200 root words. The language consists of *all finite words* W whose padded sequence S^5 W T has only those grams; S,T are distinct boundary symbols. There are 218 admitted grams. The seed belongs to L. The language does not encode a bound on word length.

The exact rewrite is a sequential transducer with one delayed output pair. Initialize pending p=2. While scanning input pairs with r=1,2, emit (p,3) and set p=r+a-3. At the first r>=4, emit (p,6) followed by (r-4,a) if r>4, or emit only (p,6+a) if r=4. Thereafter copy each symbol. If the input ends before a turn, emit (p,6) and then the terminal marker. If the input ends in copy mode, emit only that marker.

The exhaustive checker explores the product of:
- the input's last five symbols;
- the output's last five symbols;
- the transducer's finite pending value, or the distinguished copy mode.

For each reachable product state it enumerates every input edge licensed by the input grammar, checks that no scanned r=3 occurs, and checks every emitted output edge against the same grammar, including the terminal marker. For nonterminal inputs it explores the successor state. Because the input alphabet and pending values are finite, this is a complete graph exploration, not a bounded-depth test. Exactly 259 reachable product states suffice. All checks pass. Thus for every word in L the rewrite is defined, is safe, and produces another word in L. Induction on the number of root returns gives arbitrarily long defined raw execution for every completion, since each return costs at least 38. That establishes the claimed nonhalting mathematically conditional only on the reproducible finite checker and the literal transition derivation.

The independent sparse-zipper implementation also checks exact agreement for the first 200 returns through primitive step 235175. This finite trace is a debugging cross-check and is not the induction proof.

## Remaining integration

`ZeroRC2065Data.lean`, `ZeroRC2065Language.lean`, `ZeroRC2065Raw.lean`, and `ZeroRC2065.lean` implement the finite language induction, root return, unbounded liveness, and original zipper projection/soundness bridge. The theorem `BB6.Agent34F344F1.ZeroRC2065.never` passed [original-source workflow 46324165847](https://github.com/FlareZ123/bb6/actions/runs/46324165847) on commit `2456e60b1d376150080074decd7238691a79220a`. It is now included in the exact F1=0RC cut generator. Full sibling root closure is separately checked by run 46324365601; no global roster decrement follows from the leaf proof alone.
