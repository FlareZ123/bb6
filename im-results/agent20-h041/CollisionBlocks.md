# Local collision blocks in the H041 zero-stop normalizer

Use A=02, B=22, C=00, P=C2, and G(U)=F-normalization of 2U (as in Deficit.md).

## One isolated defect

For arbitrary suffix T and g>=1, the exact six-call block
    F^6(2 B A^g T)=A^3 2 B A^{g-1} T
holds. In binary digits (2 represented by 1), it is the literal prefix trace
    11101 -> 0010011 -> 0110011 -> 0100111 -> 0101111
where the last displayed transition is not the complete six-call trace; the authoritative verification is the finite-prefix checker below, which performs all six calls on 11101 and obtains 010101111. No scan goes beyond the displayed prefix. The block has L=13,S=8, and leading prefix grows by 3. Thus g blocks cost 6g calls, L=13g+9g(g-1), S=8g; adding a residual evaluation of h calls contributes 3gh to L. The prefix deficit advances by 3g.

## Multiple adjacent defects

For b>=2, write b=b0+3m with b0 in {2,3,4}. Define constants:
    b0   k0  p0  L0   S0  q0  residual
    2    10   5   33   14  1   B B
    3    24  12  164   34  2   B B
    4    20  10  118   30  1   B A B
For g>=q0 the exact prefix identity is
    F^k(2 B^b A^g T)=A^p residual A^{g-q0} T
with
    k=k0+24m, p=p0+12m,
    L=L0 + m(166+12k0)+144m(m-1), S=S0+36m.
Here k=2p. This is valid for arbitrary T; if T is normal the output is normal, hence this is the complete evaluation. For arbitrary T recursively evaluate the residual, preserving the stable A^p prefix.

Proof: first F rewrites 2 B^b A to P^{b+1}2 at scan cost L=b+1,S=2(b+1). Let H=00222. Two finite prefix identities are
    F^8(P^3)=A^4 H                  (L=25,S=8)
    F^24(H P^3)=A^12 H             (L=175,S=30).
Each applies with an untouched arbitrary suffix. All intermediate steps have a zero-stop within the finite displayed prefix, so these identities and the three base cases are verified exhaustively by the following self-contained checker; no machine-state assumptions are used. Comparing b+3 with b, the added cycle after the first eight calls contributes 175+4*24 scans, the initial call adds 3, and the remaining k(b)-9 calls cost 12 extra scans each. Thus L(b+3)-L(b)=166+12k(b); S increases by 36. The maximum prefix deficit in each base/cycle is attained at its final step; p advances by half the call count. This proves the formulas by induction.

    def step(w):
        for i in range(0,len(w)-1,2):
            if w[i+1]==0:
                d=w[:i+2:2]
                return tuple(x for a in d for x in (0,)*(1+a//2)+(2,))+w[i+2:],len(d),sum(d)
            assert w[i+1]==2
        raise AssertionError("prefix identity read past boundary")
    A=(0,2); B=(2,2); P=(0,0,2); H=(0,0,2,2,2)
    def check(w,n,v,L,S,D):
        l=s=0; d=0
        for i in range(n):
            w,a,b=step(w); l+=a;s+=b
            p=0
            while w[2*p:2*p+2]==A:p+=1
            d=max(d,i+1-p)
        assert (w,l,s,d)==(v,L,S,D)
    check((2,)+B+A,6,A*3+(2,)+B,13,8,3)
    check(P*3,8,A*4+H,25,8,4)
    check(H+P*3,24,A*12+H,175,30,12)
    check((2,)+B*2+A,10,A*5+B*2,33,14,5)
    check((2,)+B*3+A*2,24,A*12+B*2,164,34,12)
    check((2,)+B*4+A,20,A*10+B+A+B,118,30,10)

The six-call rule was compared against the unoptimized deficit evaluator in 7,620 finite word/budget cases; the cluster rule in 4,960 cases, including non-normal suffixes and truncated budgets. These are additional implementation checks, not the proof.

## Frontier

The first actual one-short collision (event 38) is now crossed without enumerating its 2,890,093 zero-stop returns. Event 39 is odd-3, length 4,620,705, defined-transition clock 74,260,610,313,148, cumulative root returns 6,931,032. This is finite evidence only. The key structural gain is that a cluster of arbitrarily many adjacent B defects with sufficient following A gap reduces to at most two B defects and consumes at most two A pairs, with closed clocks and a proof independent of the suffix. This offers a possible locality invariant for the terminal-event map, but no all-time result has yet been obtained.
