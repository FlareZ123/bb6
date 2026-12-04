# Prefix deficits and separated defect countdown for H041

This is an exact refinement of RecursiveBudget.md, not a proof of nonhalting.

Use A=02, B=22, C=00. Let F denote one zero-stop suffix operation; p(W) counts leading A pairs. For n allowed operations (possibly unlimited), let k be the actual count and define
D_n(W)=max_{0<=i<=k}(i-p(F^i(W))).
This quantity can be negative, and is nondecreasing as the budget increases. A signed prefix A^{-j} means deletion of j leading A pairs, only where they are present.

## Exact extension of alternating bulk rule

For G(A^a T) = F-budget(2 A^a T), the four-call alternating block may continue after the original a pairs have been used: newly produced leading A pairs of T are available too. Exactly k complete such blocks can be made if T permits k F calls, the outer budget is >=4k, and D_{k-1}(T)<a. The result is
    A^{2k} 2 A^{a-k} F^k(T).
Indeed, at the beginning of block i the residual has a-i+p(F^i(T)) leading A pairs. A block requires this to be >=1. This is precisely the deficit inequality. Each completed block preserves the signed-prefix interpretation because p(F^{i+1}(T))>=p(F^i(T)). The scanned-pair and first-digit sums are still
    L = 7 k(k-1)/2+(a+5)k+L_T,
    S = 4k+S_T.
The signed correction subtracts one scanned A per deleted prefix pair, exactly matching the linear a-i term in the earlier sum. If the suffix exhausts with D_k(T)<a, one final two-call transformation is possible, adding A and consuming one zero from the residual; the resulting word is normal.

D may be carried in every recursive evaluation. An A^a prefix subtracts a from the suffix deficit. A leading C^a conversion contributes max(0,D_tail) if the conversion completes, or zero if it does not. A G two-call block contributes 1+D_tail, a k-fold zero block contributes k+D_tail, and k alternating blocks contribute 2k+D_tail; a final two-call block gives 2k+1. These follow by listing the intermediate deficits relative to the starting prefix: in an alternating block the increments are 0,1,1,2,2 and the leading A prefix grows by two. Truncated single calls are handled literally. The first deficit crossing can be located by binary search on n. The augmented recursive implementation was compared with literal deficit accumulation for 13,797 finite word/budget combinations, with no discrepancy. This is a finite test of the implementation, not the proof.

## Separated gap countdown theorem

Define W(a_1,...,a_r)=C2 A^{a_1} ... C2 A^{a_r} C3. When a_i>=4^{r-i} for every i, its full F normalization has
    c=2*4^r-1, p=4^r, D=4^r-1,
and normal form
    A^{4^r} B A^{a_1-4^{r-1}} ... B A^{a_r-1} 3.
Proof: for r=0, C3 -> A3, c=1,p=1,D=0. For C2 A^a T, the first F converts C to A, after which G(A^a T) applies. If a>D(T), the extended alternating rule gives c'=4c+3, p'=2c+2, D'=2c+1. The remainder is B A^{a-c-1+p} followed by the old non-A suffix. Substituting c=2*4^{r-1}-1, p=4^{r-1} proves the assertion. The scanned-pair sum obeys L'=7c(c-1)/2+(a+13)c+L_T+5, and S'=4c+S_T+2, by the same block identities including the initial C and final two-call transform.

Consequently, a terminal event word
    B A^{a_0} B A^{a_1} ... B A^{a_{r-1}} 3
with r>=1 evolves to another odd-3 event under the following sufficient separation condition:
    a_0 >= 4^{r-1}-1,
    a_i >= 4^{r-1-i} (1<=i<r).
The new gap vector is
    (4^r-3, a_0-4^{r-1}+1, a_1-4^{r-2}, ..., a_{r-1}-1).
To see this, the odd-3 return gives C2 A^{a_0} U with U=W(a_1,...,a_{r-1}); three initial root zero-stops change the leading C first to 4, then 42 to 202, then 20 to B, resulting in B 2 A^{a_0} F(U). For F(U), the call count is c-1 and the deficit is D-1: the initial C conversion creates one A pair. Apply the extended alternating rule; the displayed gap formula follows from its final two-call block. There are exactly 3+4(c-1)+2=8*4^{r-1}-3 zero-stop returns. This also covers a_0=0,r=1 by absorbing the initial A of F(U) into the bulk prefix.

The theorem accounts for separated defect births without enumerating their intervening returns. It does NOT give an all-time invariant: when a gap is too short, a deficit crossing occurs. In the retained event-38 word the first internal gap is 65535, exactly one less than the required 65536. The next research problem is the collision map, not another brute-force tape scan. No global bound or roster decrement follows from this partial theorem.
