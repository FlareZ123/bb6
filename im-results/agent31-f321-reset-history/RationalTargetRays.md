# Density-zero obstruction on rational producing rays

Let A=A(k) be the integer defined by 7A+42k+58=2^(24k+25). We consider a non-Equal producer (A,D) of the dangerous anchor R=4A+6, with A+1<=D<=3A+1 and authentic Phase6. In particular A is even and D is odd. Put alpha=log_2(phi), where phi is the golden ratio.

**Theorem.** Fix positive coprime integers q,r with q<=r<=3q, and an integer b. The number of k<=K for which an authentic producer on qD=rA+b exists is O_{q,r}(K^alpha+log K), uniformly in b. More generally, for fixed q,r, the union over |b|<=K^beta has density zero when beta<1-alpha. This theorem is a paper derivation from the source inverse equations; it is not a Lean claim, nor an exclusion of the whole MiddleOdd strip.

## Proof

Use X=A+D+5,V=D+3. Reverse H has X'=X-1,V'=V/2; reverse F has X'=X-6,V'=(V+3X-24)/4. A weighted word (H weight 1, F weight 2) first crossing an even threshold L<=24k+18 has weight p=L or L+1. The guard barrier in MovingTargetInverse.md ensures a reached producer has such a word, regardless of its total history. At the endpoint Phase6 implies 2^(L+1) divides 2^p V'. Here initial X is even, so endpoint X has parity p.

Define S,Q,J initially zero. On appending H increase S by 1 and p by 1. On appending F increase Q by 3*2^p, J by (3S+24)*2^p, S by 6 and p by 2. Direct induction yields

    2^p V' = V + Q X - J.

The low-to-high binary digits of Q concatenate 0 for H and 11 for F (extend with zeros after the word). Write B=2^(24k+25). Substitution of 7A=B-42k-58 and qD=rA+b gives

    7q 2^p V' = C B - 42 C k - T,
    C = r+(q+r)Q,
    T = 58r-7b-21q + Q(23q+58r-7b) + 7q J.

Thus 42 C k + T = 0 mod 2^(L+1) is necessary, even when q is even. If T is odd there is no solution. Otherwise the number of k residues mod 2^L is at most 2^min(v2(C),L).

**Uniform valuation lemma.** For a fixed reduced slope, v2(C) is bounded independently of the word. If r,q are both odd then C is odd. Otherwise d=q+r is odd and r/d is strictly between 1/2 and 3/4 (the reduced endpoint slopes both have odd numerator and denominator). Set t=ord_d(2). The binary expansion of the 2-adic integer -r/d is purely periodic, with t-bit block W=r(2^t-1)/d, read low-to-high: -r/d=W/(1-2^t). In the ordinary real binary expansion of r/d, that block reads high-to-low and starts 10. In particular its top run of ones has length one. Let ell be the length of the low run of ones in W. If r is even ell=0; otherwise ell=v2(q), since 1-r/d=q/d. The high and low runs cannot touch within the block.

A legal infinite padded code Q consists entirely of even-length runs of ones. If ell is odd, the initial run already violates legality. If ell is even, the run across the first periodic boundary has length 1+ell, odd, and terminates before the end of the second block. Thus fewer than 2t bits can agree, and v2(C)<2t. More precisely v2(C)<=ell for odd ell and <=t+ell for even ell.

There are Fibonacci F_(L+2)=O(phi^L) first-crossing words. Take L the least even positive integer with 2^L>K. Discard O(log K) small k for which the guard barrier does not apply. Each word admits at most 2^(2t) residues (one when both q,r are odd). Each residue gives at most one k in [0,K]. Therefore the stated count follows. Union over bounded offsets multiplies the count by at most 2 floor(K^beta)+1.

## Refinement: valuation bound sublinear in denominator

Let d be odd as above, n=ceil(log2 d), j=v2(C). Consider length-n substrings entirely within the j agreeing low digits. At most 4 phi^n strings occur as substrings of the legal code: remove at most one unmatched 1 at either end, leaving a concatenation of 0 and 11, and count Fibonacci words at the three possible lengths. Reverse the substrings to ordinary real binary order. Successive length-n prefixes correspond to rotations of r/d, distinct for positions modulo t. Distinct numerators over d have separation >=1/d>=2^-n and hence cannot lie in the same half-open binary prefix interval. Consequently

    min(t,max(0,j-n+1)) <= 4 phi^n.

Since the preceding lemma gives j<=t+ell and ell<=n, it follows that j<=4 phi^n+n (also if j<n). This is O(d^alpha+log d).

Two consequences: (i) for odd r,q, a union over q<=K^gamma and |b|<=K^beta is density zero if 2gamma+beta<1-alpha; (ii) for arbitrary reduced slopes, a union over q<=c(log K)^(1/alpha) and |b|<=K^beta is density zero for sufficiently small c>0 when beta<1-alpha. For (ii), d<=4q and the valuation bound makes 2^j<=K^delta for a suitably small delta<1-alpha-beta; the number of slopes is polylogarithmic.

## Scope

This extends the fixed-offset Far-to-one obstruction to every fixed rational line through the MiddleOdd strip, and even to bounded-denominator families. It does not cover arbitrary exponentially large denominators, and density zero is not empty. The full authentic orbit question remains open.
