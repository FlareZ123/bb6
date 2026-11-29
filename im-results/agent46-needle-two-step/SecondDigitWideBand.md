# Two-digit exclusion of the complete second-level wide band

**Status:** the arithmetic proof has been translated into `SecondDigitWideBandArithmetic.lean`, and its original-source lift is `SecondDigitWideBandSource.lean`; targeted CI using the pinned original Cryptids toolchain (Lean 4.35.0-rc4) is pending. The local Lean 4.36.0-rc2 distribution was reconstructed and used for a standalone kernel check of the modulo-22 cycle. Until the source-chain CI passes, treat the full formalization as unverified. It excludes every immediate-parent valuation in a larger interval than Agent 20's [wide-residue-cut theorem](../agent20-needle-coprime/SecondLevelWideResidueCut.md), including all exceptional residues and both odd/even ancestry types. Other valuation intervals, blank-root reachability and BB(6) remain open.

## Theorem

Let \(r\ge50\), \(n=3^{2r-1}\), \(d=1+\lfloor\log_2 n\rfloor\), \(a=(3n+5)/2\), \(A=2^a\), and \(P_r(A)=\sum_{i=0}^{2r-1}(-3)^iA^{2r-1-i}\). Let \(55y=8AP_r(A)+25\). If
\[
(2r-1)s\ge a,\qquad (2r-3)s\le2a-2d-16,
\]
then no natural \(q\) satisfies \(y=(2^{a+s}+3)q+3\cdot2^{a+s-1}+a+s+2\). This rules out valuation \(w=a+s-1\).

The previous band \((r-1)s\le a-d-3\) is wholly included: it implies \((2r-3)s\le2a-2d-6-s\), and \(s\ge16r>10\). The upper endpoint increases from \(\lfloor(a-d-3)/(r-1)\rfloor\) to \(\lfloor(2a-2d-16)/(2r-3)\rfloor\), a gain of order \(a/r^2\).

## Proof

Put \(u=2^s,\ D=Au+3,\ C=165n+110s-50,\ S=\sum_{i=0}^{2r-1}u^i\).
The exact parent equation implies \(D\mid2y-2w+3\), hence \(D\mid16AP_r(A)-C\). Since \(Au\equiv-3\pmod D\), the polynomial gives \(u^{2r}AP_r(A)\equiv3nS\pmod D\). Multiplication by \(u^{2r}\) and cancellation of 16 (as \(D\) is odd) give an integer \(z>0\) with
\[
Dz=C2^{2rs-4}-3nS. \tag{1}
\]
Positivity follows from \(C>48n\) and \(S<u^{2r}\).

Elementary bounds: \(s\ge16r,\ d\le4r-3,\ s<n/2,\ C<2^{d+8},\ C<2^{a-2}\). Indeed \(9^r\ge64r^2\) for \(r\ge3\) by induction, so \(a\ge32r^2\), and the lower band gives \(s\ge16r\). The bit-length bound follows from \(n<2^{4r-2}\). The upper band gives \(s<(3n+5)/(2r-3)\le(3n+5)/97<n/2\); hence \(C<220n<2^{d+8}\). Finally \(a>d+10\) by the first two bounds.

### Adaptive first digit

Set \(m_*=a+s-4=L_*s+c_*\), \(1\le c_*\le s\). If \(c_*\ge d+3\) take \(m=m_*,L=L_*,c=c_*\); else take \(m=m_*-c_*,L=L_*-1,c=s\). Thus
\[
m=Ls+c,\quad d+3\le c\le s,\quad
4\le\lambda:=a+s-m\le d+6.
\]
Here \(L\ge0\) since \(a>(2r-3)s/2\). Put \(M=2^m,\ R=\sum_{i=0}^Lu^i\). The lower band ensures \(m\le2rs-4\), \(L\le2r-1\). Reduce (1) modulo \(M\): \(D\equiv3\), \(M\mid u^{L+1}\), and 3 is invertible, so
\[
z+nR=kM,\qquad k\in\mathbb Z_{>0}. \tag{2}
\]
Since \(R<2u^L\), \(0<nR/M<2n/2^c<1/4\). Dropping the negative term in (1),
\[
z/M<(C/16)2^{(2r-2)s-2a+\lambda}
<2^{d+4+(2r-2)s-2a+\lambda}\le2^{s-6}=u/64.
\]
The final inequality uses the new upper band and \(\lambda\le d+6\). Thus \(0<k<u/32\).

If \(m+s>2rs-4\), then \((2r-1)s-m<4\), giving \(z/M<(C/16)2^{(2r-1)s-a-m}<C2^{-a}<1/4\). Hence \(k<1/2\), impossible. Otherwise \(m+s\le2rs-4\), \(L\le2r-2\), and \(u\mid2^{2rs-4}/M\).

### Second digit

Substitute \(z=kM-nR\) into (1), add \(3nR\), and divide by \(M\):
\[
3k+2^{a+s}k-2^\lambda nR=C2^{2rs-4}/M-3n(S-R)/M.
\]
Modulo \(u\), the high powers vanish, \(R\equiv1\), and \((S-R)/M=2^{s-c}(1+u+\cdots+u^{2r-L-2})\). Therefore
\[
3k-2^\lambda n\equiv -3n2^{s-c}\pmod u. \tag{3}
\]
The right side has magnitude \(<3u/8\). The left side has magnitude \(<u/8\): \(3k<3u/32\), and \(2^\lambda n<2^{2d+6}\le2^{8r+2}<u/8\). Their difference has magnitude \(<u/2\), so (3) is an **integer equality**, not merely a congruence. Hence \(n\mid3k\). Equation (2) gives \(n/3\mid z\), and (1) then gives \(n/3\mid C\) since \(n/3\) is odd.

### Coefficient contradiction

Because \(C=165n+5(22s-10)\), coprimality with 5 gives \(n/3\mid22s-10\). For every \(r\ge50\), \(97s<3n=9p\) with \(p=3^{2r-2}\), hence \(0<22s-10<3p\). Since \(p\mid22s-10\), the quotient is 1 or 2. But \(3^k\pmod{22}\) cycles through \(1,3,9,5,15\), so neither \(p\) nor \(2p\) is congruent to 12 modulo 22, whereas \(22s-10\equiv12\). Contradiction.

## Scope

No finite prime enumeration or second-parent assumption is required. Every previous wide-band exception is excluded at the immediate-parent level. The arithmetic file formalizes the integer quotient, adaptive cut, and second-digit equality; the source file lifts the result through the exact inverse of the pinned original high-level transition. This does not decide blank-root reachability or BB(6). Local Lean 4.36.0-rc2 has been bootstrapped; the repository-dependent kernel check is pending in the targeted CI workflow.
