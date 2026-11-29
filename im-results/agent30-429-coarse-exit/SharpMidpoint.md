# Complement-weighted first-resonance defect and linear scale threshold

## Statement

For the normalized prepared-section returns in [BB429ResonanceNormalized.lean](BB429ResonanceNormalized.lean) and [OddLeadingDigit.md](OddLeadingDigit.md), the large quadratic-in-deviation threshold can be replaced, at the paper-proof level, by **m >= 1024 d**. More precisely, for either

- 216*16^h <= d <= 234*16^h, or
- 864*16^h <= d <= 936*16^h,

with natural h,m,d, d mod 4 = 2 and m >= 1024*d, the same conclusion is a successful accelerator section return within 16*m+4*h+15 steps from prepared(m,d). This includes infinitely many odd-parity Cantor resonances. It is not a blank-root decision. The proof below uses the exact PhaseBlocks equations and the existing paper/Lean second-burst arguments; this new improvement has not been Lean compiled.

## Exact defect equation

Write the block equations as in BB429CoarseExitExtended. Let the leading U coefficient satisfy A(i+1)=4A(i)-2r*e(i), with e in {0,1}; put xi(i)=U(i)-A(i)*P, eta(i)=V(i)-r*P. Let phase flip each block, with baseline phi(true)=-18 and phi(false)=6. Define

    E(i)=3*xi(i)-2*eta(i)-phi(phase(i)).

For e=1, the equations give E(i+1)=4E(i), in both phases. For e=0, the equations give

    E(i+1)=4E(i)+6*(eta(i)-19)   in true phase,
    E(i+1)=4E(i)+6*(eta(i)+1)    in false phase.

Thus only complemented digits add error. With eta(0)=y, E(0)=0, and C_i=word4(not e,i), induction using y+18i <= eta(i) <= y+42i yields

    6*(y-19)*C_i <= E(i) <= 6*(y+42i+1)*C_i.

No branch enumeration, separation estimate, or digit-count bound is needed in this lemma.

## First resonant cancellation

At n=2s, first leading-zero resonance forces the next two digits 10, 2A(n)=r and d=18+216*C_n. Initial errors x=2d+48j, y=3d+9+72j have defect -18 in true phase; the phase at n is again true. The half-cancellation has exact U-coordinate a=2U(n)-V(n)+27 and V-coordinate rP+Y0=V(n)+33. Consequently

    3a = eta(n)+45+2E(n).

Putting C=C_n, m=j+s and 1+12C=d/18, the preceding induction gives

    3a >= y+36s+45+12*(y-19)*C
    3a <= y+84s+45+12*(y+84s+1)*C.

Substitute y=3d+9+72j and eliminate C:

    3d^2-72ds-10d+648s+1152 <= 18*(3a-4dm)
    18*(3a-4dm) <= 3d^2+12ds+10d+792
    72m+3d+42-36s <= Y0 <= 72m+3d+42+12s.

In particular the large scale F=16^s from the older error bound disappears from the coefficient estimate. The cancellation is exact; no heuristic independence between word and rank error is invoked.

## Linear threshold and substitution into existing proofs

Take T=16^h and assume 216T <= d <= 936T, s<=3T and m>=1024d. Then s<=d and d>=216. The exact coefficient lower bound implies 3a-4dm >= -d*(4s+1), since subtracting -18d*(4s+1) from its RHS leaves 3d^2+8d+648s+1152 >= 0. The upper bound implies 3a-4dm <= d^2: indeed 3d^2+12ds+10d+792 <= 18d^2. Also

    d*(4s+1) <= 13Td <= Tm,
    d^2 <= 936Td <= Tm.

The rank inequalities imply 72m <= Y0 <= 73m, using 36s<=3d+42 and 3d+42+12s<=m. Hence the improved affine estimates are

    4dm-Tm <= 3a <= 4dm+Tm,
    72m <= Y0 <= 73m.

For the first normalized interval choose s=h+2; for the second s=h+3. Both satisfy s<=3T, d<=16^s, m>=8192(h+1) and m>=32(s+1), since h+1<=T. Thus the existing parity_large_budgets and prepared_parity_cycle_data apply. In the source proof of prepared_resonant_midpoint the old quadratic bound was used only to obtain j>=2, y>153 and to convert the earlier envelope into affine estimates. The first two now follow from j>=2 and d>=6. The exact defect envelope gives the replacement conversion. The remaining U upper cap and V upper cap follow from the unchanged errors/cap argument and eta(n)<=y+84s. The second F burst, the parity-12 exit, the parity-0 normalized even-band exit and the odd-leading direct zero exit are unchanged. Nonresonant d returns through prepared_large_except_odd_digits. This proves the claimed paper-level composition, conditional only on the previously cited exact accelerator lemmas (not on any conjecture about the genuine root).

## Next mathematical target

The same bound allows studying a significantly wider set of prepared section entries with deviation on the order of m. It still does not imply an invariant for every genuine section entry. In particular the two normalized intervals are not the full Cantor range, and the existing counterexample to unrestricted low-side safety must not be overlooked. A formal adapter should use the exact defect recurrence, not duplicate the older dense-word estimates. 
