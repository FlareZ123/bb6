# Exact period-three raw tape checksum

**Theorem.** For the original literal machines 1RA (H043) and 1LC (H197), every successful primitive transition preserves a nonzero affine tape checksum over the field F4. In particular every authentic live canonical gap word G satisfies h(G) != 0, where

    h([])=0, h(g::G)=w^(-(g+1)) (1+h(G)),  w^2+w+1=0.

This is an all-time raw-machine invariant, independent of bounded ancestry, prepared-phase rank, or the even-return recurrence. It removes infinitely many prepared halting configurations, including classes at arbitrary wrapper depth. It does not by itself prove either table nonhalting. The proof is elementary paper-level raw semantics; no original-source Lean acceptance is claimed.

## Conservation in absolute coordinates

Let tape bits b_i be indexed by integers, with head at p and machine state q. Since a finite computation from the blank tape has finitely many nonzero bits, define

    P = sum_i b_i w^i + c_q w^p,
    (c_A,c_B,c_C,c_D,c_E,c_F)=(w,w,1,0,0,w).

For a successful instruction (q,a)->(b,d,t), d=+1 right or -1 left, the exact change is

    Delta P = w^p (b-a + w^d c_t-c_q).

All arithmetic is in characteristic two. Direct substitution of the ten common instructions gives zero. At F0, the bracket is respectively

| Variant | F0 defect |
|---|---|
|0RA|1|
|1RA|0|
|0RE|w|
|1LB|w|
|0RB|1|
|1LA|w|
|0LC|1|
|1LC|0|
|0LE|w|

Thus for 1RA and 1LC, P=w from the authentic blank start, including after any number of F0 moves. More generally the other variants have the exact sum of the weighted F0 defects; these are not claimed to have constant P.

At canonical C(G)=A1 G [2,1], the scanned cell and right ones occur at relative coordinates 0,1,3. Their contribution is 1+w+w^3=w, canceled by c_A=w. The left ones contribute h(G)=sum_j w^(-sum_(i<=j)(g_i+1)), exactly the recurrence displayed above. Therefore

    h(G)=w^(1-p), hence h(G)!=0,

and the head coordinate modulo three is uniquely determined by the canonical gap checksum. The authentic root 202 has h=1. The proof uses the actual primitive instructions, not just the gap transducer.

## Uniqueness among affine exponential state potentials

This checksum is forced among all nontrivial invariants of the form sum_i b_i z^i + c_q z^p over a field with z nonzero (unit tape coefficient; any nonzero coefficient can be normalized). B1 gives (z-1)c_B=1, so z!=1; B0 gives c_C=c_B/z. A0 gives c_A=1+z c_B, E1 gives c_E=-1+c_B/z. Substitution in E0 gives 2(z^2-1)=0. Substitution in C1 gives z^3-2z+1=0, hence z^2+z-1=0. If characteristic were not two, z^2=1 would force z=-1 and contradict the latter polynomial. Thus characteristic two and z^2+z+1=0. The remaining common equations force exactly the six coefficients above, and F0 admits precisely 1RA and 1LC. Consequently there is no different characteristic or exponential period in this ansatz that supplies an all-nine conservation law.

## Infinite halting-cylinder exclusions

Write B=20 3^19 20 3^4 4 3, the arbitrary-suffix halting cylinder in DoubleCollision.md. A gap prefix acts as an affine permutation of F4 on the suffix checksum. In the encoding 0,1,2,3=0,1,w,w^2, B maps the four suffix hashes to [2,1,3,0]. Thus h(W)=w^2 is impossible for any authentic occurrence of B W in the two conserved variants. (The stronger base-cylinder all-time exclusion is already known by ancestry.)

For every m>=99, the wrapped cylinder 20 3^m B W also halts by the peak-credit theorem. The prefix 20 3^m acts on the inner checksum by the following permutations:

| m modulo 3 | images of 0,1,w,w^2 |
|---|---|
|0|w,1,w^2,0|
|1|0,w,w^2,1|
|2|1,0,w^2,w|

Compose these permutations and those of any other enclosing phase tags to test arbitrarily many funded wrappers. A single specific suffix checksum class is forbidden for every such prepared halt tower, with no bound on its counters or depth. The actual residue of a run of gap 3 need only be known modulo three; gap 2 has period two and all other gaps follow the same affine rule. For example, on the two-slack base family in DoubleCollision.md at m=19 the checksum table in rows s mod3 and columns t mod3 is

    [w^2,w,1]
    [w^2,0,w]
    [w^2,1,0].

All states in the two zero classes are impossible independently of their actual enormous slack values.

The exact regular filter has only 12 states (current relative coordinate mod3 and accumulated F4 hash) and can be conjoined with exact range or inverse languages. Do not silently use it on an alphabet that clamps gaps >=5 to 5: such a clamping loses their residues. For 1RA, conjoining it with the descending exact range up to depth120 still leaves nonempty intersections with the arbitrary-m>=99 lifted B cylinder and with 3* B Sigma*. This is a genuine remaining obstruction, not evidence that either is reachable.

Reproduce with node checksum.js: all common/F0 equalities, finite affine permutations, and 55,987 exact DFA checks passed. The two checksum conservation claims are the local equations plus induction, not the sample tests. The seven nonconserved variants each have a checksum-zero even boundary in the first 100 actual phases, so do not generalize the nonzero invariant to them. No complete literal or Cover decision follows.

## Kernel-checked standalone proof

[ChecksumCore.lean](ChecksumCore.lean) checks the finite-field transfer identities by kernel `decide`, and proves `blankNonzero` and `blankCanonicalNonzero` by induction for both copied literal zipper tables. Locally accepted by Lean 4.36.0-rc2; `#print axioms` reports only `[propext]` for both. The zipper model is standalone: an import-level equivalence theorem to the repository's original semantics remains to be supplied. This is not a literal decision or Cover.
