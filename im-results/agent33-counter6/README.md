# Counter6 / H075: scalar floor(3y/2) countdown and third reset

## Status

**Computational advance, not a decision or Cover.** The live H075 representative `1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC` survives its third reset era, which takes 140,180,846 scalar updates and produces a countdown of 82,000,543 bits. The fourth era remains unknown. The current roster is the 29 November 515-group input (blob d795200a073b49e3c649f0fc005f323d1a6f9bf7). H075 has 16 literals and is not in the nine-group pending overlay. Agent20's MacroForestPart04.lean already establishes three conditional weighted transfers; this work studies the common recurrence rather than repeating those certificates.

Source: [DeepMind's verified Counter6 high-level acceleration](https://github.com/google-deepmind/cryptids/blob/main/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_HHH0LC.lean), blob c274472eb64cc6da7282da02a1f1556269b9fd78, theorem isHalt_iff_highLevel_acceleration. Its high-level start is (true,3,1).

## Exact reduction

Write y=x+7 in phase p=true, and y=x+9 in phase p=false. For every nonzero countdown d the supplied high-level rules reduce to

- T(y)=floor(3y/2);
- p'=p xor (y mod 2);
- d'=d-1 except when p=true and y odd, in which case d'=d.

This follows by substitution into the four parity/phase branches. In a block of n updates with O odd input values the free updates number floor((O+p)/2): the phase toggles exactly at each odd input, and the free update is the first, third, ... odd input if initially true. The phase becomes p xor (O mod 2). At d=0, true/odd is still a free update, yielding false; then the terminal/reset rules give:

| p | y residue | result |
|---|---|---|
| false | even | reset d=3y/2-6 |
| false | 1 mod 4 | reset d=(9y-29)/4 |
| false | 3 mod 4 | halt |
| true | 2 mod 4 | reset d=(9y-26)/4 |
| true | 0 mod 4 | halt |

All resets start at p=true, y=10. The first two eras give d=1 -> 27 -> 105136599; their terminal states are respectively false,y=22 and false,y=70091070.

## Divide-and-conquer acceleration

For n >= 0, T^n(2^n q+r)=3^n q+T^n(r), and the first n input parities are the same as for r. At intermediate i<n the difference is 3^i 2^(n-i) q, even, so this is an immediate induction. Splitting a block into halves and reducing each input modulo 2^(n/2) limits integer sizes within the recursion. Advance blocks of power-of-two length no greater than the remaining d, so no block crosses a countdown boundary. The bounded base case n<=32 has r<2^n and T^n(r)<3^n<2^64, allowing exact uint64 arithmetic there. The enclosing arithmetic uses GMP integers.

Reproduce with `g++ -O3 -std=c++20 fast.cpp -lgmpxx -lgmp -o fast && ./fast 26 105136599`. The deterministic self-test compares 1000 blocks against naive iteration. Tested with the following exact output (twice, approximately 11 seconds per run):

```
terminal n=140180846 odds=70088493 phase=0 ybits=82000542 ymod256=234 halt=0
next d bits=82000543 next d mod256=217
```

The countdown relation independently checks: 140180846-floor((70088493+1)/2)=105136599. The terminal y is even, so reset follows. The C++ driver is intended for the recorded cap and nonnegative countdowns fitting uint64; it is not a formal proof checker. The next d is far outside its range. The exact primitive clock is not computed.

## Frontier

All 16 literal machines empirically enter the same D7(0,0) hub, and preliminary testing suggests the same twelve-family section rules with variant-specific primitive costs. Prove these universally, and determine if a single representative dominates the whole group's weighted costs. The scalar fourth era cannot be attacked by another merely longer version of the existing explicit iteration; a structural result on T's parity words/countdown boundaries is needed. No halting status inferred.
