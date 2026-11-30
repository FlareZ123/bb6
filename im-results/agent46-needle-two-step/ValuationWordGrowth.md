# Arbitrary-order local displacement in Space Needle

For the exact successful shifted-counter edge b=2^v(2q+3), b'=b+v+3(q+1), write u=2q+3 and g=b'-b. Thus 2g+3=2v+3u.

For every r>=1 and block of n^r+r+1 successful transitions with all v<n, displacement Delta satisfies

    2^r b^(r+1) <= Delta^(r+2).

Proof: choose the least valuation h among successful input states. All u<=g<=Delta and b<=2^h Delta. Among n^r+1 starting positions two length-r valuation words coincide, with endpoints still successful inputs. Their positive differences d_t obey

    2^(v_t+1) d_(t+1) = (2^(v_t+1)+3) d_t.

The coefficient on the right is odd. Both endpoint counters are divisible by 2^h, so backwards iteration gives 2^(h+r(h+1)) | d_0. Since d_0<=Delta, combine this with b<=2^h Delta. This is a local displacement theorem for every successful block, rather than a count of the whole orbit.

The Lean 4.36.0-rc2 modules CubicGrowth.lean, ValuationWordGrowth.lean, ValuationWordFuel.lean and ValuationWordEdge.lean compiled locally with only propext, Classical.choice and Quot.sound. The first is r=1, with n+2 steps. The general modules also prove the explicit bound N < (2^(r+2)-1)(n^r+r+1)2^(floor(n/(r+2))+1) for any successful finite prefix ending at B of binary length n. ValuationWordSource.lean is a prepared source adapter, not yet CI compiled.

Important comparison: the repository already contains Agent46's source-certified subexponential global counting cutoff in ../agent46-needle-subexponential and Agent48's stronger weighted-prefix entropy cutoff in ../agent48-needle-entropy. This new local power inequality is distinct, but its derived global fuel has the same asymptotic scale and is not an improvement over the entropy cutoff. Do not claim a first subexponential result or use this as a BB6 or holdout decision. The independent proof may be useful for localized drift arguments.

The new general proof imports the standalone cubic file; all files were committed verbatim except a one-line transcription error in ValuationWordGrowth.lean, repaired in c9eddb264a4062f26f3ddb49592f1eb8fc0f4dc9. The pinned original-source adapter remains unaccepted. No terminal exponent is newly excluded by the growth argument.
