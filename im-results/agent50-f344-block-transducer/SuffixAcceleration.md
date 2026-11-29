# F344 suffix acceleration and first controller failure

**Conditional on the saved n=10 frontier**, the F344 suffix operation G from Agent7's [ternary controller](../agent7-far/raw0-macro/TERNARY-CONTROLLER.md) first fails its required F3/zero-MSB return on call **23,572,119,538** (one-based). It returns C3, with a low first block 4, after 1,277 primitive steps. Earlier calls do return F3 with low MSB. This is an accelerated computation with a paper derivation, not a Lean-source-certified blank-root decision. It falsifies the all-time G-return hypothesis for that saved seed; it does not show F344 halts.

The exact pre-event **full-machine** block word is

    D8D8DD998DDCDCD8D99DD99599330C30CCC330C32C30CB0C32CCB2C30C30C30CC330CC32CCB2C30CC30C30C330C30C332CB0CC30C3330C32CB0C30C30CC30C3330C30CCB0CB332CB0CB0CCB2C30C3332CB0CB0CC30C30CCB2CC30619

The head is at block index 23 (zero-based), D0, physical right-to-left block order, with blank exterior. The primitive elapsed count relative to the saved n=10 B0 frontier is **101,007,801,268,078**. The event occurs in the n=23 frontier epoch, whose preceding complete epochs account for 15,690,519,963 G calls. It is G call 7,881,599,575 of that epoch. Direct block replay for 20 million further exits from this configuration did not encounter an undefined transition or another B0 frontier with at least two leading 6 blocks and blank exterior on the right; the replay is bounded evidence only.

## Exact acceleration of the regular prefix of a suffix

Use the corrected 4-bit block transducer in this directory, with controls A..F at offset 0 on leftward entry, offset 3 on rightward return. Write the regular segment as

    X 9^(r-1) Y 6^k

where X is 1 or 5, Y is 8 or 9, r,k>=1. The following suffix starts with a low-MSB block and must successfully answer its D0 calls with F3 and low MSB. Paired A0 requests toggle its first bit twice and restore it, returning B3 then C3. These pairs need no assumption about other suffix bits.

* D0 on X=1 writes 5 and returns F3 (3 steps). D0 on X=5 writes B and calls E0 on the next block (6 steps), then A3 on B writes 1 and returns F3 (12 steps). Thus N D requests toggle X N mod 2 times, issue E=floor((N+[X=5])/2) E0 requests, and cost 3N+15E internally.
* Each interior 9, given a B0 or E0 request, writes 6 and calls B0 to its next block. If that returns A3, it makes two further E0 calls, on success returning A3 with its own block restored to 9. These are the block transitions A3/6 ->7,E0,L; A3/7 ->3,E0,L; A3/3 ->9,A3,R. Thus each request generates BEE, with internal cost 30 for B and 34 for E. A batch of M requests of which e are E costs 30M+4e and expands to (M',e')=(3M,2M). After r-1 such blocks the final Y gets M=3^(r-1)E requests.
* The last Y on input B0/E0 alternates 8->9 and 9->8. From 8 it directly returns A3 with cost 7/11. From 9 it changes to 6 and invokes Agent7's P_k on the 6 run; the returned B3 sees 6, calls A0 twice then D0 on the run's leading 2, which restores 6 and returns F3. F3 on 7 restores 8 and returns A3. Apart from P_k, these costs are 16/20. Hence H=floor((M+[Y=9])/2) P_k calls occur; Y toggles M mod 2 times. Each P_k makes 3^(k-1) D0 calls on the following suffix, and p(k)=14 for k=1 or 69*3^(k-2)-9 for k>=2 is its cost excluding those D calls but including external A calls. The final Y/runs cost 7M+4e+(9+p(k))H.

Consequently a complete regular segment propagates N -> 3^(k-1) floor((3^(r-1) floor((N+[X=5])/2)+[Y=9])/2) D requests. Its only permanent changes are the X/Y toggles. For every finite N this is an exact conditional macro by induction on requests and on the P/Q/R prefix identities. The inverse minimum request count is computed by reversing the monotone floors and multiplications (ceil division). No expansion of the exponential call word is needed.

The saved seed parses into 41 regular segments ending at index155 with exceptional tail 1830C8. The tail answers the first three D calls successfully, and the fourth returns C3. The first top-level G call that touches this exception is 10,813,434,914; that top-level call still returns F3, but breaks the old segment grammar. Reparse the new word, advance to the next exceptional tail call, and execute that full G directly. This is repeated ten times:

| Epoch | Regular prefix ends at index | Cumulative top G count | Total G primitive steps (including final event) |
|---|---:|---:|---:|
|0|155|10813434914|46087441776862|
|1|150|22902991062|97613780950238|
|2|132|23502296258|100168051964398|
|3|125|23564296970|100432302334846|
|4|114|23572045874|100465328580874|
|5|81|23572112892|100465614216354|
|6|70|23572119532|100465642514004|
|7|18|23572119534|100465642516974|
|8|9|23572119536|100465642518732|
|9|0|23572119538|100465642520012|

The regular prefix contracts dramatically at these exceptional events. The final G return is the first top-level non-F3 return, not a halt.

## Reproduction and remaining work

Run `python3 im-results/agent50-f344-block-transducer/suffix_acceleration.py`. The code derives every block step from the literal partial table, checks 1,000 direct successive G calls against accelerated tape and exact costs, and reconstructs the first anomalous full-machine state by skipping only successful P/Q/R subcalls before the bad D call. The corresponding local experiment passed under Python. The controller's original-source Lean bridge and authentic n=10 frontier entry remain unproved in this contribution. Do not treat the relative count as an exact blank-root count or a lower bound on BB(6). The next useful work is to analyze the full continuation after the C3 return, rather than attempting to prove an invariant already falsified by the accelerated trajectory.
