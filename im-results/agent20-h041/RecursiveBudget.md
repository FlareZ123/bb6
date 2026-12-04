# Recursive budget acceleration for the H041 zero-stop phase

This extends FullReturnMap.md; it is an exact algorithm, not a proof of nonhalting. After the distinguished initial pair 22 is stable, write F for the suffix-only zero-stop operation, with A=02, C=00. F is partial: it is undefined if there is no pair with second member 0 before the terminal event. For every applicable T:
- F(A T)=A F(T)
- F(C T)=A T
- F(20 T)=002 T
- F(22 T)=002 F(T).

Keep a budget n of F calls (or infinity), stopping early when F is undefined. Return the resulting word, actual calls k, total number L of scanned pairs (including stop pairs), and total S of their first digits. With the stable root 22, the primitive defined-step cost is exactly 24k+18L+5S. Prefixing A^a contributes ak to L and nothing to S, without changing k. Leading C^a converts one pair per call, so the first k<=a calls contribute k(k+1)/2 to L and zero to S; once converted, recurse on the suffix with stable prefix A^a.

For words beginning with 2 introduce G(U,n)=F-budget(2U,n).
For U=0T, two calls turn 20T into A2T, contributing L=2,S=2; if budget=1 stop at 002T.
For U=2T, the same two-call identity holds with T replaced by F(T), assuming that call exists. The cost is L=2+L_T,S=2+S_T; if F(T) is undefined the original word already has no zero-stop. A budget of one returns 002F(T).

## Bulk alternating runs

For U=A^a T, each complete leading A can be consumed in four outer calls, with one F call on the distant suffix T, adding two stable A pairs. In particular for k<=a consecutive successful calls on T:
    G(A^a T,4k) = A^(2k) 2 A^(a-k) F^k(T).
Counts:
    L = 7k(k-1)/2 + (a+5)k + L_T
    S = 4k + S_T.
At the ith block, i starting at zero, the first two outer calls scan 2i+1 pairs each; the next two together scan 3i+a+3+L_Ti. Each block has first-digit sum 4+S_Ti. Summation gives the formulas. Thus call the budget routine on T with budget min(a,floor(n/4)), once, rather than processing a alternating pairs. If that routine stops early, one more two-call 20 transformation is possible, adding a stable A; then F is undefined. If it uses the full budget, recurse on 2A^(a-k)F^k(T) with the remaining budget and add the stable prefix's contribution.

For U=C^a T, consume k=min(2a,floor(n/2)) zero digits by two calls each, giving A^k 2 followed by the unconsumed U. Total L=k(k+1), S=2k. Recurse on the remainder, adding k per subsequent outer call to L. Remaining cases use the one- or two-call identities above. The implementation uses run-length encoded pairs and arbitrary precision integers; an odd leftover digit is stored separately.

These identities give exact recursive evaluation, including finite truncation, rather than an extrapolation from repeated observed configurations. Correctness follows by substituting the four elementary F identities and inducting over the finite number of applicable calls; termination of the unbounded zero-stop phase was proved in FullReturnMap.md.

## Validation and authentic trajectory

Exhaustive comparison with literal suffix F on all binary digit words through length 8, optional terminal 1 or 3, and budgets 0,1,2,3,4,5,8,13,infinity passed (181226 F and 129175 G recursive calls in the test). Complete normalization matched direct return evaluation on all domain words through length 9. The executable includes a fresh literal-F regression test. In the retained event trace, event 27 is at 34,985,523,767 defined steps and event 28 is at 40,146,833,018 defined steps; the difference is 5,161,309,251 defined steps and 32,222 root returns (including the terminal event).

Event indices count terminal-event configurations beginning with D([], [3]) at index 0. The retained exact trace records index 38 as an odd terminal 3, length 2,693,975, after 25,265,426,603,601 defined primitive transitions from the blank tape, and 4,040,938 root returns. Its pair-run representation (a,b,count), followed by final digit 3, is:
    (2,2,1),(0,2,1048568),(2,2,1),(0,2,65535),
    (2,2,1),(0,2,49422),(2,2,1),(0,2,126582),
    (2,2,1),(0,2,7230),(2,2,1),(0,2,8745),
    (2,2,1),(0,2,267),(2,2,1),(0,2,39466),
    (2,2,1),(0,2,1105),(2,2,1),(0,2,57); terminal 3.

Reproduce with recursive_budget.py --test and recursive_budget.py --events 39. The previous checkpoint transcription of the event-38 figures was incorrect; the retained trace above is authoritative.

This is a finite computed prefix, not a machine verdict or BB(6) bound. The remaining substantive objective is an invariant for the terminal-event map, or an exact halting certificate. In particular, even EOF with all second digits 2 is not itself a halt; it produces a terminal 1, whose subsequent position matters.
