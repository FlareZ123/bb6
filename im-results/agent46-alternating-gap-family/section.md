# One-stack canonical return and finite-state reduction

**Scope.** Exact arbitrary-natural-gap return for the six unresolved machines H043 (1RA), H089 (0RB), H182 (1LA), H188 (0RE), H461 (1LB), H495 (0RA), based on the exact local laws in [gap-run.md](gap-run.md). This removes the entire right-run list from the *iterated* decision problem, including the formerly unbounded B scan. No blank-root decision is asserted; proof is at the paper-level local-step interface, not Lean source accepted.

## Canonical section

Write C(G) for A with scanned bit 1, left gap list G (nearest first), right runs (2,1). The authentic blank entry is C([2,0,2]) at 32 successful moves. From any C(G), the next canonical return or F1 query occurs after finitely many primitive moves. Define V initially [1], representing the reverse of the right-run tail following the first run. Throughout the leftward m=1 sweep the first right run is exactly 2. Maintain that invariant by the following scan. G is the remaining left list; empty means infinite blank, and any increment or decrement of its absent first gap is a no-op. Each continuation consumes at least one gap, hence the left scan is finite.

| Left prefix consumed | Condition | Append to V | Cost | Action |
|---|---|---|---:|---|
| 3 | | 11 | 4 | continue |
| 2 1^k 2 | | 1^(k+3) | 8+4k | continue |
| 2 1^k 00 | | 1^(k+1)2 | 9+4k | continue |
| 11 | F0=1LA only | 11 | 4 | continue |

Here and below 1 and 2 in V are **run lengths**, not tape symbols. The appended words reverse the prepended right-run tails of the local rules. The scan exits by the following operations. At exit the right mode is m=0 and its run list is a:reverse(V). The displayed operations on the unconsumed suffix U are exact.

| Prefix consumed | Condition | Append V | a | New suffix | Cost |
|---|---|---|---:|---|---:|
| 0 | | empty | 2 | U | 3 |
| g | g>=4 | 11 | 1 | (g-4):U | 4 |
| none | empty G | 11 | 1 | [] | 4 |
| 2 1^k | next gap t>=3 or absent | 1^(k+3) | 1 | decrement t by 3 | 8+4k |
| 2 1^k 0 | next gap t>=1 or absent | 1^(k+1)2 | 1 | decrement t by 1 | 9+4k |
| 1 | t=0 | — | — | **F1 query** | 3 |
| 1 | F0=0RB, t>=1 or absent | empty | 2 | increment t by 1 | 7 |
| 1 | F0=0RE, t>=1 or absent | 1 | 2 | decrement t by 1 | 5 |
| 1 | F0=1LB, t>=2 or absent | 1 | 2 | decrement t by 1 | 7 |
| 11 | F0=1LB, t=1 | empty | 2 | increment new first gap by 3 | 9 |
| 1 | F0=1LA, t>=2 or absent | 11 | 1 | decrement t by 2 | 4 |
| 1 | F0=1RA, t>=1 or absent | 1 | 1 | prepend 0 to suffix with t decremented | 4 |
| 1 | F0=0RA, t>=1 or absent | 1 | 1 | unchanged | 4 |

The continuation/exit table follows directly from the counted gap/run laws: for example the g=2, t=0, next=0 continuation prepends the right tail 2:1^(k+1) while retaining first run 2, so appends its reverse 1^(k+1)2. All costs exclude a future undefined instruction. At a halt query the total successful cost is the sum of scan costs including the last 3; add one if counting the halt step itself.

## Decode the rightward sweep without storing its tape

At m=0, with right list a:b:c:W, b=1 consumes a,b in one A0 macro, pushes gap a+1, and sets next first run c+1 (or [1] if c absent). Cost a+4. For b=2, two A0 macros consume the pair: first push a-1 and replace a,b by 1,1, then push 2 and proceed as in the b=1 case. Cost a+8+5 = a+13. In both cases the later runs are untouched. This proves by induction that the m=0 sweep always terminates at right [1], followed by the six-step canonical return to m=1,right [2,1]. If an even number of tail runs leaves one final a>=2, the terminal path first pushes a-2, then 2, and then returns, at total cost a+5+5+6 = a+16.

Let v=length(V)>=1. The left gaps pushed during that sweep appear in *reverse* order of the pushes, so read V from left to right:

* For even v, its first symbol c is the final farthest run (here c=1). Emit [2,c-1] at cost c+17, and consume that symbol. For odd v emit nothing and charge 6 (the last [1] return).
* While two symbols b,c remain before the final singleton, emit [c+2] if b=1 and [2,c] if b=2. Charge c+5 or c+14 respectively. These are precisely the reversed gap emissions of the pair with starting first run c+1.
* For the final singleton b, use the *actual* near first run a from the exit: emit [a+1] if b=1, [2,a-1] if b=2, costing a+4 or a+13.
* Append the unconsumed modified left suffix.

The resulting word is exactly the next C(G'). The scan and decoder together prove the blank-root equivalence, including exact successful primitive counts, by induction over returns. The new implementation [section.py](section.py) matched 1,000 full canonical returns (both endpoints and costs) per variant against an independent RLE implementation of the earlier counted recurrence. These diagnostics are not an all-time safety argument.

## Regular-language consequence and research direction

For a fixed finite alphabet of gaps, the above relation is a finite-state transducer. Guess the parity of v at the start; for even v emit [2,0] and start with no pending symbol; for odd v start with the pending symbol 1. Feed the continuation/exit emissions one at a time: an empty pending register stores b, a full register pairs b with c and emits [c+2] or [2,c], clearing the register. A scan exit must leave exactly one pending symbol, decoded with its known a. Reject the wrong parity guess. Copy the remaining suffix with the indicated first-gap change. The phases for parsing 2 1^k 2, 2 1^k 00, and exits need only finitely many states, because the run of ones streams its emissions. Alphabet overflow and F1 can be separate bad outcomes. Thus preimages and images of regular languages are effectively regular, and a finite regular inductive separator, if found, would be a genuine all-time decision. The 0RE/1LB pair can share a certificate if the gate t=1 is also excluded.

Naive bounded-window widening on either raw gap words or words with maximal 3-runs collapsed has generated spurious gate/overflow queries; exact finite backward preimages grow rapidly rather than stabilizing in the first 31 iterations for the strict 0RE/1LB shared target. These failures are abstraction failures, not evidence that any machine halts. Next exploit structural counter blocks or a more precise regular-language separator rather than repeatedly lengthening the finite primitive trace.

## Example uniform counter law

For all six variants, n>=0, g>=1 and arbitrary U,

C(3^n 2 0 g U) -> C(3^(n+1) 2 0 (g-1) U)

has exact cost 10n+35: n gap-3 left moves cost 4n; the g=2,t=0 exit costs 9; the decoder emits n+1 copies of 3 then [2,0] with cost 6+6(n+1)+14. Repeating g times gives C(3^(n+g) 2 00 U) at cost 10ng+5g(g-1)+35g. This illustrates why retaining symbolic run counts, rather than a fixed window, is useful for all-time proof attempts.
