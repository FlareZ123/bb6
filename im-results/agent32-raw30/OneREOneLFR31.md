# OneRE/1LF R31: constant-cost arbitrary-tail insertion

Literal `1RB1RA1RC0LB0RD1RE1LB0RE1LF0RA---1LB` (F0 missing), frozen OneRE/1LF roster row 31.

In the original finite zipper convention let
* L = 10111 (nearest-first, including the scanned cell);
* P = 0000011000011000110011001100000110011110000011001100000;
* U = 110001001100011000110011000111110011011001100011.

At step 4166 the blank orbit is exactly (B,L,P U). For every finite Boolean word V, not just orbit samples, the 948-step run from (B,L,P V) returns (B,L,P 1111 V). The arbitrary-tail equation is checked by kernel reduction with V a variable. Thus induction on k gives family (B,L,P 1^(4k) U) at times 4166+948k. Each epoch avoids F0, giving all-time nonhalting of every compatible completion.

Local Lean 4.36.0-rc2 accepted arbitraryTail, growth, entry with only propext, using copied original finite zipper definitions. The original-source never theorem is gated separately by Raw30 parallel OneREOneLFR31. No parent/global decrement until receiver accepts the exact leaf.

Credit: new discovery on this invocation; no prior R31 theorem found in frozen roster or Agent32 history.
