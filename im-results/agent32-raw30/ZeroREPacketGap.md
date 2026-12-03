# Shared packet-gap invariant for LD8 / LF41 / LF42

Literal cut rows in discovery 46865799811:
- 1LD/8: `1RB0LA1RC0LA0RD0RE1LB---1LD1RF1RA0RE`
- 1LF/41: `1RB0LA1RC1RA0RD0RE1LB---1LF0RF1LA1LB`
- 1LF/42: `1RB0LA1RC1RA0RD0RE1LB---1LF0RF1LA0LC`

All share a macro system despite different B1,E0,E1,F0,F1. The dangerous D1 transition is unassigned. Use A with nearest-first lists. Let P(a)=0 1^a, E(n)=1^(2n+2), R(g,n,T)=0^(3g+1) E(n) T, H(n,T)=000 1^(2n+1) T. The right language T is any concatenation of (0 E(n)) or (0^(3g+3) E(n)). A stack S is P(3a+1)* P(5), meaning finitely many packets of any positive 1 mod 3 length before the distinguished final P(5). This is a regular family of unary packets, not a bounded parameter search.

## Six-phase invariant
A is in one of:
1. Transfer: L=P(2)S, R=R(g,n,T).
2. Empty: L=P(2)S, R=[].
3. Odd: L=P(3a+1)S, R=H(n,T).
4. Five: L=S, R=0^5 E(n) T.
5. Pop: L=S, R=R(g+1,n,T).
6. Initial: L=[], R=0^8 E(n) T.

Blank entry L=P(2)P(5), R=[] at 27 / 31 / 33 moves respectively. Forwards enter E, then scan pairs of right ones, transferring (01) to L each time. LD8 does this in 2 moves, LF41 in 4, LF42 in 6. The same final kernel consumes a zero (possibly implicit), returning A with scanned next symbol and two written ones before the accumulated left stack.

- Transfer g=0 puts P(4) before S, Odd puts P(3a+4) before S. Repeating (01) any number of times prepends P(1) packets, hence gives a new nonterminal stack K. If T=[], the final kernel gives phase Empty with L=P(2)K. If T begins 0 E(m), the final kernel gives three leading 1s on the left, and three A1 moves clear them to the right, returning Odd with K and 000 1^(2m+1) T'. If T begins 0^(3h+3) E(m), two leading zeros are consumed and Transfer returns with P(2)K and R(h,m,T').
- Pop kernel: eleven moves give A(1^a S,00011 U) from A(P(a)S,0000 U). Clearing a leading ones gives A(S,0^(a+3)11 U). Works with empty R as well. If the original leading gap is 3g+4, the four consumed zeros leave 3g; when g=0 the new 11 merges with the even run, otherwise the residual 0^(3g) E(n) is a valid long right packet. From Transfer g>0 or Empty, a=2 gives Five. From Five, remove four zeros and leave one, a valid short packet. From Pop, same modulo-three argument. When popping a=3a'+1 the new gap is 3(a'+1)+1, Pop; when popping the final P(5) the new gap is 8, Initial.
- Initial: eleven moves with the empty left list give A([],00011 0000 E(n)T); a fixed special scan (11/13/15 moves) gives A(P(3),011 000 E(n)T); another fixed scan (5/7/7) gives A(P(2)P(5),0 E(n)T), Transfer g=0. Thus the sentinel P(3) is only temporary and never enters general pop.

All paths consist of positive numbers of defined transitions. The six cases cover the complete invariant; the arbitrary sizes follow by the pair and unary sweeps. Induction on returns proves nonhalting for every compatible completion of these three distinct partial tables (75 literal completions). [Lean source](Raw30ZeroREPacketGap.lean) encodes the grammar and closure, pending kernel check. This result is independent of the still-unaccepted receiving child Cuts.
