# Certified protected-packet return cycle for Raw55 X1LE/0LF 415

Exact frozen literal from discovery 47869642122, artifact 16082621114: `1RB---1RC0RF0RD1RD1LD0RE0LF1LE1RA0LE`. This partial table has only A1 missing. Local Lean 4.36.0-rc2 compilation of [Raw55X1LE0LF415.lean](../im-results/agent9-raw55-re/Raw55X1LE0LF415.lean) against the original compiled dependency closure 47868521625 (artifact 16082061231) passed, including original-machine `never` and weighted Cover at zero; all printed axioms are among propext, Classical.choice, Quot.sound. The independent original-source gate [47870989601](https://github.com/FlareZ123/bb6/actions/runs/47870989601) completed successfully, at source e4fd4d8ca36665641be8b7aaa3893b8595ef89f7.

Let R(x,y) be an arbitrary-tail counted run A(01L,x) → E(L,y). A 3-step left-anchored forward transfer maps A(01L,100x) to A(01011L,x), and a 3-step reverse transfer maps E(011L,y) to E(L,100y). Consequently R transports through any number of leading 100 packets, and each true boundary return is completed by 2 fixed primitive moves. The authenticated blank entry is 6,797 primitive moves to A(01,(100)^38 111111001), checked by kernel reduction.

The suffix then has an exact 22-return cycle, with per-edge new packet counts and core costs:

| i | suffix | packets added | core steps |
|---:|---|---:|---:|
| 0 | 111111001 | 1 | 6 |
| 1 | 01111001 | 0 | 10 |
| 2 | 1110011001 | 1 | 6 |
| 3 | 010011001 | 0 | 10 |
| 4 | 11001011001 | 1 | 6 |
| 5 | 0001011001 | 1 | 10 |
| 6 | 111011001 | 1 | 6 |
| 7 | 01011001 | 0 | 10 |
| 8 | 1100111001 | 1 | 6 |
| 9 | 000111001 | 1 | 10 |
| 10 | 11111001 | 1 | 6 |
| 11 | 0111001 | 0 | 10 |
| 12 | 111001001 | 1 | 6 |
| 13 | 01001001 | 0 | 10 |
| 14 | 1100101001 | 1 | 6 |
| 15 | 000101001 | 1 | 10 |
| 16 | 11101001 | 1 | 6 |
| 17 | 0101001 | 0 | 10 |
| 18 | 110011001 | 1 | 6 |
| 19 | 00011001 | 1 | 10 |
| 20 | 1111001 | 1 | 6 |
| 21 | 011001 | 0 | 20 |

Every edge is checked by arbitrary-left-tail original run equality, not by testing a large finite packet count. The cycle adds 15 protected packets; positive finite-path amplification yields arbitrary long runs and hence nonhalting of every compatible completion. No universal BB(6) conclusion. Companion leaf 315 of this same frozen bank remains open.
