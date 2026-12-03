# Two B4 cylinders: exact doubling block recurrence

For the two literal partial tables [8,16,11,4,17,13,11,18,2,22,13/5,25], the missing F1 transition is never queried. The exact symbolic derivation and original-source Lean candidate are [e2b4-block-cycle.cjs](e2b4-block-cycle.cjs) and [E2B4BlockCycle.lean](E2B4BlockCycle.lean). **Status: exact paper/computational symbolic proof, Lean source gate not yet accepted.** No parent Cover or global decrement yet.

## Block model
Use the original SweepPumping zipper, with the head included in L. All checkpoint states are A, R empty, L = 0111111 followed by the word below and a final 0. Put W_j=0 1^j, D_j=00 1^j, X=W_7, B=W_3 X, C=W_11 X, M=W_1 D_5 W_5 X. Define:

- S(p)=X^p W_5 X X
- T1(p)=X^p W_3 X X
- T2(p)=X^p W_1 D_7 X W_5
- T3(p)=X^p W_1 D_5 X W_1 D_1 D_7
- G(p,k)=X^p M B^k C
- H(k)=W_5 X B^k C
- Q(p,k)=X^p B^k C.

The actual blank root reaches S(4) in 2116 ordinary transitions for both variants, with the explicit final zero intact. The following nine local identities hold for every natural p,k.

| Input | Output | Ordinary transitions |
|---|---|---:|
| S(p) | T1(p+1) | 48p+98 |
| T1(p) | T2(p) | 96p+172 |
| T2(p) | T3(p) | 96p+186 |
| T3(p+1) | G(p,0) | 96p+210 |
| G(p+1,k) | G(p,k+1) | 96p+190 |
| G(0,k) | H(k+1) | 139 |
| H(k) | Q(1,k+1) | 98 |
| Q(p+1,k+2) | Q(p+3,k+1) | 96p+394 |
| Q(p+1,1) | S(p+3) | 96p+496 |

The verifier uses exact symbolic bit-list expressions, not finite tests of p or k. Each primitive step is performed only with a known head bit (and a known right-head bit when moving right). Each pumped sweep is checked on one literal block with **opaque** untouched tails x and y, separately for both exact transition tables. Its arbitrary repetition follows by induction from the sweepL/sweepR theorem. The only other transformations are rotations `b (U b)^n = (b U)^n b` (induction on n). Equality of symbolic words is certified by an explicit sequence of these rotations; no sample-based equality test is used. The generator emits the actual sweep, rotation and primitive-run proof terms against the existing original-source semantics. It also checks the exact blank-root seed independently for both tables. Reproduce with `node e2b4-block-cycle.cjs` in this directory.

## All-time recurrence
Compose the first four rules to reach G(p,0). Apply rule 5 p times, decreasing the first index and increasing the second, to reach G(0,p). Rules 6 and 7 give Q(1,p+2). Apply rule 8 p+1 times to reach Q(2p+3,1). Rule 9 gives S(2p+5). Summing the exact costs yields

    S(p) -> S(2p+5) in 144p^2 + 1160p + 2177 ordinary moves.

Thus p_k=9*2^k-5 from the genuine seed; every cycle has positive cost and no hole query. This gives an all-time nonhalting proof at the level of the symbolic zipper identities, for all 50 completions of the two cylinders. The Lean candidate proves the positive-cost recurrence (not the summed polynomial) and transports it through zrun_sound to the original blank-root NeverHalts statement. Acceptance requires a successful exact-source compile and axiom audit; parent integration requires the literal receiving theorem. No conclusion about other residuals or BB(6) maximality is asserted.

## Reproducible local identity inventory

```json
[
  {
    "name": "r1",
    "alt": "false",
    "fromName": "S p",
    "toName": "T1 (p+1)",
    "fixed": 98,
    "mult": {
      "p": 48,
      "k": 0
    },
    "events": 49,
    "sweeps": [
      {
        "q": 3,
        "lp": "010011111",
        "rp": "",
        "I": "01111111",
        "O": "10101101",
        "t": 24,
        "dir": "L",
        "n": "p"
      },
      {
        "q": 0,
        "lp": "0",
        "rp": "10110110101101",
        "I": "10101101",
        "O": "11110111",
        "t": 24,
        "dir": "R",
        "n": "p"
      }
    ]
  },
  {
    "name": "r1",
    "alt": "true",
    "fromName": "S p",
    "toName": "T1 (p+1)",
    "fixed": 98,
    "mult": {
      "p": 48,
      "k": 0
    },
    "events": 49,
    "sweeps": [
      {
        "q": 3,
        "lp": "010011111",
        "rp": "",
        "I": "01111111",
        "O": "10101101",
        "t": 24,
        "dir": "L",
        "n": "p"
      },
      {
        "q": 0,
        "lp": "0",
        "rp": "10110110101101",
        "I": "10101101",
        "O": "11110111",
        "t": 24,
        "dir": "R",
        "n": "p"
      }
    ]
  },
  {
    "name": "r2",
    "alt": "false",
    "fromName": "T1 p",
    "toName": "T2 p",
    "fixed": 172,
    "mult": {
      "p": 96,
      "k": 0
    },
    "events": 33,
    "sweeps": [
      {
        "q": 3,
        "lp": "010011111",
        "rp": "",
        "I": "01111111",
        "O": "10101101",
        "t": 24,
        "dir": "L",
        "n": "p"
      },
      {
        "q": 0,
        "lp": "1",
        "rp": "101",
        "I": "10101101",
        "O": "11111101",
        "t": 22,
        "dir": "R",
        "n": "p"
      },
      {
        "q": 2,
        "lp": "01",
        "rp": "",
        "I": "11111101",
        "O": "10101101",
        "t": 26,
        "dir": "L",
        "n": "p"
      },
      {
        "q": 0,
        "lp": "0",
        "rp": "",
        "I": "10110110",
        "O": "11110111",
        "t": 24,
        "dir": "R",
        "n": "p"
      }
    ]
  },
  {
    "name": "r2",
    "alt": "true",
    "fromName": "T1 p",
    "toName": "T2 p",
    "fixed": 172,
    "mult": {
      "p": 96,
      "k": 0
    },
    "events": 31,
    "sweeps": [
      {
        "q": 3,
        "lp": "010011111",
        "rp": "",
        "I": "01111111",
        "O": "10101101",
        "t": 24,
        "dir": "L",
        "n": "p"
      },
      {
        "q": 0,
        "lp": "1",
        "rp": "101",
        "I": "10101101",
        "O": "11111101",
        "t": 22,
        "dir": "R",
        "n": "p"
      },
      {
        "q": 3,
        "lp": "001",
        "rp": "",
        "I": "11111101",
        "O": "01011011",
        "t": 26,
        "dir": "L",
        "n": "p"
      },
      {
        "q": 0,
        "lp": "0",
        "rp": "",
        "I": "10110110",
        "O": "11110111",
        "t": 24,
        "dir": "R",
        "n": "p"
      }
    ]
  },
  {
    "name": "r3",
    "alt": "false",
    "fromName": "T2 p",
    "toName": "T3 p",
    "fixed": 186,
    "mult": {
      "p": 96,
      "k": 0
    },
    "events": 33,
    "sweeps": [
      {
        "q": 3,
        "lp": "010011111",
        "rp": "",
        "I": "01111111",
        "O": "10101101",
        "t": 24,
        "dir": "L",
        "n": "p"
      },
      {
        "q": 0,
        "lp": "1",
        "rp": "101",
        "I": "10101101",
        "O": "11111101",
        "t": 22,
        "dir": "R",
        "n": "p"
      },
      {
        "q": 2,
        "lp": "01",
        "rp": "",
        "I": "11111101",
        "O": "10101101",
        "t": 26,
        "dir": "L",
        "n": "p"
      },
      {
        "q": 0,
        "lp": "0",
        "rp": "",
        "I": "10110110",
        "O": "11110111",
        "t": 24,
        "dir": "R",
        "n": "p"
      }
    ]
  },
  {
    "name": "r3",
    "alt": "true",
    "fromName": "T2 p",
    "toName": "T3 p",
    "fixed": 186,
    "mult": {
      "p": 96,
      "k": 0
    },
    "events": 31,
    "sweeps": [
      {
        "q": 3,
        "lp": "010011111",
        "rp": "",
        "I": "01111111",
        "O": "10101101",
        "t": 24,
        "dir": "L",
        "n": "p"
      },
      {
        "q": 0,
        "lp": "1",
        "rp": "101",
        "I": "10101101",
        "O": "11111101",
        "t": 22,
        "dir": "R",
        "n": "p"
      },
      {
        "q": 3,
        "lp": "001",
        "rp": "",
        "I": "11111101",
        "O": "01011011",
        "t": 26,
        "dir": "L",
        "n": "p"
      },
      {
        "q": 0,
        "lp": "0",
        "rp": "",
        "I": "10110110",
        "O": "11110111",
        "t": 24,
        "dir": "R",
        "n": "p"
      }
    ]
  },
  {
    "name": "r4",
    "alt": "false",
    "fromName": "T3 (p+1)",
    "toName": "G p 0",
    "fixed": 210,
    "mult": {
      "p": 96,
      "k": 0
    },
    "events": 41,
    "sweeps": [
      {
        "q": 3,
        "lp": "010011111",
        "rp": "",
        "I": "01111111",
        "O": "10101101",
        "t": 24,
        "dir": "L",
        "n": "p"
      },
      {
        "q": 0,
        "lp": "1",
        "rp": "101",
        "I": "10101101",
        "O": "11111101",
        "t": 22,
        "dir": "R",
        "n": "p"
      },
      {
        "q": 2,
        "lp": "01",
        "rp": "",
        "I": "11111101",
        "O": "10101101",
        "t": 26,
        "dir": "L",
        "n": "p"
      },
      {
        "q": 0,
        "lp": "0",
        "rp": "",
        "I": "10110110",
        "O": "11110111",
        "t": 24,
        "dir": "R",
        "n": "p"
      }
    ]
  },
  {
    "name": "r4",
    "alt": "true",
    "fromName": "T3 (p+1)",
    "toName": "G p 0",
    "fixed": 210,
    "mult": {
      "p": 96,
      "k": 0
    },
    "events": 39,
    "sweeps": [
      {
        "q": 3,
        "lp": "010011111",
        "rp": "",
        "I": "01111111",
        "O": "10101101",
        "t": 24,
        "dir": "L",
        "n": "p"
      },
      {
        "q": 0,
        "lp": "1",
        "rp": "101",
        "I": "10101101",
        "O": "11111101",
        "t": 22,
        "dir": "R",
        "n": "p"
      },
      {
        "q": 3,
        "lp": "001",
        "rp": "",
        "I": "11111101",
        "O": "01011011",
        "t": 26,
        "dir": "L",
        "n": "p"
      },
      {
        "q": 0,
        "lp": "0",
        "rp": "",
        "I": "10110110",
        "O": "11110111",
        "t": 24,
        "dir": "R",
        "n": "p"
      }
    ]
  },
  {
    "name": "r5",
    "alt": "false",
    "fromName": "G (p+1) k",
    "toName": "G p (k+1)",
    "fixed": 190,
    "mult": {
      "p": 96,
      "k": 0
    },
    "events": 109,
    "sweeps": [
      {
        "q": 3,
        "lp": "010011111",
        "rp": "",
        "I": "01111111",
        "O": "10101101",
        "t": 24,
        "dir": "L",
        "n": "p"
      },
      {
        "q": 0,
        "lp": "1",
        "rp": "101",
        "I": "10101101",
        "O": "11111101",
        "t": 22,
        "dir": "R",
        "n": "p"
      },
      {
        "q": 2,
        "lp": "01",
        "rp": "",
        "I": "11111101",
        "O": "10101101",
        "t": 26,
        "dir": "L",
        "n": "p"
      },
      {
        "q": 0,
        "lp": "0",
        "rp": "",
        "I": "10110110",
        "O": "11110111",
        "t": 24,
        "dir": "R",
        "n": "p"
      }
    ]
  },
  {
    "name": "r5",
    "alt": "true",
    "fromName": "G (p+1) k",
    "toName": "G p (k+1)",
    "fixed": 190,
    "mult": {
      "p": 96,
      "k": 0
    },
    "events": 107,
    "sweeps": [
      {
        "q": 3,
        "lp": "010011111",
        "rp": "",
        "I": "01111111",
        "O": "10101101",
        "t": 24,
        "dir": "L",
        "n": "p"
      },
      {
        "q": 0,
        "lp": "1",
        "rp": "101",
        "I": "10101101",
        "O": "11111101",
        "t": 22,
        "dir": "R",
        "n": "p"
      },
      {
        "q": 3,
        "lp": "001",
        "rp": "",
        "I": "11111101",
        "O": "01011011",
        "t": 26,
        "dir": "L",
        "n": "p"
      },
      {
        "q": 0,
        "lp": "0",
        "rp": "",
        "I": "10110110",
        "O": "11110111",
        "t": 24,
        "dir": "R",
        "n": "p"
      }
    ]
  },
  {
    "name": "r6",
    "alt": "false",
    "fromName": "G 0 k",
    "toName": "H (k+1)",
    "fixed": 139,
    "mult": {
      "p": 0,
      "k": 0
    },
    "events": 69,
    "sweeps": []
  },
  {
    "name": "r6",
    "alt": "true",
    "fromName": "G 0 k",
    "toName": "H (k+1)",
    "fixed": 139,
    "mult": {
      "p": 0,
      "k": 0
    },
    "events": 69,
    "sweeps": []
  },
  {
    "name": "r7",
    "alt": "false",
    "fromName": "H k",
    "toName": "Q 1 (k+1)",
    "fixed": 98,
    "mult": {
      "p": 0,
      "k": 0
    },
    "events": 69,
    "sweeps": []
  },
  {
    "name": "r7",
    "alt": "true",
    "fromName": "H k",
    "toName": "Q 1 (k+1)",
    "fixed": 98,
    "mult": {
      "p": 0,
      "k": 0
    },
    "events": 69,
    "sweeps": []
  },
  {
    "name": "r8",
    "alt": "false",
    "fromName": "Q (p+1) (k+2)",
    "toName": "Q (p+3) (k+1)",
    "fixed": 394,
    "mult": {
      "p": 96,
      "k": 0
    },
    "events": 197,
    "sweeps": [
      {
        "q": 3,
        "lp": "010011111",
        "rp": "",
        "I": "01111111",
        "O": "10101101",
        "t": 24,
        "dir": "L",
        "n": "p"
      },
      {
        "q": 2,
        "lp": "0100",
        "rp": "101110110101101",
        "I": "10101101",
        "O": "11111110",
        "t": 22,
        "dir": "R",
        "n": "p"
      },
      {
        "q": 2,
        "lp": "01111111011111110",
        "rp": "",
        "I": "11111110",
        "O": "10101101",
        "t": 26,
        "dir": "L",
        "n": "p"
      },
      {
        "q": 4,
        "lp": "10100",
        "rp": "01011011010110110101101",
        "I": "10101101",
        "O": "11111110",
        "t": 24,
        "dir": "R",
        "n": "p"
      }
    ]
  },
  {
    "name": "r8",
    "alt": "true",
    "fromName": "Q (p+1) (k+2)",
    "toName": "Q (p+3) (k+1)",
    "fixed": 394,
    "mult": {
      "p": 96,
      "k": 0
    },
    "events": 197,
    "sweeps": [
      {
        "q": 3,
        "lp": "010011111",
        "rp": "",
        "I": "01111111",
        "O": "10101101",
        "t": 24,
        "dir": "L",
        "n": "p"
      },
      {
        "q": 3,
        "lp": "00100",
        "rp": "01110110101101",
        "I": "10101101",
        "O": "11111110",
        "t": 22,
        "dir": "R",
        "n": "p"
      },
      {
        "q": 3,
        "lp": "001111111011111110",
        "rp": "",
        "I": "11111110",
        "O": "01011011",
        "t": 26,
        "dir": "L",
        "n": "p"
      },
      {
        "q": 4,
        "lp": "10100",
        "rp": "010110110101101101011011",
        "I": "01011011",
        "O": "11111110",
        "t": 24,
        "dir": "R",
        "n": "p"
      }
    ]
  },
  {
    "name": "r9",
    "alt": "false",
    "fromName": "Q (p+1) 1",
    "toName": "S (p+3)",
    "fixed": 496,
    "mult": {
      "p": 96,
      "k": 0
    },
    "events": 90,
    "sweeps": [
      {
        "q": 3,
        "lp": "010011111",
        "rp": "",
        "I": "01111111",
        "O": "10101101",
        "t": 24,
        "dir": "L",
        "n": "p"
      },
      {
        "q": 2,
        "lp": "0100",
        "rp": "101110110101101",
        "I": "10101101",
        "O": "11111110",
        "t": 22,
        "dir": "R",
        "n": "p"
      },
      {
        "q": 2,
        "lp": "01111111011111110",
        "rp": "",
        "I": "11111110",
        "O": "10101101",
        "t": 26,
        "dir": "L",
        "n": "p"
      },
      {
        "q": 4,
        "lp": "10100",
        "rp": "01011011010110110101101",
        "I": "10101101",
        "O": "11111110",
        "t": 24,
        "dir": "R",
        "n": "p"
      }
    ]
  },
  {
    "name": "r9",
    "alt": "true",
    "fromName": "Q (p+1) 1",
    "toName": "S (p+3)",
    "fixed": 496,
    "mult": {
      "p": 96,
      "k": 0
    },
    "events": 90,
    "sweeps": [
      {
        "q": 3,
        "lp": "010011111",
        "rp": "",
        "I": "01111111",
        "O": "10101101",
        "t": 24,
        "dir": "L",
        "n": "p"
      },
      {
        "q": 3,
        "lp": "00100",
        "rp": "01110110101101",
        "I": "10101101",
        "O": "11111110",
        "t": 22,
        "dir": "R",
        "n": "p"
      },
      {
        "q": 3,
        "lp": "001111111011111110",
        "rp": "",
        "I": "11111110",
        "O": "01011011",
        "t": 26,
        "dir": "L",
        "n": "p"
      },
      {
        "q": 4,
        "lp": "10100",
        "rp": "010110110101101101011011",
        "I": "01011011",
        "O": "11111110",
        "t": 24,
        "dir": "R",
        "n": "p"
      }
    ]
  }
]
```
