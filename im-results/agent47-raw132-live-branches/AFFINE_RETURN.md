# Exact affine return-cylinder exploration (H081 literal 2)

This is a symbolic arithmetic experiment, not yet a Lean theorem or a complete H081 resolution. It supplements BALANCED_RENEWAL.md. Every successful leaf represents an infinite family, not a bounded set of sampled starting pairs.

Run `node affine_return.cjs 12` (or 16), use `--leaves` for the partition, and `--cell 24 64 129 192` for a transition trace. The cell [n0,ns,m0,ms] denotes n=n0+ns*x, m=m0+ms*y, for nonnegative integers x,y satisfying BalancedPair. BalancedPair implies n>=23, m>=21; m divisible by 3. Thus [23,1,21,3] covers the entire domain.

Each affine form is an exact BigInt triple [coefficient of x, coefficient of y, constant]. The positivity checker uses either nonnegative coefficients or a nonnegative linear combination of two of the constraints x>=0, y>=0, n+m>=100, 3n+9>=m, 13m+9>=3n plus a nonnegative constant. Determinants establish an exact integer certificate d*f=l*u+k*v+r with d>0 and l,k,r>=0. A zero check proves both signs. Strict positivity means f-1>=0. Uncertain signs are not guessed. Parity is determined only when both variable coefficients are even; otherwise split the relevant parameter into its two parity classes and restart the exact trace in each child cell. The split is exhaustive and disjoint.

The left stack is run-length encoded in affine multiplicities, with the right stack an explicit list of affine run lengths. Empty left means implicit zero padding. Reset, transfer, even sweep, odd-inner sweep and odd-end sweep are the existing section transition formulas; consecutive reset pairs consuming 2q ones use the exact paired-reset formula. Blank right gap zero is treated as reset; gap four is the extended reset rule. Any unsupported gap, uncertain run boundary, cone failure, or depth/operation cutoff is an unresolved leaf. A success is a positive sequence of these exact operations reaching a blank-left gap-one pair, with all BalancedPair constraints checked by the arithmetic certificate above. The known pump is separately recognized (no pump leaf was needed in these runs). No appeal to numerical extrapolation is made; formal translation of the trace to LiveAt proof terms remains future work.

## Exact partition results

Depth 12:
```json
{
  "maxDepth": 12,
  "nodes": 1167,
  "counts": {
    "return": 260,
    "split": 315,
    "boundary": 9
  },
  "weights": {
    "return": 3767,
    "split": 315,
    "boundary": 14
  },
  "denominator": 4096,
  "examples": {
    "return": {
      "cell": [
        23,
        4,
        21,
        3
      ],
      "depth": 2,
      "kind": "return",
      "op": 3,
      "renewals": 1,
      "maxR": 2,
      "R": [
        [
          "1",
          "3",
          "26"
        ],
        [
          "3",
          "0",
          "21"
        ]
      ]
    },
    "split": {
      "cell": [
        24,
        64,
        33,
        192
      ],
      "depth": 12,
      "kind": "split",
      "data": 0,
      "op": 21,
      "renewals": 1,
      "maxR": 3
    },
    "boundary": {
      "cell": [
        24,
        64,
        99,
        192
      ],
      "depth": 12,
      "kind": "boundary",
      "data": [
        "8",
        "0",
        "0"
      ],
      "op": 31,
      "renewals": 1,
      "maxR": 3
    }
  },
  "max": {
    "op": 107,
    "depth": 12,
    "renewals": 5,
    "R": 5
  }
}
```
Depth 16:
```json
{
  "maxDepth": 16,
  "nodes": 8947,
  "counts": {
    "return": 1854,
    "split": 2583,
    "boundary": 37
  },
  "weights": {
    "return": 62623,
    "split": 2583,
    "boundary": 330
  },
  "denominator": 65536,
  "examples": {
    "return": {
      "cell": [
        23,
        4,
        21,
        3
      ],
      "depth": 2,
      "kind": "return",
      "op": 3,
      "renewals": 1,
      "maxR": 2,
      "R": [
        [
          "1",
          "3",
          "26"
        ],
        [
          "3",
          "0",
          "21"
        ]
      ]
    },
    "split": {
      "cell": [
        24,
        256,
        33,
        768
      ],
      "depth": 16,
      "kind": "split",
      "data": 0,
      "op": 32,
      "renewals": 1,
      "maxR": 3
    },
    "boundary": {
      "cell": [
        40,
        64,
        147,
        768
      ],
      "depth": 14,
      "kind": "boundary",
      "data": [
        "2",
        "0",
        "0"
      ],
      "op": 30,
      "renewals": 2,
      "maxR": 4
    }
  },
  "max": {
    "op": 143,
    "depth": 16,
    "renewals": 7,
    "R": 6
  }
}
```

Weights refer to dyadic residue-cylinder measure (denominator 2^depth), not probability of halting or fraction of a specific orbit. No unresolved cylinder is claimed safe. The all-pairs closure remains open.

Example: n=24+64x, m=129+192y, subject to BalancedPair, returns to (134+52x+156y,39+12x+36y), via three renewals. This cylinder lies outside the previously accepted bottom-one odd-leading case. The symbolic path can be inspected with the command above. It is an exact arithmetic derivation pending Lean certification, not a replacement for the existing source closure.

Next: handle affine boundary branches by explicit parameter restrictions, and generate kernel-checked LiveAt compositions for previously unresolved cylinders. A finite residue partition is insufficient unless every residual leaf is closed, possibly by a new inductive argument.
