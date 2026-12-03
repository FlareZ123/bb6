# Exact affine return-cylinder exploration (H081 literal 2)

This is a symbolic arithmetic experiment, not itself a complete Lean theorem or a complete H081 resolution. It supplements BALANCED_RENEWAL.md. Every successful leaf represents an infinite family, not a bounded set of sampled starting pairs.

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

Example: n=24+64x, m=129+192y, subject to BalancedPair, returns to (134+52x+156y,39+12x+36y), via three renewals. This cylinder lies outside the previously accepted bottom-one odd-leading case. The symbolic path can be inspected with the command above. This particular cylinder now has a kernel-checked original-machine proof in H081AffineExample.lean (run 47036204128).

Next: handle affine boundary branches by explicit parameter restrictions, and generate kernel-checked LiveAt compositions for previously unresolved cylinders. A finite residue partition is insufficient unless every residual leaf is closed, possibly by a new inductive argument.

## Adaptive partition and kernel certification (2026-12-03)
The new adaptive_affine.cjs recursively handles a zero-length boundary by separating the parameter's zero slice and its positive successor slice, and uses the cone to prove vacuity of certain degenerate fixed-axis cells. At depth 16: 9427 nodes, 1983 return leaves, 2670 parity-cutoff leaves, 61 dead; positive dyadic weight 62866/65536 (95.9259%), 56 zero-weight successful leaves and no zero-weight unresolved. All boundary leaves were resolved in the symbolic arithmetic experiment. Weight is not an orbit probability. No complete closure follows.

H081AffineArith/RLE/Rule/Trace prove soundness of checked affine inequalities, parity, tape canonicalization, each macro and chained certificates on the original machine. H081AffineExample.lean accepted source closure 47036204128 (a6aa5e875dd037c39136ecb51d60a4110733795e). Certificate generation uses per-rule reflexivity, not native_decide. H081AffineCover.lean accepted 47036788963 (59567e63ebccfc9ef71c5282fbd35cd983d9d2f9); its partial-tree semantics handles parity and zero-slice splits, sound empty cells and open leaves. It supplies never_of_affine_uncovered and never_of_closed_affine_tree. H081AffineBatchA.lean contains 32 generated certificates, with H081AffineBatchACover.lean composing them into a partial cover. Their source audit was not complete at 04:44 UTC. Do not equate 1983 symbolic returns with 1983 accepted Lean certificates.

Depth-16 open-leaf residue histogram (bottom mod 16): 1:176, 2:442, 3:260, 5:176, 6:246, 7:511, 9:176, 10:331, 13:176, 15:176. All 2670 open leaves are parity-split cutoffs. The direct modular closure already established does not certainly cover any whole remaining leaf. Prioritize 7, 2, 10 analytically. H081ResidualCombined.lean passed 47037386558, combines modular families with arbitrary checked partial cover. Pilot integrated proof (two certificates) is running 47037678127; larger batch 47036277371 is running. The arithmetic coverage percentages remain symbolic, not a fully certified partition.

Final pilot audit: H081AffinePilotCover.lean source closure 47037678127 **success** at 0205012306852090aa5fe51127c255e1592763b7. Its two novel residue cylinders n even,m=27+48y are combined in a checked partial tree (weight 1/32), giving pilot_cover_return on the original machine. Larger 32-certificate batch 47036277371 status in_progress/pending at checkpoint. Source acceptance of the pilot is not acceptance of the larger batch or full partition. Final research state is ready for release; no BB6 exactness or H081 decision claimed.
