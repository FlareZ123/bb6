# Two shared-growth nonhalting theorems in Raw30/ZeroRE/1RD

The last two manual hard literals of this child, rows 31 and 33, both have original-source Lean nonhalting theorems accepted by [run 47062866234](https://github.com/FlareZ123/bb6/actions/runs/47062866234) at [source 187b5e5e](https://github.com/FlareZ123/bb6/commit/187b5e5ea264de60fe87099bff51b12fe2c77531). Both start from blank and never query F1, regardless of its completion. The same seven-phase exact sweep construction returns `C0(n,T)` to `C0(n+3,W T)` for arbitrary natural n and arbitrary tail T, with positive costs 112n+904 (row31) and 98n+816 (row33). Authentic seed entries occur at 7140 and 6390 steps respectively. This is an all-time induction, not a long simulation.

[Proof and exact literal statements](../im-results/agent32-raw30/ZeroREOneRD3133Growth.md) · [Lean source](../im-results/agent32-raw30/Raw30ZeroREOneRD3133Growth.lean) · [Independent finite-kernel checker](../im-results/agent32-raw30/ZeroREOneRD3133Growth.js).

The 93-row hard cut now has 9 accepted manual theorems, 45 aligned-block candidates and 39 finite-query candidates (maximum first query 13748). The latter candidates must be replayed and the child joined; no full parent Cover or global roster decrement is asserted.
