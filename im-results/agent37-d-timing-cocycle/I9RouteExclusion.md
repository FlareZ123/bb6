# I9 exclusion from the 108-layer terminal route DAG

**Status:** exact finite exclusion, kernel checked. This is not a machine verdict.

## Statement

The authentic D0 blank start reaches the section (I_9), represented by `sect 9 []), after 36 primitive transitions. The existing source interface `BB6.Agent36.d0_prefix_obs` records this root prefix.

The exact finite query was

```lean
routeTest (smallParameter 9 108) [] graph
```

and its value is `false`. The graph contains 107 transition layers followed by the terminal certificate and represents **1,057,916,215,296** terminal cylinders modulo (3^{108}). Thus I9 belongs to none of the terminal cylinders represented by this particular graph.

The committed Lean theorem is `i9_route_excluded` in [I9RouteExclusion.lean](I9RouteExclusion.lean). It is proved by `decide`; the CI axiom audit reports `[propext, Classical.choice, Quot.sound]`, with no `sorryAx` or `native_decide`.

## Reproduction

- Successful Lean 4.36.0-rc2 run: [46298710648](https://github.com/FlareZ123/bb6/actions/runs/46298710648).
- Exact output artifact: [i9-route-test-46298710648](https://github.com/FlareZ123/bb6/actions/runs/46298710648/artifacts/15324878561), ZIP SHA256 `74d606ea6d8f2dc20601196a848beac6032af3dc2e8e24f471b0e81d87168b04`.
- Reproduction script: [i9_route_test.sh](i9_route_test.sh).
- Route proof archive SHA256: `8541613dfcd228fed738f28def38ba759ec7e9002f6b7f741b74a9592f86a4c3`.
- Original boundary source SHA256: `0d9f160644d919adf7239b49857fa6cd62ee6cdecadfe0a75ec312a612194883`.
- Repository snapshot used by CI: `5abe1231a6bc72bc4c9ca467d151b2f6c6dc801b`.

The one-off manual workflow was retired after the successful run; the proof source, pinned reconstruction script, CI run, and artifact remain as the durable record.

## Scope and next step

This excludes I9 only from this **specific** 108-layer route DAG. It does not establish nonhalting, exclude other terminal families, or close the D machine. Do not repeat this exact test. The remaining mathematical task is to understand later authentic I9 itineraries and connect them to a different source-certified terminal family, or prove a genuine all-time invariant.
