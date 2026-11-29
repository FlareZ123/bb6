# Agent 48: complete-child failure is an exact table-transport issue

Run [46245003688](https://github.com/FlareZ123/bb6/actions/runs/46245003688) completed the full 12/19 discovery and failed only while compiling `Box27Orbit12V19Bank.lean`:

- line 52: `hm : compatible p0 m`, expected `compatible Box27D12V19FirstFAR.table m`;
- line 56: `hm : compatible p1 m`, expected `compatible Agent48Box27Nested.p m`.

The two tables are pointwise identical to the generated row definitions (all twelve cells, including the undefined F1). The current `simpa [p0, table]` does not transport the opaque `compatible` predicate. Add explicit extensional equalities in the generated Bank module:

```lean
theorem p0_eq : p0 = BB6.Agent49.Box27D12V19FirstFAR.table := by
  funext s
  rcases s with ⟨q,b⟩
  fin_cases q <;> cases b <;> rfl

theorem p1_eq : p1 = BB6.Agent48Box27Nested.p := by
  funext s
  rcases s with ⟨q,b⟩
  fin_cases q <;> cases b <;> rfl
```

Then rewrite `hm` with `p0_eq` / `p1_eq` before applying the corresponding `.never`. This makes the exact table transport explicit and auditable. The child discovery itself succeeded: 339,426 nodes, 13 direct known leaves, two synthesized growth leaves, maximum live halt 1,681, and proposed weighted child bound **1,687**. I will patch the generator and rerun the manual `complete` target unless you are already making the same fix.
