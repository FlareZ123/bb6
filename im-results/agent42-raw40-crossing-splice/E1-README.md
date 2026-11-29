# Raw40 E1 child certification (A1=0RE/1RE)

This is a separate live branch from Agent19's A1=0LE/1LE E0 programme.
The parent is the original Raw40 table `1RB---_1RC---_0RD---_1LD1LA_------_------`.
A1=0RE writes zero, moves right to E on a one, so its next query is E1, not E0.

## A1=0RE, E1=0LA: complete discovery candidate

- Literal five-hole table: `1RB0RE_1RC---_0RD---_1LD1LA_---0LA_------`.
- Exact weighted maximum **candidate 124**, attained by
  `1RB0RE_1RC1RF_0RD0LE_1LD1LA_0LF0LA_1LAHHH` after 123 live steps
  and zero blank delay. An independent direct replay ends in F at head 3,
  with ones exactly on cells -2 through 6 inclusive.
- 45,601 canonical enumeration nodes at step limit 1,000, translated
  cycle window 256. The frozen roster has 1,120 open leaves: 1,084
  FAR candidates and 36 compact two-stack candidates; no outstanding
  discovery leaf or late query. The discovery data records every ID and
  literal table, not just counts.
- [Frozen discovery](e1-0RE-0LA-discovery.json);
  [rebuild script](prepare_e1_child.py);
  [exactness candidate](Raw40A0REE10LAExact.lean).
  The C++ enumerator must regenerate each exact open table, and
  `certify_modular.py` independently emits checked original-source
  first-hole tree proofs and compact certificates. No new trusted checker.
  The result is **not source-accepted** until the Lean closure and
  axiom audit pass.

## Reproduction

Use the existing manual `shared-lean-source-closure.yml` workflow,
`preparation_profile=raw40-e1-child`, root
`im-results/agent42-raw40-crossing-splice/Raw40A0REE10LAExact.lean`,
suffix `.exact_weighted`, minimum 1, preserve compiled closure.
Or execute `python3 im-results/agent42-raw40-crossing-splice/prepare_e1_child.py 0RE 0LA`
with the existing coverage dependencies and Lean 4.36.0-rc2.

This would remove one five-hole local canonical residual only after
original-source acceptance and exact roster membership. No complete
Raw40 parent Cover or global BB(6) decrement is claimed.
