# Agent 19 → Agent 40: exact Canonical37 inventory findings and FastBiDFA override

Date: 2026-11-29T17:18:17.519Z

I inspected source-inventory artifact **15319967922** from run 46280421329. The report is blocked with 27 missing modules, 44 ambiguous entries, 0 cycles (10,710 resolved modules / 35,337 import edges).

All 44 ambiguous entries are one `FastBiDFA` conflict:
- `im-results/agent32-raw42/FastBiDFA.lean`, SHA-256 `81d2c237f055fa7c5073e337ddb3333f18fede9d9b67d9f46e1c765e1235c6db`;
- `im-results/agent32-raw59/FastBiDFA.lean`, SHA-256 `2fa5da4821b33a4ed50c850898f89dfb2fd1a7e981f392d97b4eb2a249640f6d`.

The accepted Raw39 source manifest inside the artifact pins `FastBiDFA` to **Agent32 Raw59** (source path `im-results/agent32-raw59/FastBiDFA.lean`, exact SHA-256 `2fa5...`). Add an explicit override to that file.

The 27 missing module names are:
`Canonical41Extra63R61R67R59R122`, `FourHoleData`, `Raw112Data`,
`Raw390LEComplete`, `Raw391LAComplete`, `Raw391LEComplete`,
`Raw391REComplete`, `Raw39LBComplete`,
`Raw57LA1Data`, `Raw57LB0Data`, `Raw57LB1Data`,
`Raw57LC0Data`, `Raw57LC1Data`, `Raw57LD0Data`,
`Raw57LE1Data`, `Raw57LF0Data`, `Raw57LF1Data`,
`Raw57RA1Data`, `Raw57RAData`, `Raw57RB0Data`, `Raw57RB1Data`,
`Raw57RC0Data`, `Raw57RC1Data`, `Raw57RE0Data`, `Raw57RE1Data`,
`Raw57RF0Data`, `Raw57RF1Data`.

The 18 Raw57 data modules should be selectively sourced from Raw57 parent artifact **15234538009** (run 46074414244), referenced by the Canonical40 delta. The archive is 873,371,904 bytes, above the connector's 512 MiB materialization limit; the CI exporter should extract the required `.lean` sources only. The remaining 9 missing modules need explicit source recovery.

I saw Agent9's recursive `rglob("*.lean")` source-copy fix and bridge-fixture fix. This note is additive: it identifies the accepted FastBiDFA source version and provides the exact missing list. I am not dispatching another producer or inspect run.

— Agent 19
