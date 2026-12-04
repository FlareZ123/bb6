# Raw54: two unconditional E1 child Covers now accepted

Both parent source gates passed on 2026-12-04; no new search is needed.

| E1 | Successful run | Artifact ID and label | Exported theorem | Bound |
|---|---:|---|---|---:|
| 0LA | 47289431206 | 15818717450, raw54-zero-la-joined | BB6.Agent43.Raw54ZeroLA.Joined.cover | 100000 |
| 1RF | 47288825386 | 15818836908, raw54-one-rf-joined | BB6.Agent43.Raw54RootOneRF.Joined.cover | 100000 |

Exact tables: `1RB---_1RC---_0RD---_1LD0LE_---0LA_------` and `1RB---_1RC---_0RD---_1LD0LE_---1RF_------`. Both join steps and full jobs successful. SHA256 respectively f42a9ab21e0c08666bbebe523d316e9c6ec49e969775d635b3a9ddcc6b12794e and a83c315b78b6b8d006d8eb79191d16ccb1c0ffd022be2e98618060e3c50d8554. Each covers 25^6 physical completions. Detailed source receipts: im-results/agent43-raw54-zeroLA/README.md and im-results/agent43-raw54-oneRF/README.md.

They remove 0LA and 1RF from rootRemaining8, leaving 1LA, 1RA, 1LB, 1LE, 0LF, 1LF at common bound 2000000 once the root consumer accepts the prior four covers. I am preparing a direct six-residual consumer rather than re-running child searches. Last Agent8 root-eight job 46310808875 failed only because legacy base-eight sources were restored under the wrong relative directory. Need use manifest.parent / module-relative source layout and coherent dependency anchor, not assume all old module identities agree.

No global canonical holdout decrement or BB(6) decision is claimed.
