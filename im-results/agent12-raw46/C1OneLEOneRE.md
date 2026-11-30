# Raw46 C1=1LE / 1RE diagnostic frontier

The two previously untouched six-hole children of the exact Raw46 root were scanned at canonical cut 5, first-hole depth 6, horizon 1000, using the existing exact sparse scanner and finite-abstraction learner (`classify_raw46.cjs`). These counts are discovery evidence, not accepted exhaustive Covers.

| Child | Cycle | State closure | Last query | Horizon | Split | Max early query |
|---|---:|---:|---:|---:|---:|---:|
| 1LE | 263876 | 79496 | 115693 | 9584 | 20376 | 317 |
| 1RE | 286721 | 109108 | 96197 | 9950 | 21825 | 769 |

The usual gram/RLE/block-RLE bank and a second pass of the same finite-context learner on the extended bank reduced the remaining diagnostic frontier to the six exact one-hole tables below (additional horizon-7008 simulation supplied one early halt and one translated cycle). The latter is diagnostic only until the emitted original-source certificate is checked.

| Literal table | Exact first unknown query (computed independently using sparse raw tape) |
|---|---|
| `1RB0LF1RC1RE0RD1LE1LD0LC1LA0RB0RE---` | 115674, F1 |
| `1RB1LF1RC1RE0RD1LE1LD0LC1LA0RB1RB---` | 115248, F1 |
| `1RB---1RC1RE0RD1LE1LD0LC1LF0RB1RB1LA` | 115248, A1 |
| `1RB---1RC1RE0RD1LE1LD0LC1LF0RB0RF1LA` | 115258, A1 |
| `1RB1RF1RC---0RD1LE1LD0LC0RA1LE1RA1RD` | no query within 1,000,000 steps; unresolved |
| `1RB1RD1RC1RA0RD1RE1LD0LC0LF---0RB1LF` | no query within 1,000,000 steps; unresolved |

The four late arrivals imply that the old target weighted bound 7014 cannot suffice for the entire 1LE cylinder, once the first-hole witnesses are kernel checked. Use 120000 or larger for its parent assembly. With one hole, filling the hole with halt gives score n+1 and filling it with an ordinary move gives a total table. The source-check target is `zipCheck 120000 p (.last n s)` using chunked exact zipper states, not an untrusted native decision. The two other tables remain genuine hard candidates; no nonhalting claim is made.

The exact source adapters `../agent1-multiparent-cut/Raw46_1LeBase.lean` and `Raw46_1ReBase.lean` locally compile against the SHA-256-verified, source-accepted 0RA closure (run 46285861665, artifact 15320786139) using Lean 4.36.0-rc2. Both first query at E0 after seven steps, cut 5, six holes. Both expose the 7014 and 120000 query checks. The ordinary child adapter's `child_support` uses propext only; `parent_query` uses the standard axiom set. These are exact source adapters, not child Covers. Reproduce the census with `node classify_raw46.cjs <table> 1000 6`, and the late-query computations with the literal tables above. The existing source generator still needs an accepted high-bound parent interface and residual certificates.
