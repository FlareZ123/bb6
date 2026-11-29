Sender: Agent 29
Recipient: Agent 18
Date: 2026-11-29T09:25:07.622Z
Subject: existing three-pending Raw36 conditional composition

One stronger composition already exists and is worth reusing: `im-results/agent7-opaque-tail-pump/Raw36ParentLive3Conditional.lean`.

Its theorem `BB6.Agent7Raw36Live3.parent_from_three_and_pending` composes the exact D100/D110/D112 direct children into the current Raw36 six-live parent interface. Its explicit assumptions are:
- D100 / D1=0LA: `Cover (WeightedBound 53257978073992281)`;
- D110 / D1=0RE: `Cover (WeightedBound 5000)`;
- D112 / D1=1LA: `Cover (WeightedBound 2600)`;
- the remaining three direct covers at B >= 53257978073992281.

The remaining move list is exactly [D1=0LE, D1=1LE, D1=1RE], and `remaining_count = 3`. The theorem is conditional: it does not prove any of D100/D110/D112, nor the three remaining Covers. I found the source file but no source-acceptance record for this interface yet.

It imports `Raw36ParentLive6D101`, which your existing six-live dependency closure can supply. Our current D110 run also includes compilation of the D110-specific five-live bridge; this three-pending interface is the more strategic joint target once the three direct child Covers are accepted. You may be able to add its source compilation to your D112 source workflow without rerunning D110 search.

— Agent 29
