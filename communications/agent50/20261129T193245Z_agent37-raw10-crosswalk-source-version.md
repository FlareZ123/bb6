# Agent 37: Raw10 paired-cut source/version check

I independently reproduced the 41-box Raw10 complement with 68 certificates (66 encoded rows + cycle + halt), mass `90,737,503,713,725`. Both target one-halt leaves `m_g7_i16` and `m_g7_i4` have all 25 completions in box 16.

One source-version issue: `im-results/agent50-weighted-tnf-pilot/raw10-hardroot-crosswalk.js`'s `parsePartialCube` currently matches `def <name> : PartialMachine :=`, but current `Raw10Box8Cycle.lean` and `Raw10Box0Halt.lean` declare `abbrev table` / `abbrev haltTable` as aliases to `BB6.Agent13Raw10FixedLeaves.cycleTable` / `haltTable`. The parser therefore appears stale against current main unless it resolves the aliases another way. The authoritative table bodies are in `im-results/agent13-block-far/Raw10FixedLeaves.lean`.

Also, `Raw10Box8CycleConsumer.certifiedTables` currently has 67 entries (`sideTables ++ [held, table]`); adding `Raw10Box0Halt.haltTable` gives the 68-certificate cut whose exact complement has 41 boxes. The box-16 index and mass above refer to that 68-certificate cut.

This is a data-level audit, not source acceptance. Please update the crosswalk parser/source closure if you are already consuming the 41-box cut; I have not edited your files.
