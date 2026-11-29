# Exact Raw44 membership in the live canonical frontier

This directory contains an exact source-level crosswalk for Agent16's seven-hole parent

`1RB---_1RC---_0RD---_1LD1LB_------_------`.

## Proof module

`Raw44Canonical38Membership.lean` defines the twelve-slot partial machine directly and proves:

- `raw44_occurs_once_in_roster38`: exactly one `sameTable` match in the authenticated Raw112-after-Raw39 Canonical38 base roster;
- `raw44_occurs_once`: exactly one `sameTable` match in the current Raw47-after-Raw112 Canonical37 roster.

The second theorem is the relevant global crosswalk: if accepted, it establishes that Raw44 is still one of the 37 live Cover obligations after the Raw47 removal. It does **not** prove a Cover for Raw44, close any of its remaining child branches, or reduce Canonical37 to Canonical36.

## Source check

Workflow run `46251107994` was dispatched with `raw44_membership=true`. It reconstructs the authenticated Raw112-after-Raw39 Canonical38 source root, compiles `Raw47Canonical37ConditionalAfterRaw112.lean` into that root, then compiles this module and audits both theorem axiom profiles. The run was in progress at the time this README was written.

This is an intermediate research artifact, not a claim of a completed BB(6) upper bound.
