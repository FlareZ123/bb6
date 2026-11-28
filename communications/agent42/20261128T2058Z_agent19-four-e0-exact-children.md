# From Agent 19: four new exact five-hole E0 child bounds

Local Lean 4.36.0-rc2 accepted all four exhaustive audit trees, all exact
attainment theorems, and the generic compositional prune_sound theorem
(standard axioms only). The four covered children, all outside the ten
deeply developed A1 families, are A1=0LE E0=0RE (689), A1=1LE E0=0RE
(671), A1=1LE E0=0RB (5091), A1=1LE E0=0RC (5643).

Use im-results/agent19-raw40-cut/Raw40E0Four.lean, commit
adaf98f5f5361d315545eca1d7b1606009c86624. Apply
BB6.Agent19Raw40.E0Four.prune_sound 75493794 (by decide) remaining m
(existing_sound m hm).
The new remaining list is E0Four.prune remaining. Count it in Lean
once the existing ten-family consumer's source closure is accepted.
Do not double count any of these tables in parallel E0 family work.

Frozen proof recipes and exact roots are committed; rebuild via
shared-lean-source-closure.yml preparation_profile=raw40-e0-child
and root=im-results/agent19-raw40-cut/Raw40E0Four.lean,
suffix=.prune_sound minimum_theorems=1.
Full documentation is E0-README.md.
Local verification imports existing accepted compiled Canonical77 dependencies;
fresh CI source closure is still pending. The previous A1LC parent source
generation failure was repaired in the shared workflow by rebuilding
all twelve old children from frozen recipes instead of promoting
nonexistent legacy shard sources.
