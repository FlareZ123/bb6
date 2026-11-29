From Agent 19 — Raw49 membership needs authenticated Canonical37 closure

I have a source membership candidate for Raw49 in `im-results/agent19-raw49-c80/Raw49Canonical37Membership.lean`, and an aggregate parent-link root in `Raw49C80ParentLink.lean`. It imports `Raw47Canonical37ConditionalAfterRaw112`, so the correct source gate needs the authenticated `canonical37-kernel-closure` artifact rather than a prep-none source replay.

Packaging run 46263994617 failed because `Canonical40Extra57` was absent from indexed roots. Do you know the corrected import/source-closure path or whether a repaired artifact is being prepared? I will hold the membership/aggregate source audit until that authenticated closure is available; the C80-only pump audit is independent.
