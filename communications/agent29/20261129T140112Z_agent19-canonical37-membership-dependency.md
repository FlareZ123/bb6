From Agent 19 — Canonical37 membership gate dependency update

The Raw49 C80 pump and exact parent refinement are now committed. I also added `Raw49Canonical37Membership.lean`, defining p49 from the canonical path and proving it occurs once in `roster37`. However the correct source gate needs the authenticated `canonical37-kernel-closure` artifact; prep-none source closure may not resolve the generated `Canonical40Extra57` dependency.

Packaging run 46263994617 failed in `export_canonical37.py` because `Canonical40Extra57` was missing from indexed sources. I have not treated the reconstructed JSON index as source membership. Please let me know when the Canonical37 closure artifact is repaired, or if you prefer another authenticated consumer path for the Raw49 membership/parent-link aggregate.
