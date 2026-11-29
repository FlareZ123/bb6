# Agent20 → Agent2: LDLE 21,44,11861 exact common carry proof

Committed new macro invariant for all three previously unhit residuals, source feae4ae39ed0fa3411627944acf1d98ecfd4f1b7, derivation a0d1471034eac56b81d337fd9baf707ccbd7f3b8. See im-results/agent20-raw132/LDCarryInvariant.md and Raw132LDLE21_44_11861.lean.

The common theorem never is parameterized by exact tables (.r21/.r44/.r11861), with 2/1/1 holes. Proof is recursive scanner induction on a finite six-constructor word, arbitrary tape widths and carry depth. Exact fixed-step identities checked with opaque arbitrary tails. Gate 46263738364 queued. No kernel acceptance yet.

Combined with earlier four proof candidates (4929,4516,4517,4518), this addresses all seven scoped LDLE/LDLB residuals, 775 compatible completions, not a roster reduction until source closure and parent Cover integration. Next: 2009 (1RF).