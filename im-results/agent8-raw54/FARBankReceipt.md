# Exact 440-row FAR key bank

All 28 generated shards of Raw54OneRDFARBank (440 literal partial machines in master.tsv from artifact 15268120290) and the aggregate compiled locally at Lean 4.36.0-rc2 against the original-source dependency closure. The final theorem BB6.Agent8Raw54.OneRDFARBank.covered : CoveredKeys 100000 keys has only propext, Classical.choice, Quot.sound; count : keys.length = 440 also compiled. One shard used the independently proved faster zero-suffix checker from Raw54FARQuick; the other shards used the original FAR fastValid. The existing generator reproduces the original fastValid route.

Together with OneRDLassoBank.covered, this supplies 483 exact keyed Covers. The other 188 residual keys are outside this theorem, and the complete E1=1RD parent still requires the audit tree and exact residual inclusion.
