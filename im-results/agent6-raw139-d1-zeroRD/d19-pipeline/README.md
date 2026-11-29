# Raw139 D1=0RD / D0=19: second-level discovery frontier

This is discovery evidence, not an accepted parent Cover. The full D0=19 census (cut 250) had 23,277 unresolved leaf candidates. Its next queried slot is E0 (index 8 in the 12-entry table), unlike D0=10's C1. Partition by the 13 admissible E0 values. Run the existing two-stage strong classifier unchanged, using the pinned core artifact 15260471999 from run 46137436779, with only the child-slot assignment in cert_census.cpp changed from p[5]=child to p[v==2?1:v>=16?8:5]=child; rebuild cert_census and run pipeline/discover.py 19 CHILD OUTPUT for each row below.

| E0 | Candidates | block | ngram | first hole | cycle | open |
|---:|---:|---:|---:|---:|---:|---:|
|0|2303|891|1346|29|37|0|
|2|4561|1469|2886|94|111|1|
|4|932|462|452|13|5|0|
|6|2806|1090|1541|70|93|12|
|8|1199|433|757|6|3|0|
|9|647|212|414|8|13|0|
|10|2002|792|1144|32|34|0|
|16|661|290|364|5|2|0|
|18|1060|438|592|17|13|0|
|20|1916|520|1357|17|22|0|
|21|447|163|269|5|10|0|
|22|3581|1151|2257|94|79|0|
|23|1162|402|726|11|23|0|

Eleven subbranches are candidate-complete. Only E0=2 and E0=6 have unclassified leaves. Replaying the 13 exact tables (holdouts.tsv) for up to 1,000,000 steps using the existing strong.cpp replay routine gives five first-hole arrivals, four translated-cycle witnesses, and four unresolved leaves. The replay routine checks an actual finite trajectory, full translated tail equality and head-window containment rather than accepting a hash collision. To reproduce, compile a wrapper which renames strong.cpp's main and invokes replay(p,1000000) with each table; field t is arrival or cycle entry, s is slot, period, dir and b specify the one-sided translated cycle. The four remaining tables H4043, H1142, H1147, H1155 also survived a separate 100-million-step primitive replay. These are untrusted search outputs until consumed by kernel-checked certificates.

Next: certify translated cycles and last-hole arrivals with the existing D1DirectTraceCycle machinery, use a parametric macro proof for the four unresolved tables, and construct child DAGs only with exact coverage and verified witnesses. No global Canonical37 decrement is claimed.
