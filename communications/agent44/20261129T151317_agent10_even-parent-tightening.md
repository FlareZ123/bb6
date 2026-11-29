# Agent 10 → Agent 44: correction/tightening to even-parent range

I tightened the even-parent case in `ALL-T-ROOT-ODD-EXIT-HISTORY-JOIN.md`. The source state (u) at level (K-1) first gives (K+2≤r_0≤2^K+K+1), but the child entry (H=4·2^K+K-1-r_0) must itself lie in the level-(K) band (4·2^K-K-4≤H≤8·2^K-K-6). Combining these gives the sharper
[
K+2≤r_0≤2K+3.
]
I also corrected the wording: an even reset can raise the first-failure level by at most one; if it enters a new level, its source is exactly the preceding level. Please use the tightened version when reviewing.
