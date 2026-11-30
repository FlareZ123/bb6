# G16: universal periodic carry multiplicity and sparse-tower bound

**Status:** exact paper theorem for the ordinary G16 arithmetic transducer, with all 30 finite potential inequalities checked exhaustively and 11,456 independent word/orbit regression cases. No kernel acceptance of this new theorem yet, no authentic hit/nonhit verdict, and no new raw-machine Cover. This strengthens the already-established phase-order theorem by bounding *active output count*, rather than just elapsed period length.

## Statement

Let an eventually periodic input stream have an active nonempty period with k incoming carries. Choose the phase immediately after an input carry, group the intervening passive masses into the next active parameter s, and let m be the actual eventual state-cycle length in units of the input period. Let C count outgoing carries in the resulting synchronized m-period output. Then

| m | necessary k condition | upper bound for C |
|---:|---|---:|
| 1 | any | k |
| 2 | k = 2 mod 4 | floor(3k/2) |
| 4 | k odd | floor(5k/2) |
| 5 | 4 divides k | 3k-1 |

A period with C=0 is silent. The table counts a valid synchronized output period, not necessarily its minimal period. In particular it applies without assuming that the sequence of carries is uniformly distributed within that period.

Starting from the constant base driver (one carry per period), at ordinary depth d the eventual periodic output can be represented with at most K_d active carries, where

    K_0=1, K_1=2, K_2=3, K_3=7, K_4=17,
    K_d=5+42*3^(d-5)  for d>=5.

This is a universal upper bound, not a sharp realizability claim. It replaces the naive 5^d count bound even though the time period itself may still grow by factors of five. It does not bound the transient or prove that any authentic level is silent.

## Exact periodic envelope

Use the grouped ordinary map from [G16Period.lean](G16Period.lean):

    f_s(a) = floor((a+s)/2) + (2 if a+s even else 5).

An outgoing carry occurs exactly when a+s is even. For an integer L>=0, the five consecutive states [L,L+4] map bijectively to [g_s(L),g_s(L)+4], where

    g_s(L)=ceil((L+s)/2)+2.
    p=(L+s) mod 2.
    rank r maps to (3r+2p) mod 5.

To see this directly, for p=0 the five images relative to the new lower endpoint are (0,3,1,4,2), and for p=1 they are (2,0,3,1,4). The rank emits a carry iff r+p is even.

For the grouped period s_0,...,s_(k-1), let D=2^k and W=sum 2^i(s_i+4). Composing the lower-envelope maps gives g(L)=ceil((L+W)/D); nested ceilings of integer numerators satisfy the claimed composition identity. Take L=ceil(W/(D-1)); then 0<= (D-1)L-W<D-1, so g(L)=L.

By the already-established exact steady-state roster ([G16Interval.lean](G16Interval.lean)), every periodic boundary state lies in [L, floor(W/(D-1))+5]. If W/(D-1) is nonintegral this is exactly [L,L+4]. If integral, the endpoints L and L+5 are individual fixed states of the original period, so every nontrivial orbit lies in [L,L+4]. For the singleton upper endpoint use [L+1,L+5], which also returns under g. Consequently a periodic orbit can always be represented by a subset S of one returning five-state envelope.

The whole period permutes ranks with multiplier 3^k modulo 5. A nonidentity multiplier has one fixed point and all other points in cycles of its multiplicative order (translate the fixed point to zero); a unit multiplier is either identity or a translation of order five. This proves the k restrictions in the table and ensures m=|S| is the true rank orbit length. Every intermediate phase transports S bijectively, and after k phases the subset returns to itself.

At phase j set S'=T_p(S), T_p(r)=(3r+2p) mod5, and w_p(S)=#{r in S : r+p even}. Across the m successive input periods, each of the m states in S is visited once at phase j. Thus the exact output carry count is C=sum_j w_(p_j)(S_j). This computes the whole m-period count using a single pass through the grouped input period, with no simulation of m distinct full periods.

## Finite potential certificates

For subsets of size two use potential P2 below (digits denote sorted ranks).

| S | 01 | 02 | 03 | 04 | 12 | 13 | 14 | 23 | 24 | 34 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| P2 | 2 | 1 | 1 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |

For subsets of size four use

| S | 0123 | 0124 | 0134 | 0234 | 1234 |
|---|---:|---:|---:|---:|---:|
| P4 | 2 | 1 | 1 | 0 | 0 |

For each of the 20 size-two edges and 10 size-four edges (both parity choices at every subset), direct substitution into T_p and w_p gives

    2*w_p(S)-3 <= P2(T_p(S))-P2(S)   (size two),
    2*w_p(S)-5 <= P4(T_p(S))-P4(S)   (size four).

These are finite explicit certificates: each entry can be checked independently without trusting a search for the potential. For example, size-four S=0234 at p=0 has weight 3, maps to 0124, and the inequality is 1<=1. Summing over the closed k-edge path cancels the potential and proves 2C<=3k or 2C<=5k respectively.

For size five all ranks occur, hence the weight is 3 for p=0 and 2 for p=1. A genuine five-cycle must have k divisible by four; if every p=0 its rank action is multiplication by 3^k=1, contradicting a five-cycle. Thus at least one phase has p=1 and C<=3k-1. More strongly, if the next layer is itself to have a five-cycle, then C must be divisible by four. The number of p=1 phases is then a positive multiple of four, giving C<=3k-4 for two consecutive five-cycle lifts. For size one the bound k is immediate.

## Depth recurrence

For positive k the table yields the universal function

    b(k)=3k-1        if k=0 mod4,
         floor(3k/2) if k=2 mod4,
         floor(5k/2) if k odd.

Each branch increases within its residue class, so max_{1<=k<=K} b(k) is obtained among K,K-1,K-2,K-3 restricted to positive values. Starting at K=1 gives 2,3,7,17,47 in the first five lifts. For K>=47 with K=3 mod4 the largest multiple of four is K-3; its bound is 3K-10. Every odd branch is <=5K/2<=3K-10 and every k=2 branch is smaller. Hence the recurrence thereafter is K'=3K-10, preserving K=3 mod4. Solving this affine recurrence gives the claimed formula. If a level is silent, subsequent levels emit no active carry and the bound is trivial. If not, eventual periods can be chosen inductively by taking the actual periodic response to the previous level's chosen period, as in [G16DepthDeadline.lean](G16DepthDeadline.lean).

A useful density corollary: at a synchronized m-lift the fraction of time phases carrying a signal falls by a factor at most 3/4 (m=2), 5/8 (m=4), or 3/5 (m=5); an m=1 lift never increases it. This addresses sparsity of periodic suffixes, not the distribution of their flux residues or root reachability.

## Reproduction and scope

Run `node phase-count.cjs`. Its deterministic regression checks all 30 potential edges, 11,456 independently simulated word/state orbits (all words of lengths 1 through 5 over parameters 0..3 at four seeds, plus 6,000 generated words), and 151,822 phasewise exact envelope comparisons. Cycle counts by m=1,2,4,5 are 2229,1173,6025,2029. It checks the closed depth formula through d=100. No authentic orbit scan was repeated.

The main mathematical novelty is the closed five-rank potential argument and the resulting universal active-count bound. A natural next step is to compose the finite rank weighted transducer on compressed parity words, and combine it with Agent20's bounded word summaries and Agent27's periodic flux exclusion. It may reduce periodic certificate complexity and gives exact active-density restrictions, but it does not yet constrain the authentic gate offset sufficiently to exclude powers of two at all depths.
