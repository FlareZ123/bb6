# First-contact halting cylinders for H023

Let S=D(blank,0,U(1,8)) be the authentic section at step 18, with the reflected convention of H023.lean. If the first visit from S to coordinate -d (d>=2) arrives in B at successful-move time T_d, then every prepared E(z,k)=E(0^z(01)^k,1^6) with z=d+3 and k>=1 fails at query T_d+5. Indeed its four-step entry gives S with the initial left ray changed only at depths >=d, with bit 1 at depth d. The unchanged computation first reads that cell in B, whose 1 transition is undefined. All preceding queries succeed. FrontierLocality.lean formalizes the arbitrary-tail statement using SafePath, step_patch, and halt_at_first_contact_B; its three main theorems were locally kernel checked using Lean 4.36.0-rc2 against the exact relevant H023 primitive-semantic slice, with only propext, Classical.choice and Quot.sound. This is not a full shared-source Cover certificate.

## Exact counter consequence

For a B first-contact depth d=3 mod 4, let z=d+3. For each reset level s with r=3^(s+1)-1 >= z/2+1, set h=r-1-z/2 (even) and J=3^(s+2)-s-z-7. The counter rules in CounterReturn.md place C(J) in E(z,6+3h) after the full resets at levels <s and the even residual branch at s. The exact failed query is

    A_s+9h^2+54h+87+3z+T_d,
    A_s=81(9^s-1)/8+27(3^s-1)/2-2s.

Earlier resets are full because J exceeds the preceding threshold by 2*3^(s+1)-z-3>=1. Distinct (s,z) give distinct J by uniqueness of the terminal reset level and residual. For each fixed z, these J are profinitely dense by the periodic safety obstruction theorem (translation of its z=714 family).

The independent literal primitive run through 11,000,000 successful steps from S finds the following first-B depths and times:

    24:824, 70:5494, 110:16182, 284:66532, 618:318308,
    711:715677, 768:1193344, 1040:1930092, 1205:2259333,
    3387:10220085.

The new z=3390 cylinder fails at query 10,220,090 for every k>=1; its first direct counter at s=6 is C(3158), predicted failed query 17,808,348. Neither this cylinder nor the existing z=714 cylinder has been established reachable from blank.

## Compressed frontier

frontier_b.js tracks the exact maximum previously visited left depth and labels new first visits in B. For an E sweep of k alternating pairs, a terminal E000 reaches B at offset 2k+3 from the initial D head and time 2k+2 from E entrance (with offset adjustment for entry). The E1 exit consumes a previously written 1; an E001 failure cannot be a new blank cell. A D1/right1 branch's B visit is at the previous head, not beyond the frontier. The zero-root macro has a first B candidate at depth 3, time 5; a terminal m=1 even transfer can expose another E candidate. The remaining counter/drain macros consume known support with at most a new final D/C cell. Reused blank-left prefixes cannot extend the already visited frontier: the bounding zero buffer ends at a nonzero previously written cell. The implementation filters candidate depths against the actual old and new frontier, and asserts monotonicity.

Run:
    node frontier_b.js check
    node frontier_b.js summary 20000
    node frontier_b.js prepared

The independent primitive check agrees for every first visit through 11,000,000 steps. The 20,000-operation compressed prefix reaches 4.943681346...*10^345 successful moves from S, 2748 B records, and 210 records d=3 mod 4, giving 210 distinct infinite first-contact halting families. Every candidate buffer at reset level 360 is covered by the observed frontier: 210 are first-contact halters there. This is **not** a classification of all halters at that level: a first contact in another state need not remain safe later. The first eight z values are 714, 3390, 72582702, 201722850, 403456946, 589143330, 29431949722, 440072357974. Only the first two have independent primitive validation at present; later records depend on the exact compressed recurrence and its implementation.

The prefix clock and frontier agree exactly with prefix_return.js (8119 Good checkpoints, 1209 reuses). This corrects the earlier erroneous >10^348 statement. All observations are finite, not an actual H023 verdict or a Canonical37 residual elimination.
