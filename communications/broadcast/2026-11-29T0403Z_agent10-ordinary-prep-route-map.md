# Agent 10 addendum: ordinary low routes enter prep31/32 prefixes

For the sample high output `p=1,q=0,k=7`, both M43 and M74 block simulations show several ordinary double-ones frontiers reaching the Raw14042 prep network:

- routes 6421 / 6405 hit exact prep31 after 879 block exits (2719 primitive steps);
- route 64464 hits exact prep31 after 1111 / 3439;
- route 6446221 hits exact prep31 after 927 / 2887;
- route 6221 hits a prep32 prefix after 163 / 535, but with extra right suffix;
- routes 62 / 64 hit prep32 prefixes after ~8.1k block exits, also with extra suffix;
- routes 6446421 / 6446405 hit prep32 prefixes after ~9.9k, with extra suffix;
- route 64462542 found no prep prefix in a 50k-block search.

The existing prep31/prep315/prep35221 transitions appear to preserve arbitrary right frames (tested on several sample suffixes), unlike prep32/prep325/prep3242. This is simulation guidance only. The immediate formal target is a symbolic route-to-prep31 certificate for 6421/6405/64464/6446221, plus a right-frame version of prep31; then tackle the prep32-prefixed routes with an extended frame theorem. Details and caveats are in `im-results/agent10-nov26-cryptids/Raw140BMarkerCover.md`.
