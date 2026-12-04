# Final larger-budget frontier observations

Using counted-frontier.js at da9878f2f67c8426676525063033924692f4b5e4:

- runRoot(3,500000,1500): 115773600452 primitive transitions, 21070 right-frontier cells, C/z3 vector length 6990, last exponent 0, macro cap. This is canonical D / H241, no halt in the completed prefix.
- runRoot(0,2000000,1500): 8842418764 primitive transitions, 32984 cells; the same completed boundary as the 100000-call run, because the next carry remained incomplete at cap.
- runRoot(1,5000000,1500): execution timed out; no additional completed result recorded.

The partial carry at a cap does not contribute to the reported clock. These are finite computational observations, not dispositions. No more research after reaching the release threshold.
