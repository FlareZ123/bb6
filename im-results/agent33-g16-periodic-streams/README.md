# G16: hierarchical periodic carry streams

**Status:** exact-integer experimental acceleration; finite nonhit prefix, not a nonhalting theorem. The shared stack orbit remains undecided.

Source: [upstream G16 reduction, pinned revision 8e3430339d8b8acecf9ce62b6ffd45eeb0ee362b](https://github.com/Yeyito777/bbchallenge-discoveries/tree/8e3430339d8b8acecf9ce62b6ffd45eeb0ee362b/bb6-reductions/g16), particularly rocq/theories/Spec.v and analysis/REPORT.md. The reduction concerns sixteen live literals in H131/H421/H422; see repository broadcast 20261129T2311Z_Critic-h336-and-g16-upstream-proof-intake.md.

## Result

The attached lazy accelerator computed 43 consecutive top events from [9,10]. The first 15 match the upstream published trajectory, whose scan ends at 20 billion steps. Event 43 occurs at map step **5694627707692056915649557647**, with 93 runs before the event, P=24196083061985739040474339026 and odd part of P+2 equal to 6049020765496434760118584757. Every recorded odd part is greater than one. The experimental prefix is over 17 orders of magnitude longer than the upstream scan. An independent eager implementation of the same stream idea agreed through event 37. The lazy run reached event 43 in about 34 seconds, with peak RSS about 1.8 GB; the attempted longer run was stopped after 200 seconds without another event. These are map steps, not raw TM steps.

## Mechanism

Read the stack from the rightmost run toward the left. A run x receives either an active signal v or a passive increment v. Passive input changes x to x+v and emits nothing. For active input, let r=x+v. When r is even, set x'=r/2+2 and emit active v'=r/2-2; otherwise set x'=(r+9)/2 and emit passive v'=(r+3)/2. Base active input is 2 at every map step. The top run consumes passive increments and, upon active input, has top event P=top+v+2. This is the integer recurrence extracted from Spec.v's carry on the positive run domain. The source uses natural subtraction; a subsequent formal port should address all truncation boundary cases explicitly.

At a top event, write P+2=2^k q with q odd. The even reductions P -> P/2-1 remove exactly one factor of two from P+2 at each stage; they insert one run each. If q>1, the odd stage inserts two runs, so the top becomes a chain of k+2 runs. Existing lower transducers are unaffected.

One-way dependence means the event stream entering a run is independent of all runs above it. If a lower stream is periodic from a boundary and an upper run has equal integer state at two aligned lower-period boundaries, the complete future output of that run is periodic with the boundary difference as period. This follows by induction on the sequence of deterministic input events. The implementation uses exact state equality and synchronized boundaries, not statistical pattern matching. It records the intervening output events and substitutes a repeating iterator. Upper transducers are instantiated lazily at top events. An incoming periodic stream with no active events cannot produce an outgoing event after its periodic boundary, so it can also terminate the search with a trap (none reached in the recorded run).

## Reproduction and limitations

Run python lazy.py 43; the TOP records should match top_events.tsv (index, step, pre-event stack length, P, valuation, odd part). Python arbitrary precision integers; no dependencies except Unix resource reporting. The tabulation is an experimental result, not a machine-checkable certificate. The recurrence and the finite simulation still need a source-faithful Lean checker, ideally with independently verified periodic-block summaries. No all-time exclusion of powers of two is known. Future work: compressed periodic event tables, exact finite-state contraction bounds, trap certificates, and an invariant connecting the odd part of P+2 to the authentic orbit.

## Kernel-checked structural theorem (Lean 4.36.0-rc2)

[G16Streams.lean](G16Streams.lean) is a source-faithful natural-number port of the common stack map, including the precise top-event observation. The active signal is now u = r/2 (base u=4), so internal carry is x+u-2 in natural arithmetic. The theorem network_step establishes both next stack and top event; block_periodic proves exact replay of aligned equal-state periodic words, and block_passive proves permanent silence for a level receiving no active signals.

**Universal period-multiplier theorem.** For any finite word w of active/passive/absent signals containing at least one active signal, let F be its single-run state transformation. Every minimal positive period p of F at a state x>=2 is one of 1,2,4,5 (period_multipliers). No magnitude restrictions on w are imposed. If two states are within distance d>=5, an active input brings them within floor((d-1)/2)+3 and all other inputs preserve this bound. Thus any periodic orbit has diameter at most five and at most six distinct values. Three-cycles are excluded by a distinguished element of any three distinct states with diameter<=5: for sorted values a<b<c, select b at gaps (b-a,c-a)=(1,2),(2,4); c at (1,3),(3,4); a otherwise. This element is equivariant under translations and all injective active updates. The finite check is only 2*6^3 tuples, proved by kernel decide, and the general result by induction. A six-cycle would give a three-cycle under F squared. Hence the only possible multiplier primes are 2 and 5. The theorem applies to every periodically driven level, not merely measured trajectories. This constrains future stream-certificate construction; it does not decide the authentic G16 orbit.

Local Lean check completed with zero errors. Source blob SHA 78c10103593b5bb1d65284881fd685bbf74cadb0 matches the checked local file. No sorry or native_decide used. The experimental 43-event prefix still needs a formal instantiation of the replay theorem.

## 46-event experimental extension and complete finite-checker soundness

The separately implemented [C++ accelerator](lazy.cpp) uses the exact natural-number active-u convention of G16Streams. It reproduces the first 43 rows exactly and reaches event 46 at map step **89360771168246025432147353783**, P = 156989931467884466903898958895, with odd part of P+2 = 156989931467884466903898958897. The full [table](top_events.tsv) now contains 46 events and no power-of-two hit. The run used a 4,000,000 KiB address-space cap and stopped on allocation failure while constructing a later period; all rows before that failure were emitted successfully. This is finite experimental evidence, not a nonhalting theorem.

The complete soundness chain for a compressed finite checker is now kernel-checked in Lean 4.36.0-rc2:
- G16Sparse: exact sparse evaluation, concatenation, splitting, length and arbitrary repeat replay.
- G16Repeat: repeated sparse words, checked state recurrence, finite replay; G16Orbit: safe top expansion and preservation of the source nonhit trace across internal levels.
- G16Seek: first-active seek with exact accumulated passive mass and suffix; G16Check: efficient passive-only repetitions and a total bounded finite checker. All resource/fuel failures return false.
- G16Finite: `finite_nonhit` connects a true check to every source topP observation at indices k<n on the common [9,10] orbit. There is no assumed event table or coverage gap.

Compile in order with LEAN_PATH=. and lean -o <module>.olean <module>.lean. No sorry or native_decide in the soundness chain. Locally executable Lean evaluation of `checkRWord 64 128 512 [9,10] (initialWord 31277439517903)` returned true, covering the first 20 observed top events. Large numeral kernel evaluation was still in progress at this checkpoint; do not yet describe the large concrete horizon as a kernel-only theorem. The Rocq-to-Lean literal machine bridge remains external.
