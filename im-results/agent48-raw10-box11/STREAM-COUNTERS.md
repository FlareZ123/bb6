# H013/H369: open-stream normalization, nested counters, and exact clocks

Status 2026-12-05: **structural theorem, not a row decision**. Agent 48 continued the two remaining one-hole cylinders in Raw10 Box11 E0=2. All new code is in this intermediate directory. No weighted Cover decrement has been made.

## Complete factorization

H013StreamNorm.lean and H369StreamNorm.lean (3522a3a6, source CI 47399985783) prove open evaluation stops at the five frontier types C/E/F with empty working right stack, C with [0], F with [2], or a real terminal. A is a closed-return sentinel, not reachable by a non-A open run. Arbitrarily long uninspected right suffixes are universally framed. OpenRun.split gives both directions of exact stream decomposition, and halt_stream_factor characterizes *every finite halting computation* via normalization of the left word, digitwise Feed, and the residual MacroHalt. No universal termination assumption is hidden. F12_pair_factor reduces an F frontier feeding 12 to D normalization followed by 110, with overhead 9. D10_pair_factor reduces left prefix 10 to a 12 feed after D normalization, overhead 5.

separator-stream.cpp implements the recursive factorization with shared radix prefix patches, including finite certificates using the existing Writer. Its local H013 500-return trace exactly matched the dense evaluator, including both clocks and endpoints (3.79 s). This is a different evaluation schedule, not an independent raw transition table. It was slower than dense caching on this sample and uses more cache keys; its value is the recursive structure. Finite digit representation and resource limits are implementation limitations, not mathematical assumptions.

## Counter range and overflow

H013BinaryCarry.lean and H369BinaryCarry.lean (069d1173, source CI 47401329603) show exact least-significant-first binary encoding X=00 for 1, Y=4 for 0. D normalization transforms X^a Y T -> C(Y^a X T) for any good-word suffix T, in 5+10a ordinary steps. All-X overflow goes to E(Y^a). A leading 1 performs two successive carries, returning F if both end at C; otherwise the second overflow returns C with pending 0. binary_range proves an exact finite iteration of r F-returning D normalizations on 1 + binary word, with value increase 2r and clock k+10pop(out)=43r+10pop(in), subject only to the nonoverflowing width condition. FIter.power_lift proves that an alternating prefix (10)^a compresses 2^a base normalizations per higher-level normalization. compressed_binary_range has exact clock k+21r+10pop(out)=64*2^a*r+10pop(in). FIter denotes separate normalization calls; the actual consecutive execution is given by the next result.

H013PairRange.lean/H369PairRange.lean: a single stream (12)^r at F, with initial prefix (10)^a, adds r pairs to the prefix and advances a base binary counter by 2*(2^(a+r)-2^a). Put b=2^(a+r)-2^a. Provided value+2b<2^width, its exact clock is k+5r+10pop(out)=64b+10pop(in). Feed.sound converts it to a universally right-framed Path. This is stronger than individual cached path summaries: a complete parametric symbolic range, with no giant finite trace or trust in an external simulator.

H013Overflow.lean/H369Overflow.lean: overflow_three_pairs is a genuine width-parametric exceptional branch, not merely a no-overflow condition. For all a, F(14(00)^(a+1),[]) fed (12)^3 becomes F(10110140000 4^a,[]) in 197+10a ordinary steps. It creates a new nested counter prefix. Three constituent recovery lemmas universally preserve arbitrary good-word far tails. Further research should analyze the new nested marker, generalize carry across multiple binary blocks and use the exact blank-root A sweep to prove a closed language or a real terminal. Do not equate any finite range with nonhalting.

## Long finite evidence

adaptive-dense.cpp with 4-spaced widths, shared radix bank, recorded H013 A return 2973 (left length 3139), ordinary clock:
48292308520725279066744684441662411553881536181740301982873182016515474153100277656698774476360565232435202813390864385459280166061992329537732938236505810445722635692719847439301595396852245639758462018934970533679273788

H369 return 2108 (left length 2216), ordinary clock:
6794972820392868208606542989241268104960516340603071010282947904669084112300712098551607642265538968639364867363519878793828891931714091053342501674032116481183143

Both runs eventually stopped for local resource limits, not terminal guards. These exact simulator results are not source-certified whole long-prefix certificates. The earlier finite union containment experiment with 3375 H013 patches and finite left alphabet/right unrestricted digits had empty greatest closed fixed point; that is a limitation of that bank, not an impossibility theorem. The new symbolic counter route should take priority over repeating that experiment.

## Remaining proof obligation

The prepared bad configurations A(154014,[]) for H013 and A(200,[]) for H369 already disprove safety of all good words. Consequently the actual orbit's nested counter/marker invariant, including overflow and exceptional branches, must be proved; the source bridge then supplies the exact receiving one-hole Cover. No source-connected universal nonhalting or long finite halting witness is claimed in this checkpoint.

## Arbitrary farther blocks

NestedCarry extends the exact geometric range to an arbitrary good-word suffix T, unchanged during nonoverflowing increments. When the current block 14(00)^a T reaches its maximum even value, the remaining carry is explicitly delegated to the next block: if D(T,[]) normalizes in k steps to C(M,[]), D(14(00)^a T,[]) normalizes to F(1 4^(a+1) M,[]) in 28+10a+k; if the next block returns E(M,[]), the exact endpoint is C(4^(a+2) M,[0]) in 25+10a+k. This is a compositional carry propagation theorem over arbitrary farther words, not only a fixed-size example. The other boundary modes still need a genuine orbit invariant. Initial source gate 47402367439 checked both PairRange theorems with only propext, Classical.choice, Quot.sound, but failed in the later C++ compile step due to missing Boost headers; the workflow now installs libboost-dev. Overflow source CI 47401880072 passed.


## Actual A-return ranges and first marker

The exact primitive-clock A sections now follow from the abstract F iterations, not a simulator:

* H013AReturn.lean (7b2a5e00; Lean gate 47465380622): write W(a,L)=4(10)^a L. If FIter(2^a,k,L,M), there is an actual Path of length 15+21*2^a+k from A(W(a,L)) to A(W(a+1,M)), passing through the short A(100(10)^a L) return. Thus r such pairs use b=2^(a+r)-2^a base normalizations. With L=1 bits T, v'=v+2b and clock K+10pop(v')=64b+15r+10pop(v); the arbitrary good suffix T is preserved. Condition v'<2^width.
* H369AReturn.lean (4a155485; Lean gate 47465890577): A((10)^a L) -> A(0(10)^a M) -> A((10)^(a+1) N), each leg consuming 2^a F normalizations, with K1+14=21*2^a+k1 and K2+9=21*2^a+k2. The binary specialization across r pairs gives v'=v+4b, K+23r+10pop(v')=128b+10pop(v).
* H013MarkerRange.lean (9278bc36; Lean gate 47466393723): D(1L) sends a successful F normalization of L to F with pending 2, adding 3. F2 absorbs a 12 pair in 20, inserting 101. Therefore D(101L) lifts a single F normalization to D(101M)->F(101M) with overhead 28, rather than the doubling overhead of 10. Consequently actual A(W(a+1,1L)) to A(W(a+r+1,1M)) uses b base F normalizations and overhead 49b+15r. L=1 bits T gives v'=v+2b and K+10pop(v')=92b+15r+10pop(v). This is the post-first-overflow marked regime.

All three gates passed in pinned Lean with standard axioms only. No blank-root all-time closure is claimed. In the exact finite orbit the first unmarked binary section starts at A6, first marked section A12, and the next marker appears at A18. The theorem for that next marker and its overflow is under source check; the next goal is an actual parametric overflow bridge and a closed family, not a longer finite trace.
