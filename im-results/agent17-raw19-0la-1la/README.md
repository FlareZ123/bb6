# Raw19 C1=0LA / A1=1LA

Exact seven-hole child: `1RB1LA1RC---0LC0LA------------------`. Target: `BB6.Agent17Raw19LaLa.cover`, `WeightedBound 30000` for every compatible machine; covers 25^7=6,103,515,625 literal completions if accepted. This is a separate child from Agent1's A1=0RD.

## Complete candidate classification

Canonical first-hole discovery at limit 994 (cut 3) produced 594,793 nodes: 24,788 split, 121,913 last, 387,011 cycle, 25,456 state, and 35,625 initially unresolved. Weighted masses respectively 469,900,975; 18,286,950; 2,070,668,325; 3,473,662,500; 70,996,875. Split mass counts halt alternatives. Sum 6,103,515,625.

Shared finite-stack search closes 35,581 at preset 0, 27 at preset 2, and 15 via exact recipes.tsv (including two new near-run length summaries modulo seven). The final two are one-hole F1 first arrivals at 25,446 and 3,421 live steps (late.tsv). Thus all candidate nodes have dispositions. A bound of 30,000 accommodates both delays. Independent local Lean 4.36.0-rc2 checks accepted all 15 hard nonhalting certificates and both delayed first-hole covers with axioms [propext, Classical.choice, Quot.sound]. Full tree acceptance is pending; discovery counts alone are not a proof.

## Reproduction

Run run_mixed.sh using the same pinned dependencies and shared MixedListCut checker as the A1=0RD sibling. The emitter checks exact preorder, full key equality, state-renaming cut, and embeds the two late first holes. It emits an import DAG of kernel-checked certificates and the source child identity. No native_decide or custom axioms.

The local generator uses a 1,500 cost budget, producing 1,374 modules. Root is R19LaLaRoot.lean. Only after the root theorem succeeds can this entire child be incorporated into Raw19's C1=0LA parent; no Canonical37 decrement is claimed.

## Accepted six-hole subcylinders and source replay

`Raw19LaLaAssembly.lean` proves 12 immediate six-hole state-closure bounds and an exact conditional assembly of the four fresh-D B1 branches. The full B1=0LD subtree was locally kernel checked in 142 generated modules, then `Raw19LaLa0LD.lean` checked its exact table identity and exported `BB6.Agent17Raw19LaLa0LD.bound` and the remaining three-child conditional `cover`, with only propext, Classical.choice, Quot.sound. This is an unconditional weighted-30000 bound for all 25^6 literal completions of `1RB1LA1RC0LD0LC0LA------------------`.

Reproduce from the repository root (Lean 4.36.0-rc2, gh authenticated for pinned artifacts):

```sh
repo="$PWD"
d="$repo/im-results/agent17-raw19-0la-1la"
w=/tmp/raw19-la-la
BB6_REPLAY_WORK="$w" bash "$d/run_mixed.sh" prepare
export LEAN_PATH="$w/bulkdeps:$w/packed:$w/original/tmp/a46-raw13:$w:$w/proof"
cd "$w"
python "$d/build_target.py" proof R19LaLaP01372 --jobs 2
cp "$d/"{Raw19LaLaAssembly,Raw19LaLa0LD}.lean .
lean -j1 -o Raw19LaLaAssembly.olean Raw19LaLaAssembly.lean
lean -j1 -o Raw19LaLa0LD.olean Raw19LaLa0LD.lean
```

The complete seven-hole CI run 46256957749 remains separate; no full 1LA or Raw19 closure is asserted by these subproofs.
