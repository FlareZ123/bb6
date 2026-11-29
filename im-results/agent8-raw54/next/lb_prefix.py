"""Reuse the 1RD sparse-choice proof generator for the exact 0LB tree."""
import json
from pathlib import Path
import sys

D = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(D))
import Raw54ChoiceBranchGen as branch
import Raw54OneRDFARBankGen as far
import Raw54ChoiceRootGen as root

PARENT = "1RB---_1RC---_0RD---_1LD0LE_---0LB_------"
HEAVY = [0, 5, 6, 7, 11, 12, 13, 17, 18, 19, 20, 22, 23]

def load_cut(tree_path, path):
    tree = json.loads(tree_path.read_text())
    table = far.codes(PARENT)
    assert tree[:3] == ["split", 12, 8]
    assert [i for i, t in enumerate(tree[3]) if t[0] == "split"] == HEAVY
    for move in path:
        assert tree[0] == "split"
        table[tree[2]] = move
        tree = tree[3][move]
    return tree, table

def main():
    mode, tree, bank_codes, out = sys.argv[1:5]
    tree, bank_codes, out = map(Path, (tree, bank_codes, out))
    out.mkdir(parents=True, exist_ok=True)
    bank = out / "bank-input.txt"
    bank.write_text("\n".join(
        f"⟨{str(w[0] == '1').lower()},{(len(w)-1)//2},by decide,{[int(c,36) for c in w[1:]]}⟩"
        for w in bank_codes.read_text().split()) + "\n")
    load_cut(tree, [])
    if mode == "branch":
        path = [int(i) for i in sys.argv[5].split(",")]
        assert path[0] in HEAVY
        branch.load_cut = load_cut
        branch.NS = "BB6.Agent8Raw54.LBChoiceBranches"
        branch.name = lambda path: "Raw54LBChoiceBranch" + "_".join(f"{i:02d}" for i in path)
        branch.emit(tree, bank, path, out, int(sys.argv[6]), int(sys.argv[7]))
        # The 1RD-specific residual consumer is not part of this prefix proof.
        (out / (branch.name(path) + "Closed.lean")).unlink()
    elif mode == "root":
        source = (D / "Raw54ChoiceRootGen.py").read_text()
        for old, new in [
            ("---1RD_------", "---0LB_------"),
            ("[0,5,6,7,11,12,13,17,18,19,23]", str(HEAVY)),
            ("[\'split\',9,8]", "[\'split\',12,8]"),
            ("(n := 9)", "(n := 12)"),
            ("WeightedBound 100000", "WeightedBound 2000000"),
            ("weighted_never 100000", "weighted_never 2000000"),
            ("Nat.le_refl 100000", "Nat.le_refl 2000000"),
            ("ChoiceRoot", "LBChoiceRoot"),
            ("ChoiceBranch", "LBChoiceBranch"),
            ("ChoiceBranches", "LBChoiceBranches"),
            ("Raw54ResidualLedger", "Raw54LBResidualClosed"),
            ("BB6.Agent8Raw54.ResidualLedger", "BB6.Agent8Raw54.NextLBResidualLedger"),
            ("ResidualLedger.keys", "NextLBResidualLedger.keys"),
            ("ResidualLedger.covered", "LBResidualClosed.covered"),
        ]:
            source = source.replace(old, new)
        # Avoid applying the namespace substitution twice (ChoiceBranches is a
        # prefix match of ChoiceBranch).
        source = source.replace("LBLBChoiceBranches", "LBChoiceBranches")
        source = source.replace("open BB6.Agent8Raw54.LBChoiceBranches BB6.Agent8Raw54.LBChoiceRoot BB6.Agent8Raw54.NextLBResidualLedger",
                                "open BB6.Agent8Raw54.LBChoiceBranches BB6.Agent8Raw54.LBChoiceRoot BB6.Agent8Raw54.NextLBResidualLedger BB6.Agent8Raw54.LBResidualClosed")
        ns = {"__name__": "lb_root_gen"}
        exec(compile(source, str(D / "Raw54ChoiceRootGen.py"), "exec"), ns)
        ns["emit"](tree, bank, out)
        # Make each costly prefix subset check conditional on the *numeric*
        # ledger alone. It must not import the hundreds of source witnesses.
        t = json.loads(tree.read_text())
        def has_open(x):
            return x[0]=='open' or (x[0]=='split' and any(map(has_open,x[3])))
        header = '''set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option autoImplicit false
namespace BB6.Agent8Raw54.LBChoiceRootClosed
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole
open BB6.Agent8Raw54.OneRDGraft BB6.Agent8Raw54.CodeCovered BB6.Agent8Raw54.LBCodeData
open BB6.Agent8Raw54.LBChoiceBranches BB6.Agent8Raw54.LBChoiceRoot
'''
        for i in HEAVY:
            b = f'Raw54LBChoiceBranch{i:02d}'
            s = 'import Raw54LBChoiceRoot\nimport Raw54CodeCovered\nimport Raw54LBCodeData\n'+f'import {b}\n'+header
            if has_open(t[3][i]):
                s += f'''theorem subset{i:02d} : includedInCodes {b}.keys censusCodes = true := by decide +kernel
theorem cover{i:02d} (hc : CoveredCodes 2000000 censusCodes) : Cover (WeightedBound 2000000) LBChoiceRoot.p{i:02d} :=
  transportCover (q := {b}.p) (Nat.le_refl 2000000) (by decide +kernel) ({b}.coverWith (by decide) (checkedSubset subset{i:02d} hc))
'''
            else:
                s += f'''theorem cover{i:02d} (_hc : CoveredCodes 2000000 censusCodes) : Cover (WeightedBound 2000000) LBChoiceRoot.p{i:02d} :=
  transportCover (q := {b}.p) (a := 1006) (by decide) (by decide +kernel) {b}.cover
'''
            s += f'#print axioms cover{i:02d}\nend BB6.Agent8Raw54.LBChoiceRootClosed\n'
            (out/f'Raw54LBChoiceRootJoin{i:02d}.lean').write_text(s)
        s = 'import Raw54LBResidualClosed\n'+''.join(f'import Raw54LBChoiceRootJoin{i:02d}\n' for i in HEAVY)+header
        s += 'theorem cover : Cover (WeightedBound 2000000) LBChoiceRoot.p :=\n  LBChoiceRoot.root '+' '.join(f'(cover{i:02d} LBResidualClosed.coveredCodes)' for i in HEAVY)+'\n#print axioms cover\nend BB6.Agent8Raw54.LBChoiceRootClosed\n'
        (out/'Raw54LBChoiceRootClosed.lean').write_text(s)
    else:
        raise ValueError(mode)

if __name__ == "__main__":
    main()
