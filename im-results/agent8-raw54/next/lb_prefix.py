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
    else:
        raise ValueError(mode)

if __name__ == "__main__":
    main()
