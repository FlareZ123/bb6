"""Reuse the 1RD sparse-choice proof generator for the exact 1LC tree."""
import json
from pathlib import Path
import sys

D = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(D))
import Raw54ChoiceBranchGen as branch
import Raw54OneRDFARBankGen as far
import Raw54ChoiceRootGen as root

PARENT = "1RB---_1RC---_0RD---_1LD0LE_---1LC_------"
HEAVY = [5, 6, 7, 11, 12, 13, 17, 18, 19, 20, 22, 23]

def load_cut(tree_path, path):
    tree = json.loads(tree_path.read_text())
    table = far.codes(PARENT)
    assert tree[:3] == ["split", 9, 8]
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
        branch.NS = "BB6.Agent8Raw54.LCChoiceBranches"
        branch.name = lambda path: "Raw54LCChoiceBranch" + "_".join(f"{i:02d}" for i in path)
        branch.emit(tree, bank, path, out, int(sys.argv[6]), int(sys.argv[7]))
        # The 1RD-specific residual consumer is not part of this prefix proof.
        (out / (branch.name(path) + "Closed.lean")).unlink()
    elif mode == "root":
        source = (D / "Raw54ChoiceRootGen.py").read_text()
        for old, new in [
            ("---1RD_------", "---1LC_------"),
            ("[0,5,6,7,11,12,13,17,18,19,23]", str(HEAVY)),
            ("ChoiceRoot", "LCChoiceRoot"),
            ("ChoiceBranch", "LCChoiceBranch"),
            ("ChoiceBranches", "LCChoiceBranches"),
            ("Raw54ResidualLedger", "Raw54LCResidualClosed"),
            ("BB6.Agent8Raw54.ResidualLedger", "BB6.Agent8Raw54.NextLCResidualLedger"),
            ("ResidualLedger.keys", "NextLCResidualLedger.keys"),
            ("ResidualLedger.covered", "LCResidualClosed.covered"),
        ]:
            source = source.replace(old, new)
        # Avoid applying the namespace substitution twice (ChoiceBranches is a
        # prefix match of ChoiceBranch).
        source = source.replace("LCLCChoiceBranches", "LCChoiceBranches")
        source = source.replace("open BB6.Agent8Raw54.LCChoiceBranches BB6.Agent8Raw54.LCChoiceRoot BB6.Agent8Raw54.NextLCResidualLedger",
                                "open BB6.Agent8Raw54.LCChoiceBranches BB6.Agent8Raw54.LCChoiceRoot BB6.Agent8Raw54.NextLCResidualLedger BB6.Agent8Raw54.LCResidualClosed")
        ns = {"__name__": "lc_root_gen"}
        exec(compile(source, str(D / "Raw54ChoiceRootGen.py"), "exec"), ns)
        ns["emit"](tree, bank, out)
    else:
        raise ValueError(mode)

if __name__ == "__main__":
    main()
