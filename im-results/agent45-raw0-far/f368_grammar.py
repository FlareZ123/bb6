"""Exact four-call F368 grammar evaluator; see F368-return-grammar.md.

Usage: python f368_grammar.py --test
       python f368_grammar.py D UVBCb
       python f368_grammar.py M UVB --k 2

The implicit terminal Z=aa is omitted from all token strings.
The evaluator uses a continuation stack, not recursive Python calls.
"unknown" means only that the operation budget was exhausted, never nonhalt.
"""
import argparse
from itertools import product

TOK = {"U": "010101", "V": "010001", "B": "01010001",
       "C": "01011", "b": "0001"}
Z = "0101"
X, Y = "101011", "011101"


def physical(w):
    return "".join(TOK[c] for c in w) + Z


def plen(w):
    return sum(len(TOK[c]) for c in w)


def leading_b(w):
    return w.lstrip("U")[:1] in ("V", "B", "b")


def add_four(w):
    """Normalize a^4 w, for a b-leading grammar word."""
    rem = w.lstrip("U")
    n = len(w) - len(rem)
    assert rem and rem[0] in "VBb"
    x, tail = rem[0], rem[1:]
    if x == "V":
        return "U" * (n + 1) + "B" + tail
    if x == "B":
        return "U" * (n + 2) + "b" + tail
    return "U" * (n + 1) + "V" + tail


def evaluate(p, w, k=0, budget=1000000):
    """Return (status, exact primitive ticks, grammar output or '').

    For 'unknown', the ticks are only the executed prefix. For 'halt',
    they include the first D1 query, as in F368Macro.run.
    """
    assert p in ("D", "E", "P", "M") and all(c in TOK for c in w)
    assert k >= 0
    frames = []
    ticks = 0
    result = None
    for _ in range(budget):
        if result is not None:
            if not frames:
                return "ok", ticks, result
            op, arg = frames.pop()
            if op == "restore":
                ticks += plen(arg)
                result = arg + result
            elif op == "add4":
                ticks += 8
                result = add_four(result)
            elif op == "clean_after_extra":
                ticks += 2
                frames.append(("add4", None))
                p, w, k, result = "D", result, 0, None
            elif op == "marked_after_inner":
                ticks += 4 + 16 * arg
                frames.append(("restore", "V" * (arg + 1)))
                p, w, k, result = "E", result, 0, None
            else:
                raise AssertionError(op)
            continue

        x, tail = (w[0], w[1:]) if w else ("Z", "")
        # One-child rules: forward ticks, restored prefix, next call.
        rule = None
        if p == "D":
            if x == "U": rule = (8, "V", "D", tail, 0)
            elif x == "V": rule = (0, "", "P", tail, 0)
            elif x == "B": rule = (10, "V", "E", tail, 0)
            elif x == "C": ticks += 19; result = "U" + tail
            elif x == "b": ticks += 7; result = "C" + tail
            else: ticks += 23; result = "V"
        elif p == "E":
            if x == "U": rule = (8, "V", "E", tail, 0)
            elif x == "V": rule = (10, "V", "E", tail, 0)
            elif x == "B": ticks += 21; result = "VC" + tail
            elif x == "C": rule = (8, "", "M", tail, 0)
            elif x == "b": rule = (0, "", "P", tail, 0)
            else: ticks += 21; result = "V"
        elif p == "P":
            if x == "U": rule = (36, "U", "P", tail, 0)
            elif x == "V": rule = (44, "UV", "D", tail, 0)
            elif x == "B": rule = (56, "UB", "D", tail, 0)
            elif x == "b": rule = (32, "Ub", "D", tail, 0)
            elif x == "C":
                ticks += 39
                frames.append(("clean_after_extra", None))
                p, w, k = "E", tail, 0
            else: ticks += 79; result = "UB"
        else:
            if x == "U": rule = (8, "", "M", tail, k + 1)
            elif x == "V":
                rule = (24 + 16*k, "V" * (k + 1), "M", tail, 0)
            elif x == "C":
                return "halt", ticks + 9, ""
            elif x in ("B", "b"):
                ticks += 5 if x == "B" else 7
                frames.append(("marked_after_inner", k))
                p, w, k = ("P" if x == "B" else "E"), tail, 0
            else:
                ticks += 73 + 22*k
                result = "V" * (k + 2) + "C"
        if rule is not None:
            n, prefix, p, w, k = rule
            ticks += n
            if prefix:
                frames.append(("restore", prefix))
    return "unknown", ticks, ""


def raw(l, r="", limit=100000):
    """Independent seven-rule boundary evaluation, finite symbolic buffers."""
    q, n = "D", 0
    for _ in range(limit):
        if q == "D":
            a, b, c = (l + "000")[:3]
            if a == "0" and b == "1":
                if c == "1":
                    return "halt", n + 4, ""
                l, r, n = l[3:], "101" + r, n + 3
            elif a == "1" and b == "0":
                l, r, n = l[3:], "011" + r, n + (5 if c == "1" else 7)
            elif a == "0" and b == "0":
                l, q, n = "010" + str(1-int(c)) + l[3:], "A", n + 7
            else:
                l, q, n = "000" + l[2:], "A", n + 5
        else:
            if not r:
                return "ok", n, l.rstrip("0")
            if len(r) < 2:
                return "odd", n, l
            a, b = r[:2]
            if b == "1":
                l, r, n = "0" + str(1-int(a)) + l, r[2:], n + 2
            else:
                r, q, n = "0" + r[2:], "D", n + (2 if a == "1" else 4)
        l = l.rstrip("0")
    return "unknown", n, ""


def check(p, w, k):
    l, r = physical(w), ""
    if p == "E": l = "01" + l
    if p == "P": l = TOK["V"] + l
    if p == "M": l, r = "1" + l, X*k + Y
    got = evaluate(p, w, k)
    status, ticks, out = got
    expected = (status, ticks, physical(out) if status == "ok" else "")
    assert raw(l, r) == expected, (p, w, k, got, raw(l, r))
    if status == "ok":
        assert len(physical(out)) > len(l) + len(r)
        if p == "E": assert out.startswith(("U", "V"))
        if p == "P": assert out.startswith("U") and leading_b(out)
        if p == "M": assert out.startswith("V")
        if p == "D" and w.startswith(("U", "V")): assert leading_b(out)
    return status, ticks


def test():
    stats = {"ok": 0, "halt": 0, "unknown": 0}
    maximum = 0
    for n in range(7):
        for items in product(TOK, repeat=n):
            w = "".join(items)
            calls = [(p, 0) for p in ("D", "E", "P")]
            if n <= 5: calls += [("M", k) for k in range(3)]
            for p, k in calls:
                status, ticks = check(p, w, k)
                stats[status] += 1
                maximum = max(maximum, ticks)
    assert stats == {"ok": 61691, "halt": 8620, "unknown": 0}, stats
    assert maximum == 813, maximum
    print(stats, "max ticks", maximum)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("phase", nargs="?", default="D")
    ap.add_argument("word", nargs="?", default="")
    ap.add_argument("--k", type=int, default=0)
    ap.add_argument("--budget", type=int, default=1000000)
    ap.add_argument("--test", action="store_true")
    args = ap.parse_args()
    if args.test:
        test()
    else:
        print(evaluate(args.phase, args.word, args.k, args.budget))
