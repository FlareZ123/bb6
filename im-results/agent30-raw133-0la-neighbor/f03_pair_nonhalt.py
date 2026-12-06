#!/usr/bin/env python3
"""Exact finite proof-data checks for F03PairNonhalt.md.

No trajectory cutoff is used for the nonhalting conclusion. The seed and
framed rewrite are finite identities; the all-time induction is in the note.
"""
P0 = "1RB0LF1RC0RB0RD0RB1LE0RB0LA---0LC0LD"
P1 = "1RB0LF1RC1LC0RD0RB1LE0RB0LA---0LC0LD"
P, Q = "010000010000", "1011"

def G(m, w):
    """Finite recursive evaluation; exhaustion is an error, not blank padding."""
    if w[0] == "0":
        assert m == 1
        return "1011" + w[1:]
    assert w[0] == "1"
    if w[1] == "0":
        i = 2
    elif w[2] == "1":
        i = 3
    else:
        assert w[:4] == "1100", ("E1 or exhausted frame", w)
        return G(m+1, G(1, w[4:]))
    while w[i] == "1":
        i += 1
    assert w[i] == "0"
    return "1" + "0"*(m+i-1) + G(1, w[i+1:])

def H(w):
    w = G(1, w)
    while w.startswith(("100", "00")):
        w = w[3:] if w.startswith("100") else w[2:]
    return w

def blank_prefix(table, steps):
    q, l, r = 0, "", ""
    for _ in range(steps):
        i = 3*(2*q+int(l[:1] or "0"))
        b,d,s = table[i:i+3]
        assert b != "-"
        if d == "R":
            l, r = (r[:1] or "0")+b+l[1:], r[1:]
        else:
            l, r = l[1:], b+r
        q = ord(s)-65
    return q,l,r

def main():
    for table,n in [(P0,53),(P1,59)]:
        assert blank_prefix(table,n) == (0,"0001011","01001")
    # Explicit padding is physically irrelevant; no implicit extension is
    # allowed during this calculation. A 64-zero buffer is more than enough.
    w = "01011" + "0"*64
    for _ in range(34):
        w = H(w)
    assert w.rstrip("0") == P+Q+Q+"01000101101011"
    print("Both exact blank prefixes and 34 normalized seed evaluations verified.")
    # Every evaluated/stripped prefix remains in the explicit finite frame.
    # An attempted read into the arbitrary suffix would raise IndexError.
    w = P
    for _ in range(8):
        out = G(1,w)
        nxt = H(w)
        print(w, "=>", out, "=>", nxt)
        w = nxt
    assert w == P+Q
    print("Framed 8-step growth verified (and hence the 16-step cycle).")

if __name__ == "__main__":
    main()
