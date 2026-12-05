"""Independent primitive replay of row8 exact growing-prefix returns."""
TABLE = "1RB1LA1RC0LB0RD1RE1LB---0LA1RF1RB0RE"

def run(q, left, right, steps):
    l = list(map(int, reversed(left)))
    r = list(map(int, reversed(right)))
    for _ in range(steps):
        b = l.pop() if l else 0
        a = TABLE[3*(2*q+b):3*(2*q+b)+3]
        assert a != "---", "queried D1"
        w = int(a[0])
        q = ord(a[2])-65
        if a[1] == "R":
            l.append(w)
            l.append(r.pop() if r else 0)
        else:
            r.append(w)
    return q, "".join(map(str, reversed(l))).rstrip("0"), "".join(map(str, reversed(r))).rstrip("0")

def I(p, y): return "0000" + "11100000"*p + "1110111" + y
def J(p, y): return "0000" + "11100000"*p + "111" + "0"*(4*p+9) + "11" + y
def V(p): return "0111"*p + "01111" + "0"*(4*p+1) + "11"

def S(r): return 5, "11111", r.rstrip("0")

if __name__ == "__main__":
    assert run(0, "", "", 298) == S(I(1, "01111"))
    tests = 0
    for p in range(1, 16):
        for y in ("", "1010101", "000010101", "111100011", "0"*12+"1"):
            assert run(*S(I(p,y)), 42*p*p+150*p+135) == S(J(p,y))
            assert run(*S(J(p,y)), 42*p*p+196*p+237) == S(I(p+1,V(p)+y))
            tests += 2
    print(f"seed and {tests} primitive exact returns passed")
