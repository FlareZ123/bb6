"""Exact finite representatives of infinite shallow F321 frontier classes."""
from frontier_far_sample import va

def rejected(k, n=8):
    assert k % 4 == 0
    lows = [(168*k+176,1),(168*k+176,2),
            (210*k+212,1),(210*k+219,1),
            (210*k+219,2),(210*k+226,2)]
    assert all(l%8 != (0 if c==1 else 4) for l,c in lows[2:])
    for l,c in lows:
        if l%4 == 0 and va(n,l//4,3*(l//4)+7*(3-c)):
            return False
        if c==1 and l%2 == 0 and va(n,l//2+7,l//2):
            return False
    return True

if __name__ == "__main__":
    good = [k for k in range(0,1024,4) if rejected(k)]
    assert len(good) == 164 and 0 in good
    print(len(good), "infinite classes modulo 1024")
    print(good)
