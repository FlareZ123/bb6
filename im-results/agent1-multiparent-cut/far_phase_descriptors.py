"""Untrusted head-relative multi-phase stack descriptors for primitive FAR.

Each component r stores the r top bits and a bounded periodic run
descriptor of the complete width-bit blocks below those bits.
On a one-bit push the components rotate; the completed width-bit block
updates the run descriptor. An exterior zero preserves the blank state.
The ordinary TwoSidedAutomata checker validates the emitted finite
inverse-edge graph; this discovery code is outside the trusted kernel.
"""
from itertools import product


def phase_blocks(width, runs, cap, mod):
    def push_block(rs, b):
        if not rs and b == 0:
            return ()
        if rs and rs[0][0] == b:
            j = rs[0][1]
            return ((b, j+1 if j < cap+mod-1 else cap),)+rs[1:]
        return ((b, 1),)+rs[:runs-1]

    def push(x, b):
        v, rs = x[-1]
        y = [(0, push_block(rs, 2*v+b))]
        y.extend((2*v+b, rs) for v, rs in x[:-1])
        return tuple(y)

    return tuple((0, ()) for _ in range(width)), push


PHASE_SPECS = [
    ("phase_blocks", *s) for s in sorted(
        product(range(2,5), range(1,4), range(1,3), range(1,4)),
        key=lambda s: ((2**s[0])*(1+(2**s[0])*(s[2]+s[3]-1))**s[1], s))
]
