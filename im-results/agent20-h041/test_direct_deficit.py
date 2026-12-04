#!/usr/bin/env python3
"""Independent literal regression for the direct deficit formula."""
import itertools
from recursive_budget import pack, literal_F
from deficit_budget import pa, profile_deficit, first_crossing

tests = crossings = 0
for n in range(10):
    for bits in itertools.product((0,2), repeat=n):
        for tail in ((), (1,), (3,)):
            w=pack(bits+tail)
            v=bits+tail
            k=0
            D=-pa(w)
            while True:
                assert profile_deficit(w,k)==D
                for a in range(1,4):
                    assert (D>=a)==(k>=first_crossing(w,a))
                    crossings+=1
                tests+=1
                z=literal_F(v)
                if z is None:break
                v=z[0]
                k+=1
                D=max(D,k-pa(pack(v)))
print({"profile_states":tests,"crossing_tests":crossings})
