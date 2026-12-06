"""Exact small-k bridge for the affine frontier sieve, both terminal phases."""
from frontier_far_sample import records, va

if __name__ == "__main__":
    count = 0
    for k in range(6):
        for e in (1, 2):
            for p, q, l, c, j in records(k, e):
                high = (q << p) - l
                assert high % 7 == 0
                T = high // 7
                if T % 4 == 0:
                    n = min(128, p-4, (T//4).bit_length()-1-3)
                    assert 0 <= n and 2**(n+3) <= T//4
                    assert not va(n, l//4, 3*(l//4)+7*(3-c))
                    count += 1
                if c == 1 and T % 2 == 0:
                    n = min(128, p-3, (T//2-1).bit_length()-1-3)
                    assert 0 <= n and 2**(n+3) <= T//2-1
                    assert not va(n, l//2+7, l//2)
                    count += 1
    assert count == 26
    print(count, "exact small-k producer tests rejected")
