"""Exact candidate cover for Space Needle's cancellation reverse tree.

Prerequisite: the history starts at the cancellation feeder and every
accepted edge is taken by step(). The arithmetic cutoff is proved in the
accompanying Lean modules. No claim about the unbounded parameter r follows
from finite enumeration with this program.

Python >= 3.10 (modular inverse via pow). No third-party dependencies.
"""
from dataclasses import dataclass
from math import isqrt
from typing import Iterator


def sparse_sign(terms: list[tuple[int, int]]) -> int:
    """Sign of sum(c * 2**e), without allocating huge binary shifts."""
    terms = sorted(((e, c) for c, e in terms if c), reverse=True)
    if not terms:
        return 0
    tail = sum(abs(c) for _, c in terms)
    exponent, acc = terms[0]
    tail -= abs(acc)
    for e, c in terms[1:]:
        gap = exponent - e
        if acc and abs(acc).bit_length() + gap > tail.bit_length():
            return (acc > 0) - (acc < 0)
        # If the sign was not decided, this shift is bounded by the size
        # of the remaining coefficient mass (and is therefore affordable).
        acc = (acc << gap) + c if acc else c
        exponent = e
        tail -= abs(c)
    return (acc > 0) - (acc < 0)


@dataclass(frozen=True)
class History:
    r: int
    L: int = 1
    x: int = 0
    d: int = 0

    def __post_init__(self):
        if self.r < 1 or self.L <= 0 or self.L % 2 == 0 or self.L % 3 == 0:
            raise ValueError("invalid r or L")
        if self.x < 0 or self.d % 2 or (self.x == 0 and (self.L, self.d) != (1, 0)):
            raise ValueError("invalid affine coefficients")
        if self.L.bit_length() <= self.x or self.d < -2 * self.x * self.L:
            raise ValueError("history lower bound violated")
        if self.d > 2 * (self.L - (1 << self.x)):
            raise ValueError("history upper bound violated")

    @property
    def N(self) -> int:
        return 9**self.r

    @property
    def a(self) -> int:
        return (self.N + 5) // 2

    @property
    def M(self) -> int:
        return 2 * self.r * self.a

    def correction(self, m: int) -> int:
        return self.d + self.L * (5 - 2 * m)

    def compare(self, t: int) -> int:
        """Compare the represented shifted value b to integer t."""
        return self._compare_scaled(2 * self.L * t, 0)

    def _compare_scaled(self, offset: int, binary_coefficient: int,
                        binary_exponent: int = 0) -> int:
        """Sign of 2Lb - offset - binary_coefficient*2**binary_exponent.

        Multiply by A+3 > 0, using (A+3)P+N=A**(2r).
        """
        a, N, x = self.a, self.N, self.x
        s = self.d - offset
        return sparse_sign([
            (1, (2 * self.r + 1) * a + x),
            (-N, a + x),
            (s, a),
            (3 * s, 0),
            (-binary_coefficient, a + binary_exponent),
            (-3 * binary_coefficient, binary_exponent),
        ])

    def cover(self) -> tuple[int, int | None]:
        """Return (inclusive ordinary upper bound, optional isolated index).

        Uniform strict coefficient bounds are chosen over 1 <= m <= M.
        For the root r>=8 use the existing first_source_equation_cutoff.
        For r<3 outside root, use the physical bound without the new theorem.
        """
        r, L, x, d, N, a, M = self.r, self.L, self.x, self.d, self.N, self.a, self.M
        if x == 0:
            return (min(M, isqrt(16 * r * a - 1)) if r >= 8 else M), None
        if r < 3:
            return M, None
        bound = abs(d) + L * (2 * M + 5)
        H2 = (bound + (N << x)).bit_length()
        H3 = (3 * bound).bit_length()
        B = x + 1 + H2 + H3 + 22
        cut = min(M, (5 * B + isqrt(25 * B * B + 160 * ((2 * r + 2) * a))) // 10)
        if cut >= M or (x < 2 * r and 16 * (2 * r + 2)**2 * L * L < N):
            return cut, None
        modulus = 3 * N
        m = ((d + 5 * L) * pow(2 * L, -1, modulus)) % modulus
        if not cut < m <= M:
            return cut, None
        C = self.correction(m)
        if 2 * m > a:
            if not (x == 2 * r and 2 * m == a + 1 and 5 * C == -3 * N * (N - (1 << x))):
                return cut, None
        else:
            # The previous exact low-sector theorem sharpens the residue test
            # to v3(C) in {2r+floor(a/m)-1, 2r+floor(a/m)}.
            # It applies only outside the quadratic bound, where a good shift
            # is guaranteed by the contraposition of width_quadratic.
            if C == 0:
                return cut, None
            v, z = 0, abs(C)
            while z % 3 == 0:
                z //= 3
                v += 1
            if v not in (2 * r + a // m - 1, 2 * r + a // m):
                return cut, None
        return cut, m

    def candidate_indices(self) -> Iterator[int]:
        cut, isolated = self.cover()
        yield from range(1, cut + 1)
        if isolated is not None:
            yield isolated

    def exact_edge(self, m: int) -> bool:
        """Test inverse existence at m=w+1, using exact sparse arithmetic.

        For a genuine affine history, D | 2b+5-2m iff
        LD | 2^x AP+C. The original inverse additionally requires
        b >= beta(m-1) = 3*2**(m-1)+m+2.
        """
        if not 1 <= m <= self.M:
            return False
        L, a, x = self.L, self.a, self.x
        if self._compare_scaled(2 * L * (m + 2), 3 * L, m) < 0:
            return False
        D = (1 << m) + 3
        modulus = L * D
        A = pow(2, a, modulus)
        # Polynomial P: P_0=0, P_{j+1}=A^2 P_j+9^j(A-3).
        P, nine, square = 0, 1, A * A % modulus
        for _ in range(self.r):
            P = (square * P + nine * (A - 3)) % modulus
            nine = 9 * nine % modulus
        return (pow(2, x, modulus) * A * P + self.correction(m)) % modulus == 0

    def step(self, m: int) -> "History":
        """Take a checked inverse edge. No giant feeder is constructed."""
        if not self.exact_edge(m):
            raise ValueError("index is not a legal inverse")
        factor = 1 << m
        return History(self.r, self.L * (factor + 3), self.x + m,
                       factor * self.correction(m))

    def parents(self) -> Iterator[tuple[int, "History"]]:
        """Enumerate every exact parent; may be expensive for large r."""
        for m in self.candidate_indices():
            if self.exact_edge(m):
                factor = 1 << m
                yield m, History(self.r, self.L * (factor + 3), self.x + m,
                                 factor * self.correction(m))
