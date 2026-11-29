"""Exact finite block checks for F344; not an all-time suffix proof."""
from functools import cache
from pathlib import Path
import re

TABLE = '1RB0RC_0LA0LC_1LD0RB_1LE---_1RF0LB_1RA0RF'
T = [[None if a == '---' else (int(a[0]), 1 if a[1] == 'L' else -1, a[2])
      for a in (row[:3], row[3:])] for row in TABLE.split('_')]

@cache
def block(b, q, off):
    """Return updated nibble, control, direction, primitive cost."""
    t = 0
    seen = set()
    while 0 <= off < 4:
        key = b, q, off
        if key in seen:
            raise ValueError(('cycle', key))
        seen.add(key)
        tr = T[ord(q)-65][(b >> (3-off)) & 1]
        if tr is None:
            raise ValueError(('hole', key))
        w, d, q = tr
        b = (b & ~(1 << (3-off))) | (w << (3-off))
        off += d
        t += 1
    return b, q, 1 if off == 4 else -1, t

RULES = '''6 B0 C A L 6
2 C0 C A L 4
6 D0 9 D L 4
9 F3 C A L 13
C B3 C A L 1
C C3 D D L 1
D F3 2 B R 4
D B3 C C L 1
9 B3 8 C L 1
8 B3 8 A L 1
8 C3 9 D L 1
2 D0 6 F R 3
6 A0 E B R 1
E A0 6 C R 1
2 A0 A B R 1
A A0 2 C R 1'''

def controller(s, q):
    """Replay prefix with an abstract successful suffix environment."""
    i, off, steps, bit = 0, 0, 0, 0
    requests = []
    while True:
        s[i], q, d, t = block(s[i], q, off)
        steps += t
        i += d
        off = 0 if d == 1 else 3
        if i < 0:
            assert q == 'B' and bit == 0
            return s, ''.join(requests), steps
        if i == len(s):
            requests.append(q)
            if q == 'D':
                assert bit == 0
                q = 'F'
            elif q == 'A':
                q = 'B' if bit == 0 else 'C'
                bit ^= 1
            else:
                raise AssertionError(q)
            i -= 1
            off = 3

def suffix_g(s):
    """One actual D0 excursion. Allow expansion into left blanks."""
    assert s and s[0] < 8
    i, q, off, steps = 0, 'D', 0, 0
    while i >= 0:
        if i == len(s):
            s.append(0)
        s[i], q, d, t = block(s[i], q, off)
        steps += t
        i += d
        off = 0 if d == 1 else 3
    assert q == 'F' and s[0] < 8
    return steps

def read_snapshots(path):
    words = re.findall(r'^([01]+)$', Path(path).read_text(), re.M)
    out = []
    for n, w in enumerate(words, 10):
        bits = '0' + w[::-1] + '000'
        blocks = [int(bits[i:i+4], 2) for i in range(0, len(bits), 4)]
        assert blocks[:n] == [6]*n
        out.append(blocks[n:])
    return out

def check_rules():
    for rule in RULES.splitlines():
        b, control, c, q, direction, t = rule.split()
        assert block(int(b,16), control[0], int(control[1])) == (
            int(c,16), q, 1 if direction == 'L' else -1, int(t))
    for n in range(1, 9):
        p, w, pt = controller([6]*n, 'B')
        r, v, rt = controller([2]+[6]*(n-1), 'C')
        q, u, qt = controller([6]*n, 'D')
        assert p == r == q == [2]+[6]*(n-1)
        assert w == v and rt == pt-2
        assert w.count('D') == 3**(n-1)
        if n == 1:
            assert (w,u,pt,qt) == ('AAD','DAAD',12,23)
        else:
            assert w == 'DAADAAD'*(3**(n-2)) and u == w*2
            assert pt == 65*3**(n-2)-9 and qt == 2*pt-3
        print('controller', n, 'P cost', pt, 'Q cost', qt, 'D calls', w.count('D'))

def check_suffix(snapshots):
    s = snapshots[0].copy()
    # Five-snapshot mask, constructed from the actual words rather than hardcoded.
    allowed = [set(bs) for bs in zip(*snapshots)]
    first_failure = None
    cost = 0
    for j in range(3**9):
        cost += suffix_g(s)
        bad = [(i, sorted(a), b) for i, (a,b) in enumerate(zip(allowed,s)) if b not in a]
        if first_failure is None and bad:
            first_failure = j,bad
            print('first intermediate mask failure', first_failure)
    assert first_failure == (3267, [(72,[9],8)])
    assert s == snapshots[1]
    total = 69*3**8+2+cost
    assert total == 84338672
    print('n=10 suffix steps',cost,'full epoch',total,'next snapshot exact')

if __name__ == '__main__':
    check_rules()
    check_suffix(read_snapshots(Path(__file__).with_name('F344-canonical-left-words.txt')))
