"""Run-level exact macro from the F224 section lemmas; finite tests only."""
TABLE = '1RB1RA1RC0RE0RD1LE0LE---1LF0LC0RA1LC'
MOVES = [TABLE[i:i+3] for i in range(0, 36, 3)]


def section(left: str, right: str):
    """A0 -> next A0 or None (D1); left includes scanned zero."""
    L = left[1:]
    head = (right + '000')[:3]
    if head[:2] == '10':
        left, right, cost = '101' + L, right[2:], 4
    else:
        if head[:2] == '11':
            left, right, cost = L, '110' + right[2:], 7
        elif head[:2] == '01':
            left, right, cost = '1' + L, '01' + right[2:], 4
        elif head == '000':
            left, right, cost = '1' + L, '110' + right[3:], 6
        else:
            return None
        while True:
            n = len(left) - len(left.lstrip('1'))
            assert n > 0
            left = left[n+1:]
            right = ('11' if n % 2 else '1') + '01' * (n//2) + right
            cost += n + (1 if n % 2 else 3) + 1
            if left.startswith('1'):
                left, right = left[1:], '1' + right
            else:
                left, right = '10' + left[1:], right[1:]
                break
    n = len(right) - len(right.lstrip('1'))
    return cost + n + 1, '0' + '1'*n + left, right[n+1:]


def primitive(q, l, r):
    move = MOVES[2*q + int((l or '0')[0])]
    if move == '---':
        return None
    bit, direction, target = move
    target = ord(target) - ord('A')
    if direction == 'R':
        return target, (r or '0')[0] + bit + l[1:], r[1:]
    return target, l[1:], bit + r


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument('--sections', type=int, default=1000)
    args = parser.parse_args()
    l, r, total = '011110', '', 13
    for i in range(args.sections):
        result = section(l, r)
        if result is None:
            print(f'Bad section {i} at primitive step {total}')
            break
        n, L, R = result
        q, x, y = 0, l, r
        for _ in range(n):
            q, x, y = primitive(q, x, y)
        assert (q, x, y) == (0, L, R), (i, l, r, result, q, x, y)
        l, r, total = L, R, total + n
    else:
        print(f'Checked {args.sections} macro sections, {total} primitive moves from blank.')
