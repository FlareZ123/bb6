#!/usr/bin/env python3
"""Reproduce the FAR reduction on the two extreme cases, or on scanner .open."""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import json
from pathlib import Path
from generate_late_state_far import decode, enters, far, gs, table_source
from far_compress import compress, valid
from far_trim import minimize

EXAMPLES = (
    '1RB0LF1RC0RA0RD0RE1LE1RF0RD---1LA0LF',
    '1RB1LA1RC1LD0RD---1LE1RF0RD0LE1LB0RA',
)


def metrics(c):
    return tuple(map(len, c['edges'])) + (
        len(c['seen']), sum(len(e) for d in c['edges'] for e in d),
        len(gs.cert(c).encode('utf-8')))


def work(t):
    row = decode(t)
    if enters(row, 1200):
        return ('late', t)
    x = far(row, extra=True)
    if x is None:
        return ('missing', t)
    _, c = x
    assert valid(row, c)
    d = compress(row, c)
    e = minimize(row, c, gs.cert)
    assert valid(row, e)
    return ('far', t, metrics(c), metrics(d), metrics(e),
            e if t in EXAMPLES else None)


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--open', type=Path)
    p.add_argument('--jobs', type=int, default=4)
    p.add_argument('--lean', type=Path)
    args = p.parse_args()
    tables = list(dict.fromkeys(args.open.read_text().split())) if args.open else EXAMPLES
    counts = Counter()
    base, quotient, trimmed = [0]*5, [0]*5, [0]*5
    improved = 0
    examples = {}
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        for x in pool.map(work, tables, chunksize=12):
            counts[x[0]] += 1
            if x[0] != 'far':
                continue
            _, t, a, b, f, e = x
            if b[-1] >= a[-1]:
                b = a
            for dest, src in ((base, a), (quotient, b), (trimmed, f)):
                for j, v in enumerate(src):
                    dest[j] += v
            improved += f[-1] < b[-1]
            if e is not None:
                examples[t] = e
                print(t, a, b, f, flush=True)
    print(json.dumps(dict(counts=counts, base=base, quotient=quotient,
                          trimmed=trimmed, improved=improved)))
    if args.lean:
        s = ('import TwoSidedAutomata\nimport WeightedTNF\n'
             'set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
             'namespace BB6.Agent1Raw133.Trimmed\nopen BB6Coverage BB6.Agent13BlankDelay\n')
        for i, t in enumerate(EXAMPLES):
            c = examples[t]
            s += table_source(f'p{i}', decode(t))
            s += f'def cert{i} : BB6.Agent4Automata.Cert := {gs.cert(c)}\n'
            s += (f'theorem never{i} (m : Machine) (hm : compatible p{i} m) : NeverHalts m :=\n'
                  f'  BB6.Agent4Automata.never p{i} cert{i} (by decide) m hm\n'
                  f'#print axioms never{i}\n'
                  f'theorem safe{i} (m : Machine) (hm : compatible p{i} m) : WeightedBound 2000 m :=\n'
                  f'  weighted_never 2000 m (never{i} m hm)\n#print axioms safe{i}\n')
        args.lean.write_text(s + 'end BB6.Agent1Raw133.Trimmed\n')


if __name__ == '__main__':
    main()
