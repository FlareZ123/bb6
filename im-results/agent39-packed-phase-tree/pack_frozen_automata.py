#!/usr/bin/env python3
"""Re-express generated PhaseTree certificates using checked sparse packed rows.
No machine/transition/split is changed. The replacement tree has its own
kernel-checked soundness theorem on the original machine semantics.
"""
import argparse
from pathlib import Path
import re
import sys
sys.set_int_max_str_digits(0)
OLD = 'BB6.Agent5CachedPhaseTree'
NEW = 'BB6.Agent39PackedPhaseTree'


def split_top(s):
    opens = {'(': ')', '[': ']', '⟨': '⟩', '{': '}'}
    closes = set(opens.values())
    stack, out, start = [], [], 0
    for i, ch in enumerate(s):
        if ch in opens:
            stack.append(opens[ch])
        elif ch in closes:
            if not stack or stack.pop() != ch:
                raise ValueError(f'unbalanced literal at {i}')
        elif ch == ',' and not stack:
            out.append(s[start:i].strip())
            start = i + 1
    if stack:
        raise ValueError('unclosed literal')
    out.append(s[start:].strip())
    if any(not x for x in out):
        raise ValueError('empty literal element')
    return out


def trie_indices(s):
    tokens = re.findall(r'\(|\)|\.branch|\.empty|\.leaf', s)
    if ''.join(tokens) != re.sub(r'\s+', '', s):
        raise ValueError('unexpected trie syntax')
    pos, indices = 0, []
    def visit(stride, offset):
        nonlocal pos
        tag = tokens[pos]; pos += 1
        if tag == '.empty':
            return
        if tag == '.leaf':
            indices.append(offset)
            return
        if tag != '(' or tokens[pos] != '.branch':
            raise ValueError('expected trie branch')
        pos += 1
        visit(2*stride, offset)
        visit(2*stride, offset+stride)
        if tokens[pos] != ')':
            raise ValueError('expected trie closing paren')
        pos += 1
    visit(1, 0)
    if pos != len(tokens) or len(set(indices)) != len(indices):
        raise ValueError('invalid trie')
    return sorted(indices)


def pack_cert(s):
    left, right, rows = split_top(s)
    if not rows.startswith('#[') or not rows.endswith(']'):
        raise ValueError('expected array of trie rows')
    rs = split_top(rows[2:-1])
    if len(rs) != 12:
        raise ValueError('expected exactly twelve rows')
    out = []
    for row in rs:
        ids = trie_indices(row)
        mask = sum(1 << i for i in ids)
        out.append('⟨[' + ','.join(map(str, ids)) + '],' + str(mask) + '⟩')
    return '⟨' + left + ',' + right + ',#[' + ','.join(out) + ']⟩'


def transform(source):
    # A certificate literal begins with a structure tuple; find its own
    # closing bracket independently of all nested trie/stack delimiters.
    prefix = '(.automata ⟨'
    out, start, count = [], 0, 0
    while (i := source.find(prefix, start)) != -1:
        out.append(source[start:i]); j = i + len(prefix); depth = 1
        k = j
        while depth:
            ch = source[k]
            depth += (ch == '⟨') - (ch == '⟩')
            k += 1
        if source[k] != ')':
            raise ValueError('unexpected automata literal suffix')
        out.append('(.automata ' + pack_cert(source[j:k-1]) + ')')
        start = k + 1; count += 1
    out.append(source[start:])
    packed = ''.join(out)
    if count != source.count('(.automata '):
        raise ValueError('unrecognized automata leaf')
    packed = 'import PackedPhaseTree\n' + packed
    packed = packed.replace(': Tree :=', ': ' + NEW + '.Tree :=')
    packed = packed.replace('(split ', '(' + NEW + '.split ')
    packed = packed.replace(OLD + '.rootCheck', NEW + '.rootCheck')
    packed = packed.replace(OLD + '.sound ', NEW + '.sound ')
    return packed, count


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('source', type=Path)
    ap.add_argument('output', type=Path)
    args = ap.parse_args()
    source = args.source.read_text()
    packed, count = transform(source)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(packed)
    print(f'{count} automata: {len(source.encode())} -> {len(packed.encode())} bytes')


if __name__ == '__main__':
    main()
