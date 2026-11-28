#!/usr/bin/env python3
"""Deterministically reconstruct the frozen A1=0LE/E0=0RF certificate recipe.
The output hashes freeze both enumeration and FAR assignments. Compact and
analytic assignments are fixed below. No search over unresolved machines is
performed beyond the existing deterministic <=5-state FAR checker.
"""
import base64
import gzip
import hashlib
import json
import re
import subprocess
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PARENT = '1RB0LE_1RC---_0RD---_1LD1LA_0RF---_------'
OPEN_SHA = 'd85c62076f0db953771b3238416a5a75c5c1a6aa2e98e5079d6acf76c0632b5f'
TREE_SHA = '96c2baca08faa1c376a662a3ca06e749240257b33d2c01361ccf94c998eabdb7'
FAR_SHA = '757c41e512a4e5518c4dadf7b4faef4174caa0d248cb50019f2a1e0c5be5d5f7'
RECIPE_SHA = '4bce4d293c9c007281e49e8c764c18202dd9ff5d1f6c60d1597af619ecc23516'
COMPACT = json.loads('''[[["l",[1,1,1,1,4,4],[1,1,1,1,4,4]],"3217"],[["l",[1,2,1,1,4,4],[1,2,1,1,4,4]],"491,1274,1490,1868,2436,3011"],[["l",[2,2,2,2,4,4],[2,2,2,2,4,4]],"3980"],[["l",[3,3,1,1,5,3],[3,3,1,1,5,3]],"2751,2768-2769"],[["l",[3,4,1,1,3,5],[3,4,1,1,3,5]],"2588,2590"],[["l",[5,3,1,1,5,3],[5,3,1,1,5,3]],"2767"],[["l",[5,3,2,2,5,3],[5,3,2,2,5,3]],"2765-2766"],[["l",[5,4,2,2,5,3],[5,4,2,2,5,3]],"2912"],[["n",[12],[12]],"1364"],[["n",[15],[15]],"2671"],[["n",[4],[4]],"85,106-107"],[["n",[5],[5]],"83,105"],[["n",[6],[6]],"73,261,800,2879"],[["n",[7],[7]],"84,2097"],[["n",[8],[8]],"167"],[["n",[9],[9]],"3518"],[["r",[1,1,1,3,3],[1,1,1,3,3]],"101,215-216,218-219,221,273,2207-2208,2210-2211,2213,2509-2510,2578-2579"],[["r",[2,1,1,2,2],[2,1,1,2,2]],"485-486,3515"],[["r",[2,1,1,3,3],[2,1,1,3,3]],"10-11,29-32,175,182,220,271,638,1601,1861,1981-1982,2212,2429,2778-2779"],[["r",[2,1,1,4,4],[2,1,1,4,4]],"1289"],[["r",[2,2,2,2,2],[2,2,2,2,2]],"2034,3512"],[["r",[2,2,2,3,3],[2,2,2,3,3]],"879,1107,2116,2633,2638,2776,3093,3993"],[["r",[2,3,3,2,2],[2,3,3,2,2]],"694,1657"],[["r",[3,1,1,3,3],[3,1,1,3,3]],"3928"],[["r",[3,1,1,4,4],[3,1,1,4,4]],"527,2589,2752"],[["r",[3,2,2,2,2],[3,2,2,2,2]],"3881,3946"],[["r",[3,2,2,3,3],[3,2,2,3,3]],"2117"],[["r",[3,2,2,4,4],[3,2,2,4,4]],"2723,2730"],[["r",[3,3,3,2,2],[3,3,3,2,2]],"472,2498,2592,2883,2888,3822,3944"],[["r",[3,3,3,3,3],[3,3,3,3,3]],"728"]]''')
BANK_FILES = [
    'a1le-e0-0RE-recipe.json', 'a1lc-0RE-recipe.json',
    'a1lc-1RB-recipe.json', 'a1lc-1RE-recipe.json',
    'a1lb-0RE-frontier-recipe.json', 'a1lb-1RE-frontier-recipe.json',
]

def sha(data):
    return hashlib.sha256(data).hexdigest()

def bank_codes(x):
    if isinstance(x, str):
        yield from re.findall(r'(?:^|\n)([01][0-9]{2,20})\s+[\d,-]+', x)
    elif isinstance(x, list):
        for item in x:
            yield from bank_codes(item)
    elif isinstance(x, dict):
        for item in x.values():
            yield from bank_codes(item)

def ranges(ids):
    xs = sorted(ids)
    groups = []
    a = b = xs[0]
    for x in xs[1:]:
        if x == b+1:
            b = x
        else:
            groups.append(str(a) if a == b else f'{a}-{b}')
            a = b = x
    groups.append(str(a) if a == b else f'{a}-{b}')
    return ','.join(groups)

def expand(s):
    for part in s.split(','):
        a, *b = map(int, part.split('-'))
        yield from range(a, (b[0] if b else a)+1)

def main():
    out = ROOT / 'e0' / '0LE' / '0RF'
    out.mkdir(parents=True, exist_ok=True)
    for name, src in [('enumerate', 'enumerate_canon.cpp'), ('farbank', 'farbank.cpp')]:
        subprocess.run(['g++', '-std=c++20', '-O3', str(ROOT/src), '-o', str(out/name)], check=True)
    run = subprocess.run([str(out/'enumerate'), PARENT], cwd=out,
                         capture_output=True, text=True, check=True)
    assert 'maxscore=900 n=899 delay=0 table=1RB0LE_1RC0RA_0RD0RE_1LD1LA_0RF0LA_1RAHHH' in run.stdout
    assert sha((out/'open.txt').read_bytes()) == OPEN_SHA
    assert sha((out/'tree.json').read_bytes()) == TREE_SHA
    opens = (out/'open.txt').read_text().splitlines()
    assert len(opens) == len(set(opens)) == 4080
    bank = dict.fromkeys(code for name in BANK_FILES
                         for code in bank_codes(json.loads((ROOT/name).read_text())))
    (out/'bank.txt').write_text('\n'.join(bank)+'\n')
    indexed = ''.join(f'{i} {t.replace("_", "")}\n' for i,t in enumerate(opens))
    far = subprocess.run([str(out/'farbank'), '5', str(out/'bank.txt')],
                         input=indexed, capture_output=True, text=True, check=True)
    groups = defaultdict(list)
    for line in far.stdout.splitlines():
        i, code = line.split()
        groups[code].append(int(i))
    far_groups = '\n'.join(code+' '+ranges(xs) for code,xs in sorted(groups.items()))
    assert sum(map(len, groups.values())) == 3974
    assert sha(far_groups.encode()) == FAR_SHA
    cycles = [dict(id=i, table=opens[i], entry=e, period=k, right=r, boundary=b)
              for i,e,k,r,b in [(708,29,260,True,0),(1856,0,570,False,22),
                                (2424,0,606,False,22),(2677,407,1095,False,22),
                                (2682,463,343,False,10)]]
    assert opens[811] == '1RB0LE_1RC1RF_0RD---_1LD1LA_0RF1RE_0RB0LD'
    spec = dict(parent=PARENT, bound=900, opens=len(opens),
                open_sha256=OPEN_SHA, tree_sha256=TREE_SHA, farGroups=far_groups,
                compactGroups=COMPACT, proofs=[dict(id=811, table=opens[811],
                namespace='BB6.Agent19Raw40.E0RF811')], cycles=cycles,
                modules=['Raw40E0RF811'])
    ids = [i for xs in groups.values() for i in xs] + [
        i for _,s in COMPACT for i in expand(s)] + [811] + [c['id'] for c in cycles]
    assert sorted(ids) == list(range(4080))
    assert len([i for _,s in COMPACT for i in expand(s)]) == 100
    data = json.dumps(spec, separators=(',', ':')).encode()
    assert sha(data) == RECIPE_SHA
    (ROOT/'e0-0LE-0RF-recipe.json.gz.b64').write_text(
        base64.b64encode(gzip.compress(data, mtime=0)).decode()+'\n')
    proof = gzip.decompress(base64.b64decode((ROOT/'Raw40E0RF811.lean.gz.b64').read_text()))
    assert sha(proof) == '3b44f8df7e5c74fafbb293a7d018f725e13368d69d778a4376a02a48e7c89d74'
    (ROOT/'Raw40E0RF811.lean').write_bytes(proof)
    print('Frozen 4080-leaf recipe reconstructed and authenticated.')

if __name__ == '__main__':
    main()
