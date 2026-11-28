#!/usr/bin/env python3
"""Reconstruct and authenticate the frozen Raw40 A1=0LE E0=1RE recipe."""
import base64, gzip, json, subprocess
from collections import defaultdict
from prepare_e0rf_recipe import ROOT, BANK_FILES, bank_codes, sha, ranges, expand
PARENT = '1RB0LE_1RC---_0RD---_1LD1LA_1RE---_------'
OPEN_SHA = '461f6fa4722d4d041230d2635122cce5bbd0e93a82f0ef39d73e30199c7702b3'
TREE_SHA = 'c0bad077f7a6b2d1c7e3a3742dbe7c2b5d4f5532cfb7b3e33a36199ef9948a13'
FAR_SHA = '5ecd2a4f6639cb5b06f5c59a0d5c8f2a2738e1ac55a77970c7f479bcaf1946f1'
RECIPE_SHA = 'bb98f360536b32636fe7638c1f91a47f721f5d361cd252de1a3048ee93ef7597'
COMPACT = json.loads('''[[["l",[1,1,1,1,4,4],[1,1,1,1,4,4]],"1016,1174,1283,1296"],[["l",[1,2,1,1,4,4],[1,2,1,1,4,4]],"822-823,825-826,852,869,999,1013-1014,1017,1302"],[["l",[1,2,2,2,4,4],[1,2,2,2,4,4]],"868"],[["l",[1,3,1,1,4,4],[1,3,1,1,4,4]],"870"],[["l",[2,2,1,1,4,4],[2,2,1,1,4,4]],"234"],[["l",[4,2,1,1,4,4],[4,2,1,1,4,4]],"1024"],[["n",[4],[4]],"104,572,581,1289"],[["n",[5],[5]],"120,123,188,190,219,224,249,252,260,267,1029,1128,1445"],[["n",[6],[6]],"143,1176,1431-1432,1694"],[["n",[7],[7]],"96,122,151-152"],[["r",[1,1,1,3,3],[1,1,1,3,3]],"596"],[["r",[1,3,3,2,2],[1,3,3,2,2]],"1962"],[["r",[2,1,1,2,2],[2,1,1,2,2]],"253,723,734-735,1372,1691,1698,1705"],[["r",[2,1,1,3,3],[2,1,1,3,3]],"2,4-5,40,72-74,106-108,128,130-134,206,220,236-237,256,277-278,291-292,311,420,508,573-575,606,1035"],[["r",[2,1,1,4,4],[2,1,1,4,4]],"92,95,141,146-147,176-177,186-187,189,197,201,203,211,230,580,1785,1852"],[["r",[2,2,2,2,2],[2,2,2,2,2]],"321,410,455,724-726,1193,1617,1625"],[["r",[2,2,2,3,3],[2,2,2,3,3]],"129,135,233,303,309,1031-1033,1119-1120,1433-1438,1452-1454,1456,1757,2006"],[["r",[2,2,2,4,4],[2,2,2,4,4]],"139"],[["r",[2,3,3,2,2],[2,3,3,2,2]],"36,379,1175,1236,1585"],[["r",[2,3,3,3,3],[2,3,3,3,3]],"3"],[["r",[2,3,3,4,4],[2,3,3,4,4]],"75,1352"],[["r",[3,1,1,2,2],[3,1,1,2,2]],"840,853,1094-1098,1144,1424"],[["r",[3,1,1,3,3],[3,1,1,3,3]],"1788"],[["r",[3,1,1,4,4],[3,1,1,4,4]],"179,245,373"],[["r",[3,1,1,5,5],[3,1,1,5,5]],"180"],[["r",[3,3,3,2,2],[3,3,3,2,2]],"242,320,381,1161"],[["r",[3,3,3,3,3],[3,3,3,3,3]],"1758"],[["r",[3,3,3,4,4],[3,3,3,4,4]],"157,1170,1336"],[["r",[4,1,1,2,2],[4,1,1,2,2]],"159,169-170,172-173"],[["r",[4,1,1,3,3],[4,1,1,3,3]],"83"],[["r",[4,1,1,4,4],[4,1,1,4,4]],"704"],[["r",[4,1,1,5,5],[4,1,1,5,5]],"181"],[["r",[4,2,2,2,2],[4,2,2,2,2]],"160,163"],[["r",[4,2,2,3,3],[4,2,2,3,3]],"601"],[["r",[4,2,2,4,4],[4,2,2,4,4]],"1248"]]''')

def main():
    out = ROOT / 'e0' / '0LE' / '1RE'
    out.mkdir(parents=True, exist_ok=True)
    for name, src in [('enumerate', 'enumerate_canon.cpp'), ('farbank', 'farbank.cpp')]:
        subprocess.run(['g++', '-std=c++20', '-O3', str(ROOT/src), '-o', str(out/name)], check=True)
    run = subprocess.run([str(out/'enumerate'), PARENT], cwd=out,
                         capture_output=True, text=True, check=True)
    assert sha((out/'open.txt').read_bytes()) == OPEN_SHA
    assert sha((out/'tree.json').read_bytes()) == TREE_SHA
    opens = (out/'open.txt').read_text().splitlines()
    assert len(opens) == len(set(opens)) == 2048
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
    assert sum(map(len, groups.values())) == 1865
    assert sha(far_groups.encode()) == FAR_SHA
    assert opens[174] == '1RB0LE_1RC0LD_0RD1RA_1LD1LA_1RE0LF_---0RB'
    late = [
        dict(id=1116, table='1RB0LE_1RC1LB_0RD0RF_1LD1LA_1RE1LB_---0RD', n=9244, slot=10, delay=0),
        dict(id=1370, table='1RB0LE_1RC1LB_0RD0RF_1LD1LA_1RE1LF_---0RD', n=9474, slot=10, delay=0),
    ]
    assert all(opens[v['id']] == v['table'] for v in late)
    spec = dict(parent=PARENT, bound=9475, opens=len(opens),
                open_sha256=OPEN_SHA, tree_sha256=TREE_SHA, farGroups=far_groups,
                compactGroups=COMPACT, proofs=[dict(id=174, table=opens[174],
                namespace='BB6.Agent19Raw40.E0RE174')], cycles=[], late=late,
                modules=['Raw40E0RE174'])
    ids = [i for xs in groups.values() for i in xs] + [
        i for _,s in COMPACT for i in expand(s)] + [174, 1116, 1370]
    assert sorted(ids) == list(range(2048))
    data = json.dumps(spec, separators=(',', ':')).encode()
    assert sha(data) == RECIPE_SHA
    (ROOT/'e0-0LE-1RE-recipe.json.gz.b64').write_text(
        base64.b64encode(gzip.compress(data, mtime=0)).decode()+'\n')
    print('Frozen 2048-leaf recipe reconstructed and authenticated.')

if __name__ == '__main__':
    main()
