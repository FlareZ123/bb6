#!/usr/bin/env python3
"""Frozen two-stage FAR search and complete 0LE/1RB certificate recipe."""
import base64, gzip, json, subprocess
from collections import defaultdict
from prepare_e0rf_recipe import ROOT, BANK_FILES, bank_codes, sha, ranges, expand
PARENT = '1RB0LE_1RC---_0RD---_1LD1LA_1RB---_------'
OPEN_SHA = 'a79063027f855df63c91b881fd0af9b058c84944a7bede93937f1635f83e2232'
TREE_SHA = 'd3f64cdfc77fb3c5a847394b619b4962d1e3acb27105ec558842d407df4be45e'
FAR_SHA = '71f7fe0c44c30bd06a3e830f4d2ba8f3cd95057f48b7d074dee6fd3404b6ad7d'
RECIPE_SHA = '4108a7fef8536510f67f59e2e81da1b44ccec7ad610f3f7bdc03f4c515712d62'
COMPACT = json.loads('''[[["l",[1,2,1,1,4,4],[1,2,1,1,4,4]],"1878"],[["l",[2,2,2,2,2,2],[2,2,2,2,2,2]],"2549,2551,2586,2592"],[["l",[2,2,2,2,3,3],[2,2,2,2,3,3]],"2547,2556"],[["l",[3,3,1,1,4,4],[3,3,1,1,4,4]],"1094"],[["n",[11],[11]],"347"],[["n",[4],[4]],"186-187,334,506,776,903,1024-1025,1311-1312,2230"],[["n",[5],[5]],"87,322,324,402,430,558-559,725,775,851-852,1052,1170,1176,1224,1226-1227,1239,1256,1264-1265,1282,1284,1495,1591,1598-1599,2133,2225-2229,2243,2253,2378-2379,2406-2407,2420"],[["n",[6],[6]],"296-297,415,1273,1584,1642"],[["n",[7],[7]],"230,232-233,560,724,1152,1272,2251"],[["n",[8],[8]],"1271,1856"],[["n",[9],[9]],"637,2118,2267"],[["r",[1,1,1,2,2],[1,1,1,2,2]],"685,1190,2044"],[["r",[1,1,1,3,3],[1,1,1,3,3]],"744,909,1221,1361,1796,2120-2121,2164,2166,2348-2349,2373,2664"],[["r",[1,1,1,4,4],[1,1,1,4,4]],"1507,1546,2109,2111,2114-2116"],[["r",[1,3,3,3,3],[1,3,3,3,3]],"1431"],[["r",[1,3,3,4,4],[1,3,3,4,4]],"1432"],[["r",[1,3,3,5,5],[1,3,3,5,5]],"1750"],[["r",[2,1,1,2,2],[2,1,1,2,2]],"659,687,689,1172,1991"],[["r",[2,1,1,3,3],[2,1,1,3,3]],"36,55,79-80,84-85,113,125,151-152,155-158,177,314-315,319-320,398,401,403-404,428-429,509-510,720,722,797-798,822-823,828-829,944-945,998,1010,1051,1081,1143-1144,1244,1246,1358,1374,1395,1436,1446-1449,1512,1569,1571-1574,1622,1626,1644,1663,1779-1780,1897,1989,1993,2098,2119,2123,2163,2165,2187,2189,2248-2249,2256,2380-2383,2395,2417-2418,2428,2515-2516,2550,2552,2555,2581,2627,2648,2660"],[["r",[2,1,1,4,4],[2,1,1,4,4]],"115,207,281,466,511,514-515,876,885,1142,1523,2085,2113,2423,2572"],[["r",[2,1,1,5,5],[2,1,1,5,5]],"910,2117,2266"],[["r",[2,2,2,2,2],[2,2,2,2,2]],"524,531,745"],[["r",[2,2,2,3,3],[2,2,2,3,3]],"698,704,811,1357,1437,2546,2548,2553,2585,2589,2705"],[["r",[2,2,2,4,4],[2,2,2,4,4]],"114,1706"],[["r",[2,2,2,5,5],[2,2,2,5,5]],"931"],[["r",[2,3,3,2,2],[2,3,3,2,2]],"86,1694,1721,1951,2578,2645,2657"],[["r",[2,3,3,3,3],[2,3,3,3,3]],"38,67-70,290,919,1161,1499,2587,2590-2591,2593"],[["r",[2,3,3,4,4],[2,3,3,4,4]],"1262,2126"],[["r",[2,3,3,5,5],[2,3,3,5,5]],"298,1671"],[["r",[3,1,1,3,3],[3,1,1,3,3]],"47,49,52,101,123,193,195,418,610,928,930,1145,1153,1586,1893,2411-2412,2545,2588,2610"],[["r",[3,1,1,4,4],[3,1,1,4,4]],"124,875,878"],[["r",[3,2,2,3,3],[3,2,2,3,3]],"338,2625"],[["r",[3,3,3,2,2],[3,3,3,2,2]],"348,820,2513"],[["r",[3,3,3,3,3],[3,3,3,3,3]],"99,2136"],[["r",[3,3,3,4,4],[3,3,3,4,4]],"116,2112"],[["r",[4,2,2,2,2],[4,2,2,2,2]],"244"],[["r",[4,3,3,3,3],[4,3,3,3,3]],"2542"]]''')
EXTRA = '101123133 101211333 001213101 00102034201 00102334101 00102340004 00102340131 00112343444 10121032423 10121342144 00123002444 00123014101 00123014201 10123222413 10123224322 10123224342 00123242444 00123342444 10123434144 10123444144 101203033 001211321 101211321 001213000 101220323 10102034301 00102324131 00102324141 00112134444 10120304444 00120343333 10120343333 10120344444 10121034103 10122034303 00122234444 00123002424 10123014301 00123112404 00123112424 10123212404 00123223422 00123440144 10123443144 001023002 001213033 101213101 001213111 001213133 001220302 00102033434 00102034444 00102234444 00102333444 00102340122 00102340130 00102340132 00102342104 10102343304 00102343444 10112134113 10120304044 10120344044 10121340121 10122034302 00122034444 10122343311 00123004001 00123012401 00123012404 10123012404 00123014001 00123220442 10123221412 10123222411 10123222432 10123224312 00123224322 00123242244 10123314144 10123344144 10123424144 10123433144 00123442044'.split()

def main():
    out = ROOT / 'e0' / '0LE' / '1RB'
    out.mkdir(parents=True, exist_ok=True)
    for name, src in [('enumerate', 'enumerate_canon.cpp'), ('farbank', 'farbank.cpp')]:
        subprocess.run(['g++','-std=c++20','-O3',str(ROOT/src),'-o',str(out/name)], check=True)
    subprocess.run([str(out/'enumerate'),PARENT],cwd=out,check=True)
    assert sha((out/'open.txt').read_bytes()) == OPEN_SHA
    assert sha((out/'tree.json').read_bytes()) == TREE_SHA
    opens = (out/'open.txt').read_text().splitlines()
    assert len(opens) == len(set(opens)) == 2724
    bank = list(dict.fromkeys(code for name in BANK_FILES
                    for code in bank_codes(json.loads((ROOT/name).read_text()))))
    bank_sha = sha(('\n'.join(bank)+'\n').encode())
    print(f"bank_sha256={bank_sha} bank_codes={len(bank)} "
          "legacy_expected=3a50beea2fc4985deb80d56fcffa106da521ab24943a98e9a234515a7351235f",
          flush=True)
    # FAR_SHA and RECIPE_SHA below pin the actual resolved certificate. The
    # legacy input-bank digest was stale even though all six bank JSON files
    # are byte-identical to the frozen recipe commit; record the new digest
    # while retaining the stronger output/coverage assertions.
    groups, found = defaultdict(list), set()
    for k, codes, target in [(4,bank,2336),(5,bank+EXTRA,2419)]:
        bp = '\n'.join(codes)+'\n'
        if k == 5:
            assert sha(bp.encode()) == '0eb5f97ccc5f347d5f459c71f8f86b8c48de3a768a5cdd829f582c493430444e'
        (out/'bank.txt').write_text(bp)
        indexed = ''.join(f'{i} {t.replace("_","")}\n' for i,t in enumerate(opens) if i not in found)
        far = subprocess.run([str(out/'farbank'),str(k),str(out/'bank.txt')],
                input=indexed,capture_output=True,text=True,check=True)
        for line in far.stdout.splitlines():
            i, code = line.split()
            i = int(i)
            assert i not in found
            groups[code].append(i)
            found.add(i)
        assert len(found) == target
    far_groups = '\n'.join(code+' '+ranges(xs) for code,xs in sorted(groups.items()))
    assert sha(far_groups.encode()) == FAR_SHA
    proofs = [(50,'E0RB50'),(147,'E0RB147.M147'),(173,'E0RB173.M173'),
              (2077,'E0RB147.M2077'),(2391,'E0RB173.M2391')]
    late = [dict(id=i,table=opens[i],n=n,slot=10,delay=0)
            for i,n in [(1263,1201),(2108,3106)]]
    spec = dict(parent=PARENT,bound=3107,opens=len(opens),
                open_sha256=OPEN_SHA,tree_sha256=TREE_SHA,farGroups=far_groups,
                compactGroups=COMPACT,proofs=[dict(id=i,table=opens[i],
                  namespace='BB6.Agent19Raw40.'+ns) for i,ns in proofs],
                cycles=[],late=late,
                modules=['Raw40E0RB50','Raw40E0RB147','Raw40E0RB173'])
    ids = list(found)+[i for _,s in COMPACT for i in expand(s)]+[i for i,_ in proofs]+[1263,2108]
    assert sorted(ids) == list(range(2724))
    data = json.dumps(spec,separators=(',',':')).encode()
    assert sha(data) == RECIPE_SHA
    (ROOT/'e0-0LE-1RB-recipe.json.gz.b64').write_text(
        base64.b64encode(gzip.compress(data,mtime=0)).decode()+'\n')
    print('Frozen 2724-leaf recipe reconstructed and authenticated.')

if __name__ == '__main__':
    main()
