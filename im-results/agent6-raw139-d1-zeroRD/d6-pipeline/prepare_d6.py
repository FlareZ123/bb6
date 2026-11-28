"""Generate the D0=6 C1 subtrees from discovered certificates.

The source kernel rechecks every leaf and every first-hole partition.
This generator treats previously compiled late-hole Covers as explicit leaves.
"""
from pathlib import Path
import json, os, re, subprocess, sys

BASE = Path(__file__).resolve().parent
ROOT = Path(sys.argv[1]).resolve()
CODES = list(map(int,sys.argv[2:]))

def run(*args):
    subprocess.run(args,check=True,cwd=BASE)

def prepare(c):
    work=ROOT/f'd6c{c}'; src=work/'src'; src.mkdir(exist_ok=True)
    ns=f'D6C{c}'; B=20000 if c in (15,17,19) else 3000
    batch=2
    # Exceptional Covers are attached at the original leaf, with exact table equality.
    extra = {17:{99:('BB6.Agent6D1SixGrowth.p','(BB6.Agent6D1SixGrowth.cover 20000)'),155:('FAR.fromCodes [7,24,11,20,14,17,6,13,12,11,8,24]','D6Late17.cover')},19:{578:('FAR.fromCodes [7,24,11,8,14,19,6,13,4,21,3,24]','D6Late19.cover')}}.get(c,{})
    # Parse recipes by ID; preserve the original complete tree and only replace O leaves.
    recipes={}
    for line in (work/'recipes.tsv').read_text().splitlines():
        a=line.split(); recipes[int(a[0])]=a[1:]
    datafile=work/'certs.jsonl'
    if not datafile.exists():
        with open(work/'recipes-proof.tsv','w') as f:
            for i,a in recipes.items():
                if a[0]!='open':f.write(str(i)+' '+' '.join(a)+'\n')
        with open(datafile,'w') as f:
            subprocess.run([BASE/'strong_emit',work/'recipes-proof.tsv'],check=True,stdout=f)
    certs=[json.loads(l) for l in datafile.open()]
    assert all(a[0]!='open' or i in extra for i,a in recipes.items())
    ordinary=[x for x in certs if x['type'] in ('ng','block')]
    with open(work/'certs-proof.jsonl','w') as f:
        for x in ordinary:f.write(json.dumps(x,separators=(',',':'))+'\n')
    late=json.loads((work/'late.json').read_text())
    late.update({str(i):f'EXTRA{i}' for i in extra})
    (work/'late-proof.json').write_text(json.dumps(late))
    table={x['id']:x for x in certs}
    with open(work/'tree-proof.txt','w') as f:
        for line in (work/f'tree-6-{c}.txt').open():
            if line.startswith('O '):
                i=int(line.split()[1])
                if str(i) not in late:
                    x=table[i]
                    if x['type']=='hole':
                        n,s,*_=x['witness']; assert x['p'].count(24)==1 and n+6<=B
                        line=f'L {n} {s}\n'
                    elif x['type']=='cycle':
                        e,k,r,b,*_=x['witness']; line=f'C {e} {k} {r} {b}\n'
            f.write(line)
    run(sys.executable,BASE/'emit_lean.py',work/'certs-proof.jsonl',src,str(batch),ns)
    run(sys.executable,BASE/'gen_tree_bound.py',work/'tree-proof.txt',src,'384','6',str(c),str(batch),work/'late-proof.json',str(B))
    run(sys.executable,BASE/'group_chunks.py',src,ns,'4')
    # Patch all group source to use packed transition tables; the kernel checks
    # equality to FAR.fromCodes at each chunk root, not a trusted encoding.
    for p in src.glob(f'{ns}Group*.lean'):
        s=p.read_text().replace('import D1PackedTree','import D1PackedTable')
        def repl(m):
            B,table,cut,t=m.groups(); code=sum(v<<(5*i) for i,v in enumerate(map(int,table[1:-1].split(','))))
            return f'BB6.Agent6D1PackedTable.cover {B} {table} {code} {cut} {t} (by decide)'
        s=re.sub(r'BB6\.Agent6D1PackedTree\.cover (\d+) (\[[\d,]+\]) (\d+) (t\d+)',repl,s)
        for i,(pterm,proof) in extra.items():
            old=f'BB6.Agent6D1Late.EXTRA{i}p BB6.Agent6D1Late.EXTRA{i}cover'
            if old in s:
                s=s.replace(old,f'({pterm}) {proof}')
                mod='D1SixGrowth' if i==99 else ('D6Late17' if i==155 else 'D6Late19')
                s='import '+mod+'\n'+s
        p.write_text(s)
    print('prepared',ns,'bound',B,'ordinary banks',len(ordinary),flush=True)

for c in CODES:prepare(c)
