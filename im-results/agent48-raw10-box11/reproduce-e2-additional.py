#!/usr/bin/env python3
"""Reconstruct new E0=2 branch witnesses using fixed recipes, no width search.

Run in the Box11 work directory after extracting e2-branch-tools and
e2-wide-tools, installing exact Box6/Box12 objects and copying scan.py/core
sources. Optional --oneRA-zip is accepted common artifact 15177894575.
"""
import argparse, hashlib, json, pathlib, subprocess, sys, zipfile

P=pathlib.Path
cfg={
  14:(10000,120,{8:[2,True,1,4,5],92:[2,False,3,2,2],95:[3,False],98:[3,False],100:[2,True],103:[3,False],111:[2,False,2,4,3]},
      [([8,25,11,14,17,13,11,13,2,24,20,5],7373),([8,25,11,14,17,13,11,13,2,24,20,24],7139)]),
  15:(1000,37,{4:[3,False],27:[2,False,3,2,2]},[]),
  16:(2000,78,{50:[3,False],51:[3,False],54:[2,True],55:[2,True]},
      [([8,6,11,16,17,13,11,24,2,25,3,4],1278),([8,14,11,16,17,13,11,24,2,17,4,25],1250),([8,25,11,16,17,13,11,24,2,6,19,4],1292)]),
  17:(3000,33,{i:[4,False] for i in [11,12,13,24,28]},
      [([8,22,11,17,17,13,11,13,2,24,20,25],2363)]),
  21:(5000,34,{2:[4,False],17:[2,True,3,2,2]},
      [([8,21,11,21,17,13,11,13,2,25,20,24],4152)]),
}
def run(*args): subprocess.run([str(x) for x in args],check=True)
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()

def setup_sparse(zpath):
    assert sha(zpath)=='bc3f6b70dcadfb1ebe75639b334a21d507dd4637beb1c42a2d18fe2434cc962a'
    expected={
      'OneRASparse2':'4be4c47994bcdf12e82c976940f083966a92c94f8cf37ea2ab0722a82c04a2b6',
      'OneRASparse3':'5c9d82157954388b7efa685be129bdee9c628a1ce72d0e99ce77eba2b9a4c3e7',
      'OneRASparse4':'f800dcfbc8e97a3b8d8fa18bf59183380b736b3b56db5a142b191a6886dea981',
      'OneRASparseBlock2':'30a6ed8b326aa754fba3c8a216d434b5a60cca8d134f21ec2231981354609da3',
      'OneRASparseBlock3':'88ef10670fa600f685ddc75a7ac5c5b3b466713ef5d7bc032635da78b6cc3684',
      'OneRASparseBlock4':'ac6afcfeac0b88706fd5c5bd9c3d3012c143a646d868c256ec0ae393f836685b',
    }
    with zipfile.ZipFile(zpath) as z:
        for k in (2,3,4):
            for m in (f'OneRASparseBlock{k}',f'OneRASparse{k}'):
                p=P(m+'.lean')
                p.write_bytes(z.read('extern/'+p.name).replace(b'import FastThreeHoleAudit\n',b''))
                assert sha(p)==expected[m]
                run('lean','-j1','-o',m+'.olean',p)

def generate(b):
    B,N,exceptions,late=cfg[b]
    run(sys.executable,'scan.py',2,200,b)
    run(sys.executable,'solve_e2.py',b)
    p=P(f'e2b{b}-solve.json')
    d=json.loads(p.read_text())
    for t,n in late:
        assert d['left'].count(t)==1
        d['left'].remove(t)
        d['solved'].append([t,['last',n]])
    assert len(d['left'])==N
    p.write_text(json.dumps(d,separators=(',',':')))
    recipe=[exceptions.get(i,[2,False]) for i in range(N)]
    P(f'e2b{b}-wide.json').write_text(json.dumps(recipe,separators=(',',':'))+'\n')
    run(sys.executable,'e2-wide.py',b)
    for i,w in enumerate(recipe):
        k=w[0];p=P(f'E2B{b}Hard{i}.lean')
        s=p.read_text().replace('import GenericSparseBlock\nimport FARBi',f'import OneRASparse{k}\nimport FARBi' if w[1] else f'import OneRASparse{k}').replace('open BB6.GenericBlock',f'open BB6.Agent48Sparse{k}').replace(f'ActiveData {k-1} ','ActiveData ')
        p.write_text(s)
    ep=P(f'emit_e2_{B}.py');ep.write_text(P('emit_e2.py').read_text().replace('B=1000',f'B={B}'))
    run(sys.executable,ep,b)
    run(sys.executable,'pack-e2.py',b,'Hard',3 if b==17 else 4)
    run(sys.executable,'pack-e2.py',b,'Join',8)
    h=hashlib.sha256()
    for p in sorted(P('.').glob(f'E2B{b}*.lean')):
        h.update(p.name.encode()+b'\0'+p.read_bytes()+b'\0')
    print('SOURCE DIGEST',b,h.hexdigest(),flush=True)

def compile_branch(b):
    p=f'E2B{b}'
    for stage in ('HardPack','Shard','JoinPack'):
        n=len(list(P('.').glob(p+stage+'*.lean')))
        run(sys.executable,'compile_e2.py',p,stage,0,n,2 if stage=='Shard' else 1)
        if stage=='HardPack':
            run('lean','-j1','-o',p+'External.olean',p+'External.lean')
    run('lean','-j1','-o',p+'Cover.olean',p+'Cover.lean')

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('branches',nargs='+',type=int,choices=cfg)
    ap.add_argument('--oneRA-zip')
    ap.add_argument('--compile',action='store_true')
    args=ap.parse_args()
    if args.oneRA_zip:setup_sparse(args.oneRA_zip)
    for b in args.branches:
        generate(b)
        if args.compile:compile_branch(b)
