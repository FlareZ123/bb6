"""Run in recovered Box12/Box6 work directory after generating BankRows."""
import base64, collections, hashlib, json, pathlib, subprocess, sys, zlib
from scan import branch, discover
p=pathlib.Path
raw=zlib.decompress(base64.b64decode(p('sweeps.json.zlib.b64').read_text()))
assert hashlib.sha256(raw).hexdigest()=='47a8425b8148adb8525c8e7035652e205e8c131376b5dca61abf24122ef75909'
p('sweeps-good.json').write_bytes(raw)
sys.path.insert(0,'deps/home/runner/work/bb6/bb6/im-results/agent49-raw10-box6/generated')
from ngram import ngram
r=json.loads(raw);bank=[t for t,s in r if t[3]==13]
c,m,leaves=branch(13,3,200)
assert c=={'split':351,'ray':6312,'last':1574,'halt':351,'open':188}
json.dump(leaves,open('e3b13.json','w'),separators=(',',':'))
res=[];out=[];c=collections.Counter()
for t,w in json.load(open('e3b13.json')):
    if w[0]!='open':continue
    if any(all(a==v or v==25 for a,v in zip(t,u)) for u in bank):c['bank']+=1;continue
    w2=discover(t,1000)
    if w2[0]!='open':out.append((t,w2));c[w2[0]]+=1;continue
    u=[-1 if x==25 else x for x in t]
    for k in range(1,12):
        g=ngram(u,k,cap=20000)
        if g is not None:out.append((t,['ngram',g]));c['ngram']+=1;break
    else:res.append(t)
assert c=={'ngram':163,'bank':22,'ray':1}
assert res==[[8,14,11,13,17,13,11,22,3,5,4,25],[8,14,11,13,17,13,11,22,3,13,4,25]]
json.dump(out,open('e3b13-solved.json','w'),separators=(',',':'));json.dump(res,open('e3b13-res.json','w'))
sys.path.insert(0,'deps/home/runner/work/bb6/bb6/im-results/agent13-block-far')
from generate import generate
for i,t in enumerate(res):
    def tr(x):
        if x==25:return '---'
        x-=1;return f'{x//2%2}{"R" if x%2 else "L"}{chr(65+x//4)}'
    path=p(f'hard13-{i}');generate(''.join(map(tr,t)),path)
    for kind in ['Packed','Proof']:
        f=path/f'HeldBlock{kind}.lean';s=f.read_text().replace('HeldBlockPacked',f'E3B13Hard{i}Packed').replace('BB6BlockFAR.Held',f'BB6BlockFAR.E3B13Hard{i}')
        p(f'E3B13Hard{i}{kind}.lean').write_text(s)
subprocess.run([sys.executable,'emit-e3b13.py'],check=True)
fs=sorted(p('.').glob('E3B13*.lean'));h=hashlib.sha256()
for f in fs:h.update(f.name.encode()+b'\0'+f.read_bytes())
assert len(fs)==37
assert h.hexdigest()=='d660931e7be4780bf42a8ff61b5dce96d6ee89f767c307fa10677e1a17d9f08c'
print('Exact 37-module source digest verified:',h.hexdigest())
