#!/usr/bin/env python3
"""Accept only exact successful original-source OneRE block-leaf artifacts.

The receiving runner regenerates every source byte for comparison before
using the corresponding .olean; the final typed Cover independently binds
all table propositions. No source or object is accepted by filename alone.
"""
import hashlib,json,os,re,subprocess,sys,zipfile
from pathlib import Path

label,source,run_id=sys.argv[1:]
assert label in ('OneREZeroRF','OneREOneLB','OneREOneRD') and run_id.isdigit()
assert re.fullmatch(r'[0-9a-f]{40}',source)
repo='FlareZ123/bb6'
def api(p):
    return json.loads(subprocess.check_output(['gh','api',f'repos/{repo}/{p}']))
run=api(f'actions/runs/{run_id}')
assert run['conclusion']=='success'
assert run['display_title']==f'Raw30 block leaves {label} source={source}'
rows=Path(label+'-blocks.tsv').read_text().splitlines()
want={}
for j,row in enumerate(rows):
    table,*_=row.split()
    mod=f'Raw30{label}Block{j}'
    want[mod]=f'{table} {mod} BB6.Agent32{mod} never'
root=Path('onere-block-inputs')
root.mkdir(exist_ok=True)
got={}
artifacts=api(f'actions/runs/{run_id}/artifacts?per_page=100')['artifacts']
n={'OneREZeroRF':5,'OneREOneLB':8,'OneREOneRD':15}[label]
assert {a['name'] for a in artifacts}=={f'raw30-{label}-block-group-{j}' for j in range(n)}
for a in artifacts:
    assert not a['expired']
    digest=a['digest']
    assert re.fullmatch(r'sha256:[0-9a-f]{64}',digest)
    zpath=root/(str(a['id'])+'.zip')
    with zpath.open('wb') as out:
        subprocess.run(['gh','api',f'repos/{repo}/actions/artifacts/{a["id"]}/zip'],stdout=out,check=True)
    assert 'sha256:'+hashlib.sha256(zpath.read_bytes()).hexdigest()==digest
    with zipfile.ZipFile(zpath) as z:
        lines=z.read('manifest.tsv').decode().splitlines()
        for line in lines:
            _,mod,_,_=line.split()
            assert mod in want and want[mod]==line and mod not in got
            log=z.read(mod[5:]+'.log').decode()
            ns='BB6.Agent32'+mod
            assert re.search(re.escape("'"+ns+".never' depends on axioms: ")+r'\[propext, (Classical.choice, )?Quot.sound\]',log)
            assert not re.search(r'sorryAx|native_decide|error:',log)
            for ext in ('.lean','.olean'):
                data=z.read(mod+ext)
                assert data
                (root/(mod+ext)).write_bytes(data)
            got[mod]=line
    zpath.unlink()
assert got==want
(root/'block-accepted.manifest').write_text(''.join(want[k]+'\n' for k in want))
(root/'receipts.json').write_text(json.dumps({'run':run_id,'source':source,'label':label,'artifacts':[{'id':a['id'],'digest':a['digest']} for a in artifacts]},indent=2)+'\n')
print(f'Accepted exact {label} block source objects: {len(got)}',flush=True)
