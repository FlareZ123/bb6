#!/usr/bin/env python3
"""Replay frozen 0LB witnesses and generate the factored source ledger."""
import base64,gzip,hashlib,json,subprocess,sys
from pathlib import Path
from compose_lb_codes import emit,ROSTER_HASH
HERE=Path(__file__).resolve().parent

def run(*args,stdout=None):
    subprocess.run([str(x) for x in args],check=True,stdout=stdout)

def prepare(roster,hits,work,gen):
    assert hashlib.sha256(roster.read_bytes()).hexdigest()==ROSTER_HASH
    assert len(hits.read_text().splitlines())==833
    work.mkdir(parents=True,exist_ok=True);gen.mkdir(parents=True,exist_ok=True)
    raw=gzip.decompress(base64.b64decode((HERE/'first-bank.json.gz.b64').read_text()))
    assert hashlib.sha256(raw).hexdigest()=='d641782fec0605a14792d2f7106dd88c2754fc86b9db37f22bbef5a4bf9d39f3'
    (work/'emit_sweep.py').write_text(json.loads(raw)['emit_sweep.py'])
    (work/'emit_far.py').write_bytes((HERE/'emit_far.py').read_bytes())
    py=sys.executable
    run(py,HERE/'emit_far.py',hits,gen,16,'Raw54ZeroLBCegis')
    with (work/'sweep.jsonl').open('w') as f:
        run(py,HERE/'replay_zero_lb_sweep.py',roster,stdout=f)
    run(py,work/'emit_sweep.py',work/'sweep.jsonl',gen,12,'Raw54ZeroLBSweep')
    run(py,HERE/'replay_zero_lb_stack.py',roster,gen)
    run(py,HERE/'split_large_stack.py',gen/'Raw54ZeroLBStack0125.lean',gen,256)
    run(py,HERE/'replay_zero_lb_finite.py',roster,gen)
    emit(roster,gen)

if __name__=='__main__':
    prepare(*(Path(s).resolve() for s in sys.argv[1:5]))
