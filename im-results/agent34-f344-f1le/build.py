#!/usr/bin/env python3
"""Generate the exact LE431 proof and the F1=0LE cut from its sibling's source."""
import sys,pathlib,subprocess,hashlib
here=pathlib.Path(__file__).resolve().parent
lf=here.parent/'agent34-f344-f1lf'
out=pathlib.Path(sys.argv[1]).resolve(); data=pathlib.Path(sys.argv[2]).resolve(); tools=pathlib.Path(sys.argv[3]).resolve()
out.mkdir(exist_ok=True,parents=True);data.mkdir(exist_ok=True,parents=True)
def sha(path,digest):assert hashlib.sha256(path.read_bytes()).hexdigest()==digest,path
s=(lf/'F1LF140.lean').read_text().replace('Agent34F344F1.Counter','Agent34F344F1.LE431').replace('[7,9,0,24,14,15,18,3,23,20,11,20]','[7,9,0,24,14,15,18,3,23,16,14,16]').replace('⟨5,','⟨4,')
(out/'F1LE431.lean').write_text(s)
sha(out/'F1LE431.lean','8ff95848229bce1a8f768d3d302d1290bad5cc8f57cd948045dce65ab3ce79ac')
(out/'F1LE410.lean').write_bytes((here/'F1LE410.lean').read_bytes())
sha(out/'F1LE410.lean','6fa8a18e5c53614e2f1fbabcbbd90bc86b64787570b7ca507c5259cbe8554d76')
subprocess.run([str(tools/'discover'),'1RB0RC0LA---1LD---1LE---1RF------0LE','6','1000','5','-','-',str(data/'0LE')],check=True)
rows=(data/'0LE.open').read_text().splitlines()
assert len(rows)==650 and rows[410]=='1RB0RC0LA---1LD1RD1LE1RA1RF0LE0RC0LE' and rows[431]=='1RB0RC0LA---1LD1RD1LE1RA1RF0LE1LD0LE'
(data/'unknown.tsv').write_text(''.join(f'{i} {x}\n' for i,x in enumerate(rows)))
with (data/'unknown.tsv').open() as f,(data/'ngram.tsv').open('w') as g,(data/'misses.tsv').open('w') as h:
 subprocess.run([str(tools/'ngram'),'10'],stdin=f,stdout=g,stderr=h,check=True)
with (data/'misses.tsv').open() as f,(data/'run.tsv').open('w') as g,(data/'runmiss.tsv').open('w') as h:
 subprocess.run([sys.executable,str(tools/'run42.py')],stdin=f,stdout=g,stderr=h,check=True)
assert [line.split() for line in (data/'runmiss.tsv').read_text().splitlines()]==[['410',rows[410]],['431',rows[431]]]
for name,digest in {
 '0LE.tsv':'bf6a9b7208f34a03edc9d8aa17fda1c54e3aef9a8c60b213d944cc3891ec62d2',
 'unknown.tsv':'80531ca3cea41494b403415a860902a10f535f8b22e914856fae34fa82cb3300',
 'ngram.tsv':'e2c7676a40061027897681bff8c704b309733d55e930eda0318c6c287fe17657',
 'run.tsv':'a285ed653d7294cc191e79a156d7f6686308edcbdaccd2c7344f0a0a36721c41'
}.items():sha(data/name,digest)
s=(lf/'emit.py').read_text().replace('F1=0LF','F1=0LE').replace('F1LFCert','F1LECert').replace('F1LFTree','F1LETree').replace('F1LForder','F1LEorder').replace('F1LFlevels','F1LElevels').replace('import F1LF140\\n','import F1LE410\\n').replace('set(certs)|{140}==set(range(len(ids))) and len(ids)==414','set(certs)|{410,431}==set(range(len(ids))) and len(ids)==650').replace("if i==140:return '.bounded Counter.table 0 (fun m hm => weighted_never 0 m (Counter.never m hm))',0","if i in (410,431):return f'.bounded LE{i}.table 0 (fun m hm => weighted_never 0 m (LE{i}.never m hm))',0").replace("(data/'0LF.tsv')","(data/'0LE.tsv')").replace("1RB0RC0LA---1LD---1LE---1RF------0LF","1RB0RC0LA---1LD---1LE---1RF------0LE").replace("240,'F1LF'","240,'F1LE'")
s=s.replace("ns='BB6.Agent34F344F1'","ns='BB6.Agent34F344F1.LE'").replace('open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6.Agent1Raw133 BB6.Agent50TNFPilot BB6.Agent34F344F0','open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6.Agent1Raw133 BB6.Agent50TNFPilot BB6.Agent34F344F0 BB6.Agent34F344F1')
(out/'emitLE.py').write_text(s)
sha(out/'emitLE.py','5fd43014e40a7096bd7163a6593ba57275a947e65d369ba78d1b2a2e78542bab')
subprocess.run([sys.executable,str(out/'emitLE.py'),str(out),str(data),str(tools)],check=True)
sha(out/'F1LE.lean','1520c1632d555101b5f5f4241c18da4ceef921296e9982ea8fe41e4cad6f6b06')
