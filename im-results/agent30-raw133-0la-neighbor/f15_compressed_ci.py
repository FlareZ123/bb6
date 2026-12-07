#!/usr/bin/env python3
"""Resume only the three F15 S19S10 long prefixes, then exact parent join."""
import re,sys,time,subprocess
from pathlib import Path
import f15_resume_ci as r
from f15_compress_prefix import rewrite
f=r.f
original_fetch=f.fetch
def fetch_retry(key,dest):
    for delay in (0,5,10,30,60):
        if delay:time.sleep(delay)
        try:return original_fetch(key,dest)
        except subprocess.CalledProcessError as e:
            if delay==60:raise
            print('RETRY',key,e,flush=True)
f.fetch=fetch_retry
f.pins.update({
  "f15-resume-0":[16042030659,"5396bc23ef48676beb7963c80a4027b4dff6c9662748873ed8b88d8ad4837fb9"],
  "f15-resume-1":[16041825689,"d918ffbf0b0e9a96a6b5e4f9c97e40691fd0a0f1f309cbf5568a5ee411fd020d"],
  "f15-resume-3":[16040738139,"de3c50786fa9a87712e1a00ec2caed656f3aa1480420415ed83fb9201c320c96"],
  "f15-resume-4":[16041800803,"575441114243433bc3c914509a80d39770311cafc660c0a52190305ffd1b7c19"],
  "f15-resume-5":[16040679962,"f513710e4f6acb333085b5b3aea045494977e91a588a8c2fb1732106cd2b9742"],
  "f15-resume-6":[16040174632,"c5f0abe91cbf81e0117294eda2bb063049b55016f8dc1a37bd12984a72d3917f"],
  "f15-resumed-child-18":[16041965261,"f98ca4eb8849562a959eb0184cb50ca108e9baff7faa08d2c7d75e6e4b1f2339"],
})
original=r.source
directory=f.SRC/"22"
part=directory/"Raw133A10F15X22Kid22S19Part2.lean"
def source():
    plan=original()
    rewrite(part)
    return plan
r.source=source
f.source=source
def long(i):
    source()
    m=re.findall(r"^import (F15Long"+i+r"Part\d+)$",part.read_text(),re.M)
    assert len(m)==1,m
    inputs=f.TMP/"inputs"
    f.fetch("f15-prep-22",inputs/"prep")
    f.compile([directory/(m[0]+".lean")],inputs,[directory,f.HERE],
              ["BB6.Agent10Raw133F15X22.long"+i+"Safe"],jobs=1)
def missing():
    source()
    inputs=Path("/tmp/f15-stage")
    f.fetch("f15-prep-22",inputs/"prep")
    names=["BB6.Agent10Raw133F15X22."+m for m in re.findall(r"^#print axioms (\w+)$",part.read_text(),re.M)]
    f.compile([part],inputs,[directory,f.HERE],names,jobs=1)
def child():
    stage=Path("/tmp/f15-stage")
    for group in (0,1,3,4,5,6):
        key="f15-resume-"+str(group)
        f.fetch(key,stage/key)
    r.child("22")
def parent():
    stage=Path("/tmp/f15-stage")
    f.fetch("f15-resumed-child-18",stage/"child18")
    f.parent()
if __name__=="__main__":
    globals()[sys.argv[1]](*sys.argv[2:])
