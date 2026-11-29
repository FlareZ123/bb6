#!/usr/bin/env python3
"""Crop the exact F344 bridge-zero input, or emit its arbitrary-tail endpoint proof.
The crop is a witness; the kernel-checked Good theorem verifies all reads, exits,
contents and costs independently of the empirical head-range observation.
"""
import argparse,json,re
from pathlib import Path

def bools(w):return '['+','.join('true' if b=='1' else 'false' for b in w)+']'
def goal(prefixes,phase):
    s=prefixes.read_text();p=re.compile(r'^theorem phase'+str(phase)+r'_prefix[^\n]*\n    Exec [^\n]+ (\(⟨[^\n]+⟩ : Z0\)) := by$',re.M)
    m=p.findall(s);assert len(m)==1,phase;return m[0]

def crop(meta,base,width):
    assert width>0 and width&(width-1)==0 and 0<=base<=meta['width']-width
    assert base<=meta['start_h']<base+width and base<=meta['end_h']<base+width
    w,W=meta['start_word'],meta['end_word'];assert len(w)==len(W)==meta['width']
    assert w[:base]==W[:base] and w[base+width:]==W[base+width:]
    return (width,meta['start_q'],meta['start_h']-base,w[base:base+width],meta['end_q'],meta['end_h']-base,W[base:base+width],meta['steps'])

def main():
    p=argparse.ArgumentParser();p.add_argument('metadata',type=Path);p.add_argument('output',type=Path);p.add_argument('--base',type=int,default=1691);p.add_argument('--width',type=int,default=512);p.add_argument('--dag',type=Path);p.add_argument('--prefixes',type=Path);a=p.parse_args();m=json.loads(a.metadata.read_text())
    n,q,h,w,Q,H,W,k=crop(m,a.base,a.width)
    if a.dag is None:
        a.output.write_text(f'{n} {h} {q} {k} {w}\n');return
    assert a.prefixes is not None and n==512 and k==34674122
    rows=a.dag.read_text().splitlines();last=rows[-1].split();nn,qq,hh,ww,QQ,HH,WW,kk,c,*refs=last;assert (int(nn),int(qq),int(hh),ww,int(QQ),int(HH),WW,int(kk))==(n,q,h,w,Q,H,W,k) and int(c)==len(refs)
    # The root is the last row; the width-level index counts preceding nodes of that width.
    idx=sum(int(x.split(' ',1)[0])==n for x in rows)-1
    L=m['start_word'][:a.base][::-1].rstrip('0');R=m['start_word'][a.base+n:].rstrip('0')
    src=f'''import Phase0Calls
import Phase1Calls
import PhasePrefixes
import AnchorPadding
import HierCroppedBridge0W512

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent50F344Finite
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent7F344Controller BB6.Agent50HierBlock

def phase0_preEvent (t : List Bool) : Z0 := {goal(a.prefixes,0)}
def croppedBridge0Summary : Summary := ⟨⟨{q},{h+1},{int(w[::-1],2)}⟩,⟨{Q},{H+1},{int(W[::-1],2)}⟩,{k}⟩
def croppedBridge0L : List Bool := {bools(L)}
def croppedBridge0R : List Bool := {bools(R)}
theorem cropped_bridge0_good : Good table {n} croppedBridge0Summary :=
  BB6.Agent50HierBlock.CroppedBridge0.bankGood{n} {idx} croppedBridge0Summary (by decide)
theorem cropped_bridge0_exec : Exec (cfg {n} croppedBridge0Summary.a croppedBridge0L croppedBridge0R)
    (cfg {n} croppedBridge0Summary.b croppedBridge0L croppedBridge0R) :=
  ⟨{k},by decide,cropped_bridge0_good croppedBridge0L croppedBridge0R⟩
theorem bridge0_entry : EqExec (phase0_preEvent Phase0.finalBits) (frontB 1 Phase1.initialBits) :=
  eqExec_padding
    (zeq_of_pad_eq (cfg {n} croppedBridge0Summary.a croppedBridge0L croppedBridge0R) (phase0_preEvent Phase0.finalBits) rfl (by decide) (by decide))
    (zeq_of_pad_eq (cfg {n} croppedBridge0Summary.b croppedBridge0L croppedBridge0R) (frontB 1 Phase1.initialBits) rfl (by decide) (by decide))
    (exec_eq cropped_bridge0_exec)

#print axioms cropped_bridge0_good
#print axioms bridge0_entry
end BB6.Agent50F344Finite
''';a.output.write_text(src)
if __name__=='__main__':main()
