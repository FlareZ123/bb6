"""Build exact certificates for the two remaining four-hole Raw140 roots.
Only scan these roots; reuse the old manifest for block witnesses.
The proof checker checks every table, branch, and semantic leaf independently.
"""
import base64
import hashlib
import json
from pathlib import Path
import subprocess as sp
import tempfile
import zlib
from generate_four_root import DIR, UP, core, block_module, BLOCK_NS, MANIFEST_HASH

B = 9455594
IDS = [89,90,482,483,484,485,486,592,593,702,776,777,778,1032,1039,1041,1042,1043,1047,1050,1056,1059,1061,1066,1068,1069,1070,1071,1394,1396,1516,1517,1519,1549,1553,1575,5077,5098,5113,6197,6200,10540,10554,10596,10604,10678,10681,10682,10684,10687,10688,10817,10869,10876,10981,10988,10993,10997,11003,11014,11058,11062,11076,11077,11170,11277,11315,11404,11405,11407,11408,11601,11627,13973,14091,14103,14179,14190,14198,14216,14240,14326,14364,14378,14535,14615,14628,14695,14696,14729,14777,14782,14803,14855,14913,14931,14938,14964,14979,14983,14996,15024,15028,15076,15080,15266,15279]
SPECIAL = {
    '1RB---_1RC0LD_1RD0RF_1LB1LE_0RB0RE_1RE0RA':
        '.bounded BB6.Agent15.Raw140482PumpCover.p (.leaf _ (fun m hm => weighted_never 9455594 m (BB6.Agent15.Raw140482PumpCover.never m hm)))',
    '1RB0RE_1RC0RA_1RD0LC_1LE---_1LA1LF_1LA0LC':
        '.bounded BB6.Agent15.Raw140725WideCover.p BB6.Agent15.Raw140725WideCover.cover',
}

def has_special(t):
    return (t[0]=='open' and t[1] in SPECIAL) or (t[0]=='split' and any(map(has_special,t[3])))

def emit(t,far,block):
    if not has_special(t):
        return '.ordinary ('+core.emit(t,far,block).replace('BB6.Agent10Raw140Block',BLOCK_NS)+')'
    if t[0]=='open': return SPECIAL[t[1]]
    assert t[0]=='split' and len(t[3])==24
    return f'.split {t[1]} {core.slot(t[2])} (byGraft [\n'+',\n'.join(emit(c,far,block) for c in t[3])+'\n])'

def main():
    raw=zlib.decompress(base64.b64decode((DIR/'four-root-witnesses.json.zlib.b64').read_text()))
    assert hashlib.sha256(raw).hexdigest()==MANIFEST_HASH
    w=json.loads(raw)
    roster=json.loads((UP/'raw140-residuals.json').read_text())['residuals']
    blockargs={i:ps for ps,ids in w['block_groups'] for i in ids}
    with tempfile.TemporaryDirectory() as td:
        tmp=Path(td)
        sp.run(['g++','-O3','-std=c++20','im-results/agent7-raw49/cut.cpp','-o',str(tmp/'cut')],check=True)
        sp.run(['g++','-O3','-std=c++20','im-results/agent19-raw40-cut/farbank.cpp','-o',str(tmp/'farbank')],check=True)
        rows=[]
        for i in (627,725):
            t=roster[i]; path=tmp/str(i)
            sp.run([str(tmp/'cut'),t,'10000','32','4',str(path)],check=True,stdout=sp.DEVNULL)
            rows.append((i,t,json.loads(path.with_suffix('.json').read_text()),path.with_suffix('.open').read_text().splitlines()))
        opens=sorted({o for _,_,_,os in rows for o in os})
        assert len(opens)==len(IDS)==107
        assert hashlib.sha256(''.join(t+'\n' for t in opens).encode()).hexdigest()=='083962348b7121a01f1e6ad085b5ebe2a219a3c32b36e5315c573307622a6b65'
        tables=dict(zip(IDS,opens))
        assert {tables[482],tables[11407]}==set(SPECIAL)
        blocks={t:i for i,t in tables.items() if i in blockargs}
        seeds=tmp/'seeds'; seeds.write_text('\n'.join(w['seeds'])+'\n')
        payload=''.join(f"{i} {t.replace('_','')}\n" for i,t in tables.items() if t not in SPECIAL and t not in blocks)
        result=sp.run([str(tmp/'farbank'),'5',str(seeds)],input=payload,text=True,capture_output=True,check=True)
        far={tables[int(i)]:c for i,c in (line.split() for line in result.stdout.splitlines())}
        assert set(opens)==set(far)|set(blocks)|set(SPECIAL)
        modules={}
        needed=sorted(blocks.values())
        for start in range(0,len(needed),12):
            ids=needed[start:start+12]; name=f'Raw140FinalFourBlockGroup{start//12:03}'
            header='import BlockFAR\nimport BlockFAR2\nimport RangeCheck\nimport RangeCheck2\nimport ZipThreeHoleAudit\nimport BlockFARBridge\n'
            (DIR/(name+'.lean')).write_text(header+'\n'.join(block_module(i,tables[i],blockargs[i],tmp) for i in ids))
            modules.update({i:name for i in ids})
        for i,t,tree,os in rows:
            imports=''.join(f'import {m}\n' for m in sorted({modules[blocks[o]] for o in os if o in blocks}))
            imports+='import GraftAudit\nimport Raw140482PumpCover\nimport Raw140725WideCover\n'
            codes=[24 if a=='---' else 4*(ord(a[2])-65)+2*int(a[0])+int(a[1]=='R') for a in core.parse(t)]
            body=imports+f'''set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent15Raw140FinalFour.R{i}
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent10ZipAudit
open BB6.Agent50TNFPilot BB6.Agent15GraftAudit
def p : PartialMachine := FAR.fromCodes {codes}
def audit : Graft {B} := {emit(tree,far,blocks)}
theorem root : p initialSlot = some (some ⟨true,true,1⟩) := by decide
theorem nohalt : weightedTNFNoAssignedHalt p := by
  intro s; rcases s with ⟨q,b⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide
theorem checked : graftCheck {B} p audit = true := by decide +kernel
theorem cover : Cover (WeightedBound {B}) p :=
  (certifiedGraft {B} p audit root nohalt checked).toCover
#print axioms cover
end BB6.Agent15Raw140FinalFour.R{i}
'''
            (DIR/f'Raw140FinalFour{i}.lean').write_text(body)
        print('two roots:',len(far),'FAR',len(blocks),'block-FAR',len(SPECIAL),'semantic leaves')

if __name__=='__main__':
    main()
