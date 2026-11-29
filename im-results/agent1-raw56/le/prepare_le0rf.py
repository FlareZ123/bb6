#!/usr/bin/env python3
"""Generate the complete Raw56 E0=0RF source certificate.

Reuse the frozen canonical inventory, unchanged FAR and finite-stack generators,
three checked motif witnesses and Agent11's exact 11552/1286x growth theorems. The original
Lean canonical checker remains the sole coverage proof boundary.
"""
import base64,gzip,hashlib,itertools,json,shutil,subprocess,sys
from pathlib import Path
import prepare_le0ra_partial as p

H=Path(__file__).resolve().parent
ROOT=H.parents[2]
OFF=11397
COUNT=3032
BOUND=7014
PARENT='1RB---_1RC---_0RD---_1LD1LE_0RF0LE_------'
HARD={11552,12323,12861,12862,12863,12870,12874}
MOTIFS=(12323,12870,12874)
HANDWRITTEN={11552:("Raw56LE11552","BB6.Agent11Raw56.LE11552"),
             **{i:("Raw56LE1286x",f"BB6.Agent11Raw56.LE1286x.M{i}") for i in (12861,12862,12863)}}
UNRESOLVED=set()

def main():
    out=Path(sys.argv[1]).resolve()
    out.mkdir(parents=True,exist_ok=True)
    raw=gzip.decompress(base64.b64decode((H/'inventory-79.json.gz.b64').read_text()))
    p.sha(raw,'869a651cebab0b5eda351eb783438e7040237b3412747f3ac6265629b840da6f')
    inv=json.loads(raw)
    assert {i for i in inv['remaining'] if OFF<=i<OFF+COUNT}==HARD

    late=[r for r in inv['late'] if OFF<=r[0]<OFF+COUNT]
    assert len(late)==14 and {r[0] for r in late}=={11507,11600,11602,11603,11605,11607,11610,11611,11612,11613,11614,11615,11618,11620}
    assert all((r[1]=='last' and r[2]<BOUND) or
               (r[1]=='cycle' and r[2]+r[3]<BOUND) for r in late)
    assert not any(OFF<=r[0]<OFF+COUNT for r in inv['sat'])

    extra={i:code for code,ds in inv['fmore'] for i in itertools.accumulate(ds)}
    abstract={i:params for params,ds in inv['abs'] for i in itertools.accumulate(ds)}
    for path,h in [
      (p.CUT,'88d5dfc4994f8bd203fe3f3def5ea90efda86037'),
      (p.FAR,'30cac1862b3b88d7ba596b359a9dc8503163593d'),
      (p.DISC,'8fe2ac5d02e9809ea27904da010833e24b331ad9'),
      (p.BIDFA/'emit_rungram.py','b02ee543248733e282d915bb0c89364451365d35'),
      (p.BIDFA/'FastBiDFA.lean','6d31e7e2f081eac524a9c7bb8bd33e55bc1dfd7f'),
      (H.parent/'emit_rc_rd.py','f770dcc2392571ff373d851813dc568b2c1e8ac7'),
    ]: p.pre.blob(path,h)

    for name,path in [('cut',p.CUT),('farbank',p.FAR)]:
        subprocess.run(['g++','-std=c++20','-O3',str(path),'-o',str(out/name)],check=True)

    stem=out/'0RF'
    subprocess.run([str(out/'cut'),PARENT,'1000','32','6',str(stem)],check=True)
    tf,of,ff=(stem.with_suffix(ext) for ext in ('.json','.open','.far'))
    rows=of.read_text().splitlines()
    assert len(rows)==len(set(rows))==COUNT
    expected={11552:'1RB0RD_1RC---_0RD0RA_1LD1LE_0RF0LE_0LB0LA',
              12861:'1RB1RA_1RC0RB_0RD---_1LD1LE_0RF0LE_1RA0LC',
              12862:'1RB1RA_1RC0RB_0RD---_1LD1LE_0RF0LE_1RA0RD',
              12863:'1RB1RA_1RC0RB_0RD---_1LD1LE_0RF0LE_1RA1LD'}
    assert all(rows[i-OFF]==t for i,t in expected.items())
    print('TREE_SHA256',hashlib.sha256(tf.read_bytes()).hexdigest(),flush=True)
    print('OPEN_SHA256',hashlib.sha256(of.read_bytes()).hexdigest(),flush=True)

    inp=''.join(f"{i} {tab.replace('_','')}\n" for i,tab in enumerate(rows)).encode()
    with ff.open('wb') as stream:
        subprocess.run([str(out/'farbank'),'5'],input=inp,stdout=stream,check=True)
    bf=stem.with_suffix('.bank')
    bf.write_bytes(ff.read_bytes()+''.join(
        f'{i-OFF} {c}\n' for i,c in sorted(extra.items()) if OFF<=i<OFF+COUNT).encode())
    bank={int(i):code for i,code in (line.split() for line in bf.read_text().splitlines())}
    assert len(bank)==len(bf.read_text().splitlines())==2726

    gen=out/'0RFgen'
    gen.mkdir(exist_ok=True)
    sys.path.insert(0,str(p.BIDFA))
    from emit_rungram import emit
    from motif_quotient import minimize

    qs=[dict(id=i-OFF,table=rows[i-OFF],p=param)
        for i,param in sorted(abstract.items()) if OFF<=i<OFF+COUNT]
    assert len(qs)==285
    result=json.loads(subprocess.check_output(
        ['node',str(H/'le_replay.cjs'),str(p.DISC)],input=json.dumps(qs).encode()))
    proven={};mods=[]
    for z in result:
        i=z['id']
        assert z['table']==rows[i] and i not in bank
        mod=f'Raw56LE0RFBiDFA{i}'
        ns=f'BB6.Agent4Raw56.LE0RFBiDFA{i}'
        d,g,states=minimize(z['table'],z['dfa'])
        assert len(states)<=z['states'] and sum(map(len,g))+2<=z['edges']
        text='\n'.join([
          'import FastBiDFA','set_option maxRecDepth 100000','set_option maxHeartbeats 0',
          'namespace '+ns,
          'open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent1NGram BB6.Agent32FastBiDFA',
          emit(i,z['table'],*d,[len(states),sum(map(len,g))+2]),
          'end '+ns,''])
        (gen/(mod+'.lean')).write_text(text)
        proven[i]=ns+f'.M{i}'
        mods.append(mod)

    fullopen=out/'global-le'
    subprocess.run([str(out/'cut'),'1RB---_1RC---_0RD---_1LD1LE_---0LE_------',
                    '1000','32','7',str(fullopen)],check=True)
    p.sha(fullopen.with_suffix('.open').read_bytes(),
          'aba63f28439c707c3343fd4ff53f66717d5924b88b1aa8012947f6039e0da7ef')
    global_rows=fullopen.with_suffix('.open').read_text().splitlines()
    assert rows==global_rows[OFF:OFF+COUNT]
    subprocess.run([sys.executable,str(H/'prepare_motif.py'),
                    str(fullopen.with_suffix('.open')),str(gen),*map(str,MOTIFS)],check=True)
    motifmods=[f'Raw56LEMotif{i}' for i in MOTIFS]
    proven.update({i-OFF:f'BB6.Agent1Raw56.LEMotif.M{i}' for i in MOTIFS})
    for i,(module,namespace) in HANDWRITTEN.items():
        if module not in motifmods:
            shutil.copyfile(H/(module+'.lean'),gen/(module+'.lean'))
            motifmods.append(module)
        proven[i-OFF]=namespace

    lateproof={}
    for r in late:
        i=r[0]-OFF
        if r[1]=='last':
            lateproof[i]=f'.last {r[2]} ({r[3]//2},{str(bool(r[3]%2)).lower()})'
        else:
            assert r[1]=='cycle'
            lateproof[i]=f'.cycle {r[2]} {r[3]} {str(bool(r[4])).lower()} ({r[5]})'

    unresolved={i-OFF for i in UNRESOLVED}
    assert set(bank)|set(proven)|set(lateproof)|unresolved==set(range(COUNT))
    assert len(bank)+len(proven)+len(lateproof)+len(unresolved)==COUNT
    print('CLASSIFICATION',len(bank),len(proven),len(lateproof),len(unresolved),flush=True)

    p.PARENT=PARENT
    p.NS='BB6.Agent4Raw56.LE0RF'
    p.MOD='Raw56LE0RF'
    p.BOUND=BOUND
    maker=p.PartialEmitter(rows,json.loads(tf.read_text()),bank,proven,lateproof,
                           unresolved,gen,mods+motifmods)
    maker.write()
    cover='''import Raw56LE0RFAll
namespace BB6.Agent4Raw56.LE0RF
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47CanonicalFrontier
theorem all_quotient (m : Machine) (hm : TNFQuotientCompatible p m) :
    WeightedBound 7014 m := by
  rcases sound0 m hm with hb | ⟨e,he,_⟩
  · exact hb
  · have hnil : remaining0 = [] := List.length_eq_zero_iff.mp count0
    rw [hnil] at he
    simp at he
theorem cover : Cover (WeightedBound 7014) p := by
  refine .leaf p ?_
  intro m hm
  exact all_quotient m (compatible_quotient hm)
#print axioms all_quotient
#print axioms cover
end BB6.Agent4Raw56.LE0RF
'''
    (gen/'Raw56LE0RFFull.lean').write_text(cover)
    manifest=gen/'manifest.json'
    records=json.loads(manifest.read_text())
    for record in records:
        if record[0] in {m for m,_ in HANDWRITTEN.values()}: record[1]=['SweepPumping']
    records.append(['Raw56LE0RFFull',['Raw56LE0RFAll']])
    manifest.write_text(json.dumps(records,indent=2)+'\n')
    print('MODULES',len(records),flush=True)

if __name__=='__main__':
    main()
