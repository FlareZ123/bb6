#!/usr/bin/env python3
"""Reconstruct the pinned E0=1RC canonical frontier with new all-time proofs.

The residuals are explicit: retain every inventory-hard leaf without a checked
nonhalting theorem, plus every late proof exceeding BOUND.  The Lean canonical
checker, not the inventory or search, determines the universal claim.
"""
import base64,gzip,hashlib,itertools,json,subprocess,sys
from pathlib import Path
import prepare_le0ra_partial as p

H=Path(__file__).resolve().parent
ROOT=H.parents[2]
PARENT='1RB---_1RC---_0RD---_1LD1LE_1RC0LE_------'
GLOBAL='1RB---_1RC---_0RD---_1LD1LE_---0LE_------'
BOUND=40000
NS='BB6.Agent11Raw56.LE1RCPartial'
MOD='Raw56LE1RCPartial'
SOLVED={
  22924: ('1RB0RF_1RC0RA_0RD1RA_1LD1LE_1RC0LE_---0RD','BB6.Agent11Raw56.LE22924'),
  22928: ('1RB0RF_1RC1LB_0RD1RA_1LD1LE_1RC0LE_---0RD','BB6.Agent11Raw56.LE22928'),
  22935: ('1RB0RF_1RC1RE_0RD1RA_1LD1LE_1RC0LE_---0RD','BB6.Agent11Raw56.LE22935'),
  22621: ('1RB1RF_1RC0RE_0RD0RA_1LD1LE_1RC0LE_---1RB','BB6.Agent1Raw56.LEMotifQuotient.M22621'),
  22923: ('1RB0RF_1RC0LC_0RD1RA_1LD1LE_1RC0LE_---0RD','BB6.Agent11Raw56.LE22923'),
  22934: ('1RB0RF_1RC1RB_0RD1RA_1LD1LE_1RC0LE_---0RD','BB6.Agent11Raw56.LE22934'),
  22926: ('1RB0RF_1RC0RE_0RD1RA_1LD1LE_1RC0LE_---0RD','BB6.Agent11Raw56.LE22926'),
  22936: ('1RB0RF_1RC1RF_0RD1RA_1LD1LE_1RC0LE_---0RD','BB6.Agent11Raw56.LE22936'),
}
NEW_SOURCE_SHA={
  22924: '46da8468a182fdeae0a57d41b69afba3fd2b68e3c147446a625c5c9b761191c6',
  22928: 'a595cf1fee2a03087238a08a506e6afca62efb5bf33159c75a1de32a8f8bab70',
  22935: '469d77a26f2105115e725556237097e5d801398af0548490ec56e9e350b13c25',
}
OVERRIDES={
  # Strengthen two already-classified 1RC leaves from finite bounds to all-time proofs.
  23040: ('1RB0RD_1RC---_0RD1RF_1LD1LE_1RC0LE_0LA0RA','BB6.Agent4Raw56.LE23040'),
  23042: ('1RB0RD_1RC---_0RD1RF_1LD1LE_1RC0LE_0RD0RA','BB6.Agent11Raw56.LE23042'),
}

def main():
    out=Path(sys.argv[1]).resolve()
    out.mkdir(parents=True,exist_ok=True)
    raw=gzip.decompress(base64.b64decode((H/'inventory-79.json.gz.b64').read_text()))
    p.sha(raw,'869a651cebab0b5eda351eb783438e7040237b3412747f3ac6265629b840da6f')
    inv=json.loads(raw)
    for path,h in [
      (p.CUT,'88d5dfc4994f8bd203fe3f3def5ea90efda86037'),
      (p.FAR,'30cac1862b3b88d7ba596b359a9dc8503163593d'),
      (p.DISC,'8fe2ac5d02e9809ea27904da010833e24b331ad9'),
      (p.BIDFA/'emit_rungram.py','b02ee543248733e282d915bb0c89364451365d35'),
      (H/'motif_quotient.py','0b18dc5d4d1ff403936be087a36e5459f6548286'),
      (H/'prove_motif_transplants.py','03ad2684e8975639d8e9ca23b981a1b6666f4aa1'),
      (H/'motif_spec.json','90519ff818d4ae5f3bf93a9569da09460a6f6ee8'),
      (H/'motif_replay.cjs','0eddadec1bb0de0daae404485e050d788bae502f'),
      (p.BIDFA/'FastBiDFA.lean','6d31e7e2f081eac524a9c7bb8bd33e55bc1dfd7f'),
      (H.parent/'emit_rc_rd.py','f770dcc2392571ff373d851813dc568b2c1e8ac7'),
    ]: p.pre.blob(path,h)
    for name,path in [('cut',p.CUT),('farbank',p.FAR)]:
        subprocess.run(['g++','-std=c++20','-O3',str(path),'-o',str(out/name)],check=True)
    full=out/'global-le'
    subprocess.run([str(out/'cut'),GLOBAL,'1000','32','7',str(full)],check=True)
    p.sha(full.with_suffix('.open').read_bytes(),
          'aba63f28439c707c3343fd4ff53f66717d5924b88b1aa8012947f6039e0da7ef')
    global_rows=full.with_suffix('.open').read_text().splitlines()
    ids=[i for i,t in enumerate(global_rows) if t.split('_')[4][:3]=='1RC']
    assert ids and ids==list(range(ids[0],ids[-1]+1))
    off,count=ids[0],len(ids)
    stem=out/'1RC'
    subprocess.run([str(out/'cut'),PARENT,'1000','32','6',str(stem)],check=True)
    tf,of,ff=(stem.with_suffix(ext) for ext in ('.json','.open','.far'))
    rows=of.read_text().splitlines()
    assert rows==global_rows[off:off+count] and len(rows)==len(set(rows))==count
    print('PARTITION',off,count,hashlib.sha256(tf.read_bytes()).hexdigest(),
          hashlib.sha256(of.read_bytes()).hexdigest(),flush=True)
    hard={i for i in inv['remaining'] if off<=i<off+count}
    assert set(SOLVED)<=hard
    assert all(rows[i-off]==t for i,(t,_) in SOLVED.items())
    extra={i:code for code,ds in inv['fmore'] for i in itertools.accumulate(ds)}
    abstract={i:params for params,ds in inv['abs'] for i in itertools.accumulate(ds)}
    inp=''.join(f"{i} {t.replace('_','')}\n" for i,t in enumerate(rows)).encode()
    with ff.open('wb') as stream:
        subprocess.run([str(out/'farbank'),'5'],input=inp,stdout=stream,check=True)
    bank={int(i):code for i,code in (line.split() for line in ff.read_text().splitlines())}
    assert len(bank)==len(ff.read_text().splitlines())
    for i,code in extra.items():
        if off<=i<off+count:
            assert i-off not in bank
            bank[i-off]=code
    gen=out/'1RCgen'
    gen.mkdir(exist_ok=True)
    # New proofs are stored compressed; materialize exact, locally checked bytes.
    newmods=[]
    for i,digest in NEW_SOURCE_SHA.items():
        mod=f'Raw56LE{i}'
        data=gzip.decompress(base64.b64decode((H/(mod+'.lean.gz.b64')).read_text()))
        p.sha(data,digest)
        (gen/(mod+'.lean')).write_bytes(data)
        newmods.append(mod)
    # Recreate the independently source-accepted 22621 motif certificate from
    # its pinned finite-stack witness; the Lean closure below checks it again.
    motif_dir=out/'motifs'
    subprocess.run([sys.executable,str(H/'prove_motif_transplants.py'),str(motif_dir)],check=True)
    motif_rows=json.loads((motif_dir/'transplants.json').read_text())
    motif_record=next(r for r in motif_rows if r['id']==22621)
    assert motif_record['table']==SOLVED[22621][0]
    assert motif_record['theorem']=='BB6.Agent1Raw56.LEMotif.M22621.never'
    motifmod='Raw56LEMotif22621'
    wrappermod='Raw56LEMotif22621Quotient'
    (gen/(motifmod+'.lean')).write_text((motif_dir/(motifmod+'.lean')).read_text())
    (gen/(wrappermod+'.lean')).write_text((H/(wrappermod+'.lean')).read_text())
    motifmods=[motifmod,wrappermod]
    sys.path.insert(0,str(p.BIDFA))
    from motif_quotient import minimize
    sys.path.insert(0,str(ROOT/'im-results/agent11-raw56-radix'))
    from emit_radix import emit as radix_emit
    override_ids=set(OVERRIDES)
    qs=[dict(id=i-off,table=rows[i-off],p=params)
        for i,params in sorted(abstract.items())
        if off<=i<off+count and i not in override_ids]
    result=json.loads(subprocess.check_output(
        ['node',str(H/'le_replay.cjs'),str(p.DISC)],input=json.dumps(qs).encode()))
    assert {z['id'] for z in result}=={z['id'] for z in qs}
    proven={};mods=[]
    for z in result:
        i=z['id']
        assert z['table']==rows[i] and i not in bank
        mod=f'Raw56LE1RCBiDFA{i}'
        ns=f'BB6.Agent11Raw56.LE1RCBiDFA{i}.M{i}'
        d,g,states=minimize(z['table'],z['dfa'])
        assert len(states)<=z['states'] and sum(map(len,g))+2<=z['edges']
        assert radix_emit(z['table'],*d,gen/(mod+'.lean'),ns)==(len(states),sum(map(len,g))+2)
        proven[i]=ns
        mods.append(mod)
    assert not (set(proven)&{i-off for i in SOLVED})
    proven.update({i-off:ns for i,(_,ns) in SOLVED.items()})
    lateproof={}
    for row in inv['late']:
        i=row[0]-off
        if not 0<=i<count: continue
        if row[1]=='last':
            if row[2]<BOUND:
                lateproof[i]=f'.last {row[2]} ({row[3]//2},{str(bool(row[3]%2)).lower()})'
        elif row[1]=='cycle':
            if row[2]+row[3]<BOUND:
                lateproof[i]=f'.cycle {row[2]} {row[3]} {str(bool(row[4])).lower()} ({row[5]})'
        else: raise ValueError(row)
    for i,(table,ns) in OVERRIDES.items():
        assert off<=i<off+count, (i,off,count)
        local=i-off
        assert rows[local]==table, (i,rows[local],table)
        bank.pop(local,None)
        lateproof.pop(local,None)
        proven[local]=ns
    closed=set(bank)|set(proven)|set(lateproof)
    assert len(closed)==len(bank)+len(proven)+len(lateproof)
    unresolved=set(range(count))-closed
    assert {i-off for i in hard-set(SOLVED)-set(OVERRIDES)}<=unresolved
    print('CLASSIFICATION',len(bank),len(proven),len(lateproof),len(unresolved),flush=True)
    for i in sorted(unresolved): print('RESIDUAL',i+off,rows[i],flush=True)
    p.PARENT=PARENT
    p.NS=NS
    p.MOD=MOD
    p.BOUND=BOUND
    maker=p.PartialEmitter(rows,json.loads(tf.read_text()),bank,proven,lateproof,
                           unresolved,gen,mods+newmods+motifmods+['Raw56LE22936','Raw56LE22923',
                           'Raw56LE23040','Raw56LE24607','Raw56LE23042Adapter'])
    maker.write()
    n=len(unresolved)
    (gen/'Raw56LE1RCPartialFrontier.lean').write_text(f"""import {MOD}All
namespace {NS}
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47CanonicalFrontier
abbrev remaining := remaining{n}
theorem residual_count : remaining.length = {n} := count{n}
theorem sound (m : Machine) (hm : TNFQuotientCompatible p m) :
    WeightedBound {BOUND} m ∨ ∃ e ∈ remaining, TNFQuotientCompatible e.2 m :=
  sound{n} m hm
#print axioms sound
#print axioms residual_count
end {NS}
""")
    manifest=gen/'manifest.json'
    records=json.loads(manifest.read_text())
    records=[[name, ['RadixBiDFA'] if name in mods else
              ['FastBiDFA'] if name == motifmod else
              ['Raw56LEMotif22621','WeightedTNFQueueOrbit'] if name == wrappermod else
              ['Raw56LEStutterCover'] if name in newmods else
              ['Raw56LE1RCTransfer'] if name=='Raw56LE22936' else
              ['Raw56LE22934'] if name=='Raw56LE22923' else
              ['Raw56LEStutter'] if name in ('Raw56LE23040','Raw56LE24607') else
              ['Raw56LE24607'] if name=='Raw56LE23042Adapter' else imports]
             for name,imports in records]
    records.append(['Raw56LE1RCPartialFrontier',[MOD+'All']])
    manifest.write_text(json.dumps(records,indent=2)+'\n')

if __name__=='__main__':
    main()
