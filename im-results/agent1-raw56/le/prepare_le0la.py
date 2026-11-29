#!/usr/bin/env python3
"""Generate the complete Raw56 E0=0LA source certificate.

Reuse the frozen canonical inventory, unchanged FAR and finite-stack generators,
four motif witnesses, two affine growth proofs and six compressed exact late queries. The original
Lean canonical checker remains the sole coverage proof boundary.
"""
import base64,gzip,hashlib,itertools,json,re,shutil,subprocess,sys
from pathlib import Path
import prepare_le0ra_partial as p

H=Path(__file__).resolve().parent
ROOT=H.parents[2]
OFF=0
COUNT=1800
BOUND=9000000000
PARENT='1RB---_1RC---_0RD---_1LD1LE_0LA0LE_------'
HARD={592,593,594,595,597,603,652,828,860,1589,1590,1591}
MOTIFS=(652,1589,1590,1591)
UNRESOLVED={592,593,594,595,597,603}  # discharged by compressed weighted Covers

class ScopedEmitter(p.PartialEmitter):
    """Preserve certificate terms while importing only witnesses used by each leaf part."""
    def __init__(self,*args,proof_modules,**kwargs):
        super().__init__(*args,**kwargs)
        self.proof_modules=proof_modules
        self.seen=set()

    def emit(self,module,imports,lines):
        base=p.MOD+'Base'
        if module==base:
            assert imports==['Raw40Nores',*self.leafmods]
            imports=['Raw40Nores']
        elif imports==[base]:
            body='\n'.join(lines)
            matches=re.findall(r'\.proven\s+([\w.]+)\.table\s+\1\.never\b',body)
            assert len(matches)==body.count('.proven '),module
            self.seen.update(matches)
            imports=[base,*sorted({self.proof_modules[n] for n in matches})]
        super().emit(module,imports,lines)

def write_shard_plan(gen,records,count=4):
    by_name=dict(records)
    assert len(by_name)==len(records)
    base='Raw56LE0LABase'
    roots=[m for m,deps in records if m.startswith('Raw56LE0LAPart') and base in deps]
    assert roots and by_name[base]==['Raw40Nores']
    roots.append('Raw56LE0LALate')
    sizes={f.stem:f.stat().st_size for f in gen.glob('*.lean')}
    def weight(m):
        return sizes[m]+sum(sizes.get(d,0) for d in set(by_name[m]))
    groups=[[] for _ in range(count)]
    loads=[0]*count
    for m in sorted(roots,key=lambda m:(-weight(m),m)):
        i=min(range(count),key=lambda i:(loads[i],i))
        groups[i].append(m)
        loads[i]+=weight(m)
    assert all(groups)
    assert sorted(m for group in groups for m in group)==sorted(roots)
    reached=set()
    def visit(m):
        if m in reached or m not in by_name:
            return
        reached.add(m)
        for d in by_name[m]:
            visit(d)
    visit('Raw56LE0LAFull')
    assert set(roots)<=reached
    assert all(m in reached for m in sizes if m.startswith('Raw56LE0LA'))
    plan={'groups':groups,'loads':loads,
          'source_hashes':{f.name:hashlib.sha256(f.read_bytes()).hexdigest()
                           for f in sorted(gen.glob('*.lean'))}}
    (gen/'shards.json').write_text(json.dumps(plan,indent=2)+'\n')
    print('SHARD_ROOTS',list(map(len,groups)),'WEIGHTS',loads,flush=True)

def main():
    out=Path(sys.argv[1]).resolve()
    out.mkdir(parents=True,exist_ok=True)
    raw=gzip.decompress(base64.b64decode((H/'inventory-79.json.gz.b64').read_text()))
    p.sha(raw,'869a651cebab0b5eda351eb783438e7040237b3412747f3ac6265629b840da6f')
    inv=json.loads(raw)
    assert {i for i in inv['remaining'] if OFF<=i<OFF+COUNT}==HARD

    late=[r for r in inv['late'] if OFF<=r[0]<OFF+COUNT]
    assert len(late)==19 and {r[0] for r in late}=={426,509,511,583,591,596,599,601,602,604,605,668,669,670,689,871,884,1640,1717}
    assert all((r[1]=='last' and r[2]<BOUND) or
               (r[1]=='cycle' and r[2]+r[3]<BOUND) for r in late)
    assert not any(OFF<=r[0]<OFF+COUNT for r in inv['sat'])

    extra={i:code for code,ds in inv['fmore'] for i in itertools.accumulate(ds)}
    abstract={i:params for params,ds in inv['abs'] for i in itertools.accumulate(ds)}
    for path,h in [
      (p.CUT,'88d5dfc4994f8bd203fe3f3def5ea90efda86037'),
      (p.FAR,'30cac1862b3b88d7ba596b359a9dc8503163593d'),
      (p.DISC,'8fe2ac5d02e9809ea27904da010833e24b331ad9'),
      # The only change from e11a06c is the addition of unused emit_sharded.
      (p.BIDFA/'emit_rungram.py','b02ee543248733e282d915bb0c89364451365d35'),
      (p.BIDFA/'FastBiDFA.lean','6d31e7e2f081eac524a9c7bb8bd33e55bc1dfd7f'),
      (H.parent/'emit_rc_rd.py','f6753bf0e6368a66eadb148d5df61d491068e54a'),
    ]: p.pre.blob(path,h)

    for name,path in [('cut',p.CUT),('farbank',p.FAR)]:
        subprocess.run(['g++','-std=c++20','-O3',str(path),'-o',str(out/name)],check=True)

    stem=out/'0LA'
    subprocess.run([str(out/'cut'),PARENT,'1000','32','6',str(stem)],check=True)
    tf,of,ff=(stem.with_suffix(ext) for ext in ('.json','.open','.far'))
    rows=of.read_text().splitlines()
    assert len(rows)==len(set(rows))==COUNT
    expected={i:'1RB0RD_1RC---_0RD0RF_1LD1LE_0LA0LE_'+f+'0RA'
              for i,f in [(592,'0LD'),(593,'0LE'),(594,'0LF'),(595,'0RC'),(597,'0RE'),(603,'1RC')]}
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
    assert len(bank)==len(bf.read_text().splitlines())==1532

    gen=out/'0LAgen'
    gen.mkdir(exist_ok=True)
    sys.path.insert(0,str(p.BIDFA))
    from motif_quotient import minimize
    sys.path.insert(0,str(ROOT/'im-results/agent11-raw56-radix'))
    from emit_radix import emit as radix_emit

    qs=[dict(id=i-OFF,table=rows[i-OFF],p=param)
        for i,param in sorted(abstract.items()) if OFF<=i<OFF+COUNT]
    assert len(qs)==237
    result=json.loads(subprocess.check_output(
        ['node',str(H/'le_replay.cjs'),str(p.DISC)],input=json.dumps(qs).encode()))
    proven={};mods=[];proof_modules={}
    for z in result:
        i=z['id']
        assert z['table']==rows[i] and i not in bank
        mod=f'Raw56LE0LABiDFA{i}'
        ns=f'BB6.Agent4Raw56.LE0LABiDFA{i}'
        d,g,states=minimize(z['table'],z['dfa'])
        assert len(states)<=z['states'] and sum(map(len,g))+2<=z['edges']
        assert radix_emit(z['table'],*d,gen/(mod+'.lean'),ns+f'.M{i}') == (len(states),sum(map(len,g))+2)
        proven[i]=ns+f'.M{i}'
        proof_modules[proven[i]]=mod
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
    proof_modules.update({proven[i-OFF]:f'Raw56LEMotif{i}' for i in MOTIFS})
    subprocess.run([sys.executable,str(H/'prepare_le0la_growth.py'),str(fullopen.with_suffix('.open')),
                    str(gen/'Raw56LE0LAGrowth.lean')],check=True)
    motifmods.append('Raw56LE0LAGrowth')
    proven.update({i-OFF:f'BB6.Agent4Raw56.LE0LAGrowth.M{i}' for i in (828,860)})
    proof_modules.update({proven[i-OFF]:'Raw56LE0LAGrowth' for i in (828,860)})
    for m in ('Raw56LE0LAMacro','Raw56LE0LAReplay','Raw56LE0LALate'):
        shutil.copyfile(H/(m+'.lean'),gen/(m+'.lean'))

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
    p.NS='BB6.Agent4Raw56.LE0LA'
    p.MOD='Raw56LE0LA'
    p.BOUND=BOUND
    maker=ScopedEmitter(rows,json.loads(tf.read_text()),bank,proven,lateproof,
                         unresolved,gen,mods+motifmods,proof_modules=proof_modules)
    maker.write()
    assert maker.seen==set(proof_modules)
    cover='''import Raw56LE0LAAll
import Raw56LE0LALate
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent4Raw56.LE0LA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47CanonicalFrontier
open BB6.Agent31FourHoleRoster BB6.Agent4Raw56.LE0LALate

def lateTables : List PartialMachine := [M592.p,M593.p,M594.p,M595.p,M597.p,M603.p]
theorem late_bound (q : PartialMachine) (hq : q ∈ lateTables)
    (m : Machine) (hm : compatible q m) : WeightedBound 9000000000 m := by
  simp only [lateTables,List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  · exact M592.bound m hm
  · exact M593.bound m hm
  · exact M594.bound m hm
  · exact M595.bound m hm
  · exact M597.bound m hm
  · exact M603.bound m hm

theorem late_root (q : PartialMachine) (hq : q ∈ lateTables) :
    q initialSlot = some (some ⟨true,true,1⟩) := by
  simp only [lateTables,List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem residuals_covered : remaining6.all (fun e => lateTables.any (fun q => sameTable e.2 q)) = true := by decide

theorem all_quotient (m : Machine) (hm : TNFQuotientCompatible p m) : WeightedBound 9000000000 m := by
  rcases sound6 m hm with hb | ⟨e,he,hq⟩
  · exact hb
  · have h := List.all_eq_true.mp residuals_covered e he
    obtain ⟨q,hqmem,heq⟩ := List.any_eq_true.mp h
    have hc : TNFQuotientCompatible q m := sameTable_sound heq ▸ hq
    exact quotientSafe (late_root q hqmem) (late_bound q hqmem) m hc

theorem cover : Cover (WeightedBound 9000000000) p := .leaf p (fun m hm => all_quotient m (compatible_quotient hm))
#print axioms residuals_covered
#print axioms all_quotient
#print axioms cover
end BB6.Agent4Raw56.LE0LA
'''
    (gen/'Raw56LE0LAFull.lean').write_text(cover)
    manifest=gen/'manifest.json'
    records=json.loads(manifest.read_text())
    for record in records:
        if record[0] in mods: record[1]=['RadixBiDFA']
        if record[0]=='Raw56LE0LAGrowth': record[1]=['SweepPumping']
    records.insert(0,['RadixBiDFA',['NGramCertificate']])
    records.extend([['Raw56LE0LAMacro',['SweepPumping','CanonicalPartial']],
                    ['Raw56LE0LAReplay',['Raw56LE0LAMacro']],['Raw56LE0LALate',['Raw56LE0LAReplay']],
                    ['Raw56LE0LAFull',['Raw56LE0LAAll','Raw56LE0LALate']]])
    manifest.write_text(json.dumps(records,indent=2)+'\n')
    write_shard_plan(gen,records)
    print('MODULES',len(records),flush=True)

if __name__=='__main__':
    main()
