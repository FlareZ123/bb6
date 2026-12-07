"""Direct all-completion first-hole audit. Discovery is untrusted; Lean checks
every split, last-row reduction, simulation witness and abstract certificate."""
from pathlib import Path
import json, os, shutil, sys, importlib.util, subprocess
from replay_cylinder import HERE,BASE,BRANCH,call,HARD_D14V17,HARD_D14V18
from pack_shards import Shard, pack_shards

SCAN_MAIN=r'''
uint64_t counts[5]={},mass[5]={};int maxhalt=0;
ofstream out("directtree.txt"),openout("open-1.txt");
uint64_t weight(const T&t){uint64_t m=1;for(int v:t)if(v<0)m*=25;return m;}
void visit(T t){
 int holes=0,last=-1;bool halt=false;
 for(int i=0;i<12;i++){if(t[i]<0){holes++;last=i;}if(t[i]==0)halt=true;}
 if(holes==1&&!halt){out<<"l "<<last<<'\n';counts[4]++;t[last]=0;visit(t);mass[4]+=24;return;}
 auto z=trace(t);
 switch(z.kind){
  case HOLE:
    out<<"b "<<z.s<<'\n';counts[3]++;
    for(int v=0;v<=24;v++){auto c=t;c[z.s]=v;visit(c);}break;
  case HALT:
    out<<"h "<<z.n<<'\n';counts[0]++;mass[0]+=weight(t);maxhalt=max(maxhalt,z.n);break;
  case CYCLE: case SIDE:
    out<<"c "<<z.n<<' '<<z.period<<' '<<z.right<<' '<<z.edge<<'\n';
    counts[1]++;mass[1]+=weight(t);break;
  case OPEN:
    out<<"o";for(int v:t){out<<' '<<v;openout<<v<<' ';}
    out<<'\n';openout<<'\n';counts[2]++;mass[2]+=weight(t);break;
 }
}
int main(int argc,char**argv){
 assert(argc==4);int d=atoi(argv[1]),slot=atoi(argv[2]),v=atoi(argv[3]);
 T root{8,-1,11,-1,1,13,d,-1,-1,-1,-1,-1};root[slot]=v;
 visit(root);uint64_t sum=0;
 for(int i=0;i<5;i++){sum+=mass[i];cerr<<i<<":"<<counts[i]<<"/"<<mass[i]<<" ";}
 cerr<<"total "<<sum<<" max live "<<maxhalt<<'\n';assert(sum==weight(root));
}
'''

def run_direct(args):
    d,v,B=args.d0,args.second,args.bound
    slot={2:3,3:3,4:3,12:1,14:7,16:7,17:8,18:8,19:8,20:8}[d]
    fixed=[8,-1,11,-1,1,13,d,-1,-1,-1,-1,-1];fixed[slot]=v;root=tuple(fixed)
    family=f'Box33D{d}V{v}';ns=f'BB6.Agent13.{family}'
    out=HERE/'generated'/family
    work=Path(args.work or f'/tmp/direct-{family}').resolve()
    work.mkdir(parents=True,exist_ok=True)
    os.chdir(work)
    for p in work.glob('long*.json'):p.unlink()
    sources={
        'scan':(BASE/'scan.cpp').read_text().split('int main(',1)[0]+SCAN_MAIN,
        'classify':(BASE/'classify.cpp').read_text().replace('if(i!=6||v!=9)','').replace('if(x.s==target)','if(t[x.s]<=0)'),
        'rle_scan':(BRANCH/'rle_scan.cpp').read_text().replace('s==target||t[s]==0','t[s]<=0').replace('if(lo==0)','if(t[x.s]<=0)'),
    }
    for name,src in sources.items():
        p=work/(name+'.cpp');p.write_text(src)
        call('g++','-O3','-std=c++17',p,'-o',work/name)
    call(work/'scan',d,slot,v);call(work/'classify',-1)
    sys.path[:0]=[str(BASE),str(BRANCH)]
    import finish,greedy
    from domain_lag_rle import run
    pending=[tuple(map(int,l.split())) for l in open('hard-1.txt') if l.strip()]
    late={};opens=[]
    def replace(t,i,a):return t[:i]+(a,)+t[i+1:]
    while pending:
        t=pending.pop()
        if t.count(-1)==1 and 0 not in t:
            i=t.index(-1);late[t]=('last',i);pending.append(replace(t,i,0));continue
        z=finish.trace_long(t,limit=16384,cycle_limit=2048)
        if z[0]=='hole':
            s=z[2];late[t]=('hole',s);pending.extend(replace(t,s,a) for a in range(25));continue
        if z[0]=='halt':assert z[1]+6<=B,(t,z)
        if z[0]=='open':opens.append(t)
        late[t]=z
    Path('rlestart-1.txt').write_text(''.join(' '.join(map(str,t))+'\n' for t in opens))
    call(work/'rle_scan',-1)
    known,source={(14,17):(HARD_D14V17,'Box33D14Source'),(14,18):(HARD_D14V18,'Box33D14V18Source')}.get((d,v),({},None))
    cycles={}
    late_fixed={}
    known_specs={}
    if (d,v)==(17,12):
        # Restore the two hash-pinned macro-language proofs before source discovery.
        call(sys.executable,HERE/'unpack_i_relay.py')
        call(sys.executable,HERE/'unpack_i_invariant.py')
        call(sys.executable,HERE/'unpack_d_macro.py')
        known[(8,24,11,18,1,13,17,3,12,0,4,21)]='v12macroI'
        known_specs['v12macroI']=('Box33D17V12ISource','BB6.Agent13.Box33D17V12I','')
        known[(8,24,11,8,1,13,17,18,12,5,2,0)]='v12macroD'
        known_specs['v12macroD']=('Box33D17V12DSource','BB6.Agent13.Box33D17V12D','')
        for file,mod in [('d17v12-bank.json','Box33D17V12Bank'),('d17v12-bank-extra.json','Box33D17V12BankExtra')]:
            for i,record in json.loads((HERE/file).read_text()).items():
                nm=f'v12bank{i}';known[tuple(record['machine'])]=nm
                known_specs[nm]=(mod,f'BB6.Agent13.{mod}.M{i}','')
        for i,t,b in [(4,[8,24,11,6,1,13,17,17,12,11,4,0],False),(9,[8,24,11,20,1,13,17,21,12,0,4,11],True)]:
            nm=f'v12unary{i}';known[tuple(t)]=nm
            known_specs[nm]=('Box33D17V12Unary','BB6.Agent13.Box33D17V12Unary.Triple',f' {str(b).lower()}')
        for i,t in [(5,[8,24,11,4,1,13,17,10,12,0,4,14]),(7,[8,24,11,1,1,13,17,10,12,0,4,14]),(8,[8,24,11,21,1,13,17,10,12,0,4,14])]:
            nm=f'v12unary{i}';known[tuple(t)]=nm
            known_specs[nm]=('Box33D17V12Unary','BB6.Agent13.Box33D17V12Unary.Quint',f' .m{i}')
        known[(8,3,11,22,1,13,17,11,12,0,4,22)]='v12m0'
        known_specs['v12m0']=('Box33D17V12M0','BB6.Agent13.Box33D17V12M0','')
    if (d,v)==(17,16):
        bank=json.loads((HERE/'d17v16-bank.json').read_text())
        for i,record in bank.items():
            nm=f'v16bank{i}';known[tuple(record['machine'])]=nm
            known_specs[nm]=('Box33D17V16Bank',f'BB6.Agent13.Box33D17V16Bank.M{i}','')
        for b,t in [(False,[8,19,11,14,1,13,17,14,16,23,3,0]),(True,[8,23,11,14,1,13,17,14,16,3,19,0])]:
            nm=f'v16counter{int(b)}';known[tuple(t)]=nm
            known_specs[nm]=('Box33D17V16Counters','BB6.Agent13.Box33D17V16Counters',f' {str(b).lower()}')
        known[(8,0,11,24,1,13,17,7,16,20,1,22)]='v16sweep'
        known_specs['v16sweep']=('Box33D17V16Sweep','BB6.Agent13.Box33D17V16Sweep','')
    if (d,v)==(18,2):
        for i,(t,mod,qual) in enumerate([
            ((8,4,11,23,1,13,18,17,2,9,0,7),'Box33D18V2Prefix','BB6.Agent13.Box33D18V2Prefix'),
            ((8,23,11,20,1,13,18,13,2,4,3,0),'Box33D18V2Block5','BB6.Agent13.Box33D18V2Block5.M1'),
            ((8,24,11,6,1,13,18,19,2,9,4,0),'Box33D18V2Pump','BB6.Agent13.Box33D18V2Pump.M2'),
        ]):
            nm=f'v18v2m{i}';known[t]=nm;known_specs[nm]=(mod,qual,'')
    if (d,v)==(18,3):
        known[(8,1,11,24,1,13,18,0,3,18,20,23)]='v18v3m0'
        known_specs['v18v3m0']=('Box33D18V3M0','BB6.Agent13.Box33D18V3M0',' .m')
        known[(8,4,11,22,1,13,18,9,3,0,19,14)]='v18v3m2'
        known_specs['v18v3m2']=('Box33D18V3M2','BB6.Agent13.Box33D18V3M2','')
    if (d,v)==(18,12):
        # Two exact base-four counter leaves are already source proved.
        for i,(b,t) in enumerate([
            (False,[8,4,11,24,1,13,18,13,12,0,11,20]),
            (True, [8,4,11,24,1,13,18,13,12,0,15,20]),
        ]):
            nm=f'v18v12counter{i}'
            known[tuple(t)]=nm
            known_specs[nm]=(
                'Box33D18V12QuadCounter',
                'BB6.Agent13.Box33D18V12QuadCounter',
                f' {str(b).lower()}')
        # Four finite-word counters and the left-growing regular-language invariant.
        for variant,t in [
            ('ternaryD',[8,24,11,17,1,13,18,13,12,15,4,0]),
            ('ternaryC',[8,24,11,17,1,13,18,13,12,11,4,0]),
            ('quadB',[8,15,11,20,1,13,18,13,12,24,8,0]),
            ('quadA',[8,15,11,20,1,13,18,13,12,24,4,0]),
        ]:
            nm=f'v18v12{variant}'
            known[tuple(t)]=nm
            known_specs[nm]=('Box33D18V12CounterFamily','BB6.Agent13.Box33D18V12CounterFamily',f' .{variant}')
        nm='v18v12left'
        known[(8,24,11,18,1,13,18,3,12,0,4,21)]=nm
        known_specs[nm]=('Box33D18V12LeftCounter','BB6.Agent13.Box33D18V12LeftCounter','')
    if (d,v)==(18,22):
        for i,t in [
            (14,[8,16,11,0,1,13,18,24,22,17,19,4]),
            (16,[8,0,11,24,1,13,18,19,22,12,15,4]),
            (17,[8,0,11,24,1,13,18,19,22,12,11,4]),
            (18,[8,0,11,24,1,13,18,17,22,17,19,4]),
            (19,[8,0,11,24,1,13,18,17,22,9,19,4]),
        ]:
            nm=f'v18v22m{i}';known[tuple(t)]=nm
            mod='Box33D18V22Counter'
            known_specs[nm]=(mod,f'BB6.Agent13.{mod}',f' .m{i}')
        # Source-checked shared radix-four families (2026-11-30).
        for i,t,suffix in [
            (2,[8,9,11,20,1,13,18,11,22,0,4,24],'M2'),
            (5,[8,0,11,20,1,13,18,13,22,4,5,18],'LeftRadix'),
            (6,[8,0,11,20,1,13,18,9,22,4,5,18],'LeftRadix'),
            (8,[8,1,11,13,1,13,18,24,22,0,3,16],'QuadRadix'),
            (9,[8,1,11,3,1,13,18,24,22,0,3,16],'QuadRadix'),
            (11,[8,9,11,7,1,13,18,24,22,0,3,14],'QuadRadix'),
            (13,[8,22,11,4,1,13,18,15,22,9,0,6],'M13'),
            (15,[8,0,11,16,1,13,18,24,22,7,9,4],'SextRadix'),
            (20,[8,0,11,24,1,13,18,13,22,9,15,4],'ResetRadix'),
            (21,[8,0,11,24,1,13,18,13,22,3,15,4],'ResetRadix'),
        ]:
            nm=f'v18v22m{i}';known[tuple(t)]=nm
            mod='Box33D18V22'+suffix
            known_specs[nm]=(mod,f'BB6.Agent13.{mod}',f' .m{i}')
        late_fixed[(8,15,11,7,1,13,18,6,22,0,8,24)]=('halt',25926)
    if (d,v)==(18,23):
        for i,t in [
            (6,[8,0,11,24,1,13,18,13,23,6,15,4]),
            (8,[8,0,11,20,1,13,18,13,23,4,6,13]),
            (14,[8,16,11,0,1,13,18,20,23,4,2,21]),
        ]:
            nm=f'v18v23m{i}';known[tuple(t)]=nm
            mod='Box33D18V23Counter'
            known_specs[nm]=(mod,f'BB6.Agent13.{mod}',f' .m{i}')
        known[(8,16,11,0,1,13,18,20,23,4,18,21)]='v18v23m1'
        known_specs['v18v23m1']=('Box33D18V23Last','BB6.Agent13.Box33D18V23Last','')
    if (d,v)==(18,21):
        for i,t in enumerate([
            [8,0,11,24,1,13,18,13,21,2,15,4],
            [8,19,11,6,1,13,18,19,21,7,4,0],
            [8,19,11,6,1,13,18,12,21,7,4,0],
            [8,20,11,4,1,13,18,10,21,16,4,0],
            [8,24,11,4,1,13,18,10,21,0,3,14],
            [8,20,11,4,1,13,18,10,21,14,3,0],
            [8,0,11,20,1,13,18,13,21,4,2,17],
            [8,0,11,20,1,13,18,13,21,4,2,10],
            [8,0,11,20,1,13,18,13,21,4,2,8],
        ]):
            nm=f'v18v21m{i}';known[tuple(t)]=nm
            suffix='Blocks' if i in (1,2) else 'Unary' if i in (3,4,5) else 'Counter'
            mod='Box33D18V21'+suffix
            known_specs[nm]=(mod,f'BB6.Agent13.{mod}',f' .m{i}')
    if (d,v)==(18,16):
        for i,t in enumerate([[8,18,11,7,1,13,18,4,16,22,0,10],[8,20,11,7,1,13,18,4,16,24,0,10],[8,22,11,7,1,13,18,4,16,10,0,18],[8,24,11,7,1,13,18,4,16,10,0,20],[8,7,11,9,1,13,18,22,16,0,4,14],[8,11,11,0,1,13,18,22,16,3,23,19]]):
            nm=f'v18v16m{i}';known[tuple(t)]=nm
            mod='Box33D18V16Block8' if i==4 else 'Box33D18V16Pump'
            known_specs[nm]=(mod,f'BB6.Agent13.{mod}.M{i}','')
    if (d,v)==(17,18):
        for i,t in enumerate([[8,6,11,4,1,13,17,15,18,23,4,0],[8,20,11,24,1,13,17,9,18,6,16,0],[8,9,11,24,1,13,17,19,18,4,2,0]]):
            nm=f'v18m{i}';known[tuple(t)]=nm
            mod=f'Box33D17V18M{i}'
            known_specs[nm]=(mod,f'BB6.Agent13.{mod}','')
    if (d,v)==(17,22):
        hard=json.loads((HERE/'d17v22-hard.json').read_text())['machines']
        specs=[
            ([7],'Box33D17V22Counter','single'),
            ([1,2,3,4,5,6,8,10,16,19,20,23,24,32],'Box33D17V22CarryFamily','enum'),
            ([14],'Box33D17V22Unary','single'),
            ([0],'Box33D17V22M0','single'),
            ([9,17,18,21,22,25,26,27,28,31],'Box33D17V22PrefixFamily','nested'),
            ([29,30],'Box33D17V22PrefixExtra','nested'),
            ([12,15],'Box33D17V22RunSummary','nested'),
            ([11,34],'Box33D17V22RunExtra','nested'),
            ([13],'Box33D17V22Cycle','single'),
            ([33],'Box33D17V22M33','single'),
        ]
        for ids,mod,style in specs:
            for i in ids:
                nm=f'm{i}'
                known[tuple(hard[i])]=nm
                qual=f'BB6.Agent13.{mod}'+(f'.M{i}' if style=='nested' else '')
                arg=f' .m{i}' if style=='enum' else ''
                known_specs[nm]=(mod,qual,arg)
    if (d,v)==(17,23):
        hard=json.loads((HERE/'d17v23-hard.json').read_text())['machines']
        specs=[[[5,6,8,9,12,13,15,16],"Box33D17V23Block5"],[[7,10,14,17],"Box33D17V23Block7"],[[19],"Box33D17V23Block19"],[[24],"Box33D17V23Block24"],[[25],"Box33D17V23Block25"],[[1,2,3],"Box33D17V23Exact"],[[0,4,11],"Box33D17V23Anchored"]]
        for i in [18,22,23]:
            nm=f'm{i}';known[tuple(hard[i])]=nm
            known_specs[nm]=('Box33D17V23Carry','BB6.Agent13.Box33D17V23Carry',f' .{nm}')
        known[tuple(hard[20])]='m20'
        known_specs['m20']=('Box33D17V23M20','BB6.Agent13.Box33D17V23M20','')
        known[tuple(hard[21])]='m21'
        known_specs['m21']=('Box33D17V23M21','BB6.Agent13.Box33D17V23M21','')
        for ids,mod in specs:
            for i in ids:
                nm=f'm{i}';known[tuple(hard[i])]=nm
                known_specs[nm]=(mod,f'BB6.Agent13.{mod}.M{i}','')
    if (d,v)==(17,24):
        bank=json.loads((HERE/'d17v24-pair-blocks.json').read_text())
        for i,record in bank.items():
            nm=f'pair{i}';known[tuple(record['machine'])]=nm
            known_specs[nm]=('Box33D17V24PairBlocks',f'BB6.Agent13.Box33D17V24PairBlocks.M{i}','')
        full=json.loads((HERE/'d17v24-full-automata.json').read_text())
        for i,record in full.items():
            nm=f'v24bank{i}';known[tuple(record['machine'])]=nm
            mod=f'Box33D17V24Bank{int(i)%4}'
            known_specs[nm]=(mod,f'BB6.Agent13.{mod}.M{i}','')
        for i in (1,3,32):
            table=json.loads((HERE/'d17v24-full-residual.json').read_text())['machines'][str(i)]
            nm=f'v24ternary{i}';known[tuple(table)]=nm
            known_specs[nm]=('Box33D17V24Ternary','BB6.Agent13.Box33D17V24Ternary',f' .m{i}')
        for i in (28,41):
            table=json.loads((HERE/'d17v24-full-residual.json').read_text())['machines'][str(i)]
            name=f'v24m{i}'
            known[tuple(table)]=name
            known_specs[name]=('Box33D17V24Pair28','BB6.Agent13.Box33D17V24Pair28',f' .m{i}')
        table=json.loads((HERE/'d17v24-full-residual.json').read_text())['machines']['33']
        known[tuple(table)]='v24m33'
        known_specs['v24m33']=('Box33D17V24M33','BB6.Agent13.Box33D17V24M33','')
        table=json.loads((HERE/'d17v24-full-residual.json').read_text())['machines']['5']
        known[tuple(table)]='v24m5'
        known_specs['v24m5']=('Box33D17V24M5','BB6.Agent13.Box33D17V24M5','')
        table=json.loads((HERE/'d17v24-full-residual.json').read_text())['machines']['12']
        known[tuple(table)]='v24m12'
        known_specs['v24m12']=('Box33D17V24M12','BB6.Agent13.Box33D17V24M12','')
        table=json.loads((HERE/'d17v24-full-residual.json').read_text())['machines']['27']
        known[tuple(table)]='v24m27'
        known_specs['v24m27']=('Box33D17V24M27','BB6.Agent13.Box33D17V24M27','')
        for i in (35,49):
            table=json.loads((HERE/'d17v24-full-residual.json').read_text())['machines'][str(i)]
            nm=f'v24binary{i}';known[tuple(table)]=nm
            known_specs[nm]=('Box33D17V24BinaryPackets','BB6.Agent13.Box33D17V24BinaryPackets',f' .m{i}')
        cert=json.loads((HERE/'d17v24-m16-periodic.json').read_text())['16']
        known[tuple(cert['machine'])]='v24m16'
        known_specs['v24m16']=('Box33D17V24M16','BB6.Agent13.Box33D17V24M16.M16','')
        for record in json.loads((HERE/'d17v24-full-residual.json').read_text())['late']:
            late_fixed[tuple(record['machine'])]=tuple(record['witness'])
    if (d,v)==(17,21):
        known={
            (8,18,11,0,1,13,17,10,21,14,24,4):'m0',
            (8,6,11,14,1,13,17,10,21,0,24,4):'m1',
            (8,9,11,0,1,13,17,17,21,23,24,2):'m6',
            (8,4,11,6,1,13,17,7,21,0,24,4):'m2',
            (8,4,11,6,1,13,17,7,21,0,24,3):'m4',
            (8,6,11,2,1,13,17,19,21,3,4,0):'m8',
        }
        source='Box33D17V21Source'
        cycles={
            (8,6,11,2,1,13,17,0,21,17,24,3):('side',2130,89,0,-33),
            (8,2,11,12,1,13,17,0,21,17,24,3):('side',2482,103,0,-17),
            (8,14,11,0,1,13,17,22,21,11,24,2):('side',2092,1630,1,26),
        }
    if (d,v)==(18,6):
        for i,t in [(0,(8,0,11,24,1,13,18,13,6,21,17,4)),(2,(8,0,11,24,1,13,18,19,6,12,15,4)),(25,(8,1,11,16,1,13,18,24,6,0,3,16)),(5,(8,1,11,24,1,13,18,24,6,0,3,16)),(30,(8,0,11,14,1,13,18,24,6,17,19,16)),(11,(8,16,11,22,1,13,18,9,6,0,4,21)),(17,(8,8,11,20,1,13,18,21,6,4,0,9))]:
            mod=f'Box33D18V6M{i}';nm=f'v18v6m{i}'
            known[t]=nm
            known_specs[nm]=(mod,f'BB6.Agent13.{mod}','')
    if (d,v)==(18,6):
        for i,t,arg in [(26,(8,1,11,16,1,13,18,22,6,0,17,3),'true'),(27,(8,1,11,16,1,13,18,22,6,0,11,3),'false')]:
            nm=f'v18v6m{i}'
            known[t]=nm
            known_specs[nm]=('Box33D18V6Pair','BB6.Agent13.Box33D18V6Pair',f' {arg}')
    if (d,v)==(18,6):
        for i,t,arg in [(8,(8,-1,11,22,1,13,18,13,6,-1,4,21),'false'),(9,(8,0,11,22,1,13,18,13,6,21,4,15),'true')]:
            nm=f'v18v6m{i}'
            known[t]=nm
            known_specs[nm]=('Box33D18V6M89','BB6.Agent13.Box33D18V6M89',f' {arg}')
    if (d,v)==(18,8):
        for i,t in enumerate([(8,0,11,24,1,13,18,13,8,13,19,4),(8,0,11,24,1,13,18,17,8,9,19,4),(8,0,11,24,1,13,18,13,8,9,19,4),(8,0,11,24,1,13,18,13,8,22,17,4),(8,0,11,24,1,13,18,13,8,21,17,4),(8,0,11,24,1,13,18,13,8,10,17,4),(8,0,11,24,1,13,18,13,8,8,17,4),(8,-1,11,24,1,13,18,13,8,-1,15,20),(8,-1,11,24,1,13,18,13,8,-1,15,4),(8,15,11,24,1,13,18,13,8,0,12,20),(8,11,11,24,1,13,18,13,8,0,12,20),(8,-1,11,24,1,13,18,13,8,-1,11,20),(8,-1,11,24,1,13,18,13,8,-1,11,4),(8,13,11,24,1,13,18,12,8,0,11,20),(8,13,11,24,1,13,18,13,8,0,3,20),(8,13,11,24,1,13,18,12,8,0,3,20),(8,9,11,24,1,13,18,13,8,0,3,20),(8,9,11,24,1,13,18,1,8,0,3,20),(8,22,11,24,1,13,18,13,8,0,1,20),(8,21,11,24,1,13,18,13,8,0,1,20),(8,10,11,24,1,13,18,13,8,0,1,20),(8,8,11,24,1,13,18,13,8,0,1,20)]):
            nm=f'v18v8m{i}'
            known[t]=nm
            known_specs[nm]=('Box33D18V8Radix','BB6.Agent13.Box33D18V8Radix',f' .m{i}')
        for i,t,ns,arg in [(22,(8,13,11,22,1,13,18,9,8,0,11,20),'Box33D18V8M22',''),(23,(8,15,11,1,1,13,18,13,8,24,20,0),'Box33D18V8Ternary',' false'),(24,(8,15,11,1,1,13,18,9,8,24,20,0),'Box33D18V8Ternary',' true')]:
            nm=f'v18v8m{i}'
            known[t]=nm
            known_specs[nm]=('Box33D18V8Last','BB6.Agent13.'+ns,arg)
    if (d,v)==(18,20):
        known[(8,0,11,23,1,13,18,2,20,4,9,21)]='v18v20m5'
        known_specs['v18v20m5']=('Box33D18V20M5','BB6.Agent13.Box33D18V20M5','')
    if known and not known_specs and source:
        for nm in set(known.values()):known_specs[nm]=(source,f'BB6.Agent13.{source}',f' .{nm}')
    unresolved=[]
    for l in open('rlehard-1.txt'):
        t=tuple(map(int,l.split()))
        if t in late_fixed:
            late[t]=late_fixed[t]
        elif t in cycles:
            late[t]=cycles[t]
        elif t in known:
            late[t]=('known',known[t])
        else:
            unresolved.append(t)
    auto_files={}
    auto_manifest={'found':[],'missing':[]}
    if unresolved:
        # Discover proof-carrying candidate leaves; never treat success as a
        # trusted verdict. The generated exact source modules are imported
        # by DirectKnown and the tree audit checks partial-table equality.
        saved=os.environ.get('BOX33_SAVED_AUTO_DIR') if (d,v)==(18,3) else None
        if saved:
            # First search (46348575915) covers 23/29 hard tables.
            # Extended search (46349142507) covers 4/6 remaining tables.
            # The two other tables have handwritten source proofs.
            import hashlib
            def load_bank(root,digest):
                manifests=list(Path(root).resolve().rglob('auto-run-manifest.json'))
                if len(manifests)!=1:
                    raise RuntimeError(f'expected unique saved bank manifest: {manifests}')
                files={p.name:p.read_bytes() for p in manifests[0].parent.iterdir() if p.is_file()}
                actual=hashlib.sha256(''.join(f'{name}:{hashlib.sha256(data).hexdigest()}\n'
                    for name,data in sorted(files.items())).encode()).hexdigest()
                if actual!=digest:
                    raise RuntimeError(f'saved D18V3 bank digest mismatch: {actual}')
                return files,json.loads(files['auto-run-manifest.json'])
            default,dm=load_bank(os.environ['BOX33_SAVED_AUTO_DEFAULT_DIR'],
                'a089365aff1bc9f3f95c7ca8d8536f74a3ab60f3fe299b086615cc29e1aac7ba')
            extended,em=load_bank(saved,
                '47df5495d43bab49445fc998c0327a9b2fb40303e26bdb6835dcbab029800a2a')
            ds={tuple(x['table']) for x in dm['found']}
            es={tuple(x['table']) for x in em['found']}
            ms={tuple(t) for t in em['missing']}
            if len(ds)!=23 or len(es)!=4 or len(ms)!=2 or ds&es or (ds|es)&ms:
                raise RuntimeError('invalid saved D18V3 table partition')
            if {tuple(t) for t in dm['missing']} != es|ms or not ms<=set(known):
                raise RuntimeError('saved D18V3 residual partition mismatch')
            if ds|es!=set(unresolved):
                raise RuntimeError(f'saved D18V3 table roster mismatch: {(ds|es)^set(unresolved)}')
            found=[]
            for bank,manifest,rename in [(default,dm,False),(extended,em,True)]:
                for rec in manifest['found']:
                    old=rec['module']
                    new=old.replace('AutoRun','ExtendedRun') if rename else old
                    for ext in ('.lean','.json'):
                        body=bank[old+ext].decode()
                        if ext=='.lean':body=body.replace(old,new)
                        auto_files[new+ext]=body
                    found.append({**rec,'module':new,'namespace':rec['namespace'].replace(old,new)})
            manifest={'found':found,'missing':[]}
            auto_files['auto-run-manifest.json']=json.dumps(manifest,indent=2)+chr(10)
            print('reused 27 exact D18V3 candidate witnesses; all require kernel acceptance',flush=True)
        else:
            adir=work/'auto-run-summary'
            shutil.rmtree(adir,ignore_errors=True);adir.mkdir()
            inp=adir/'input.json';inp.write_text(json.dumps(unresolved))
            call('node',HERE/'auto_run_summary.js',inp,adir,family)
            manifest=json.loads((adir/'auto-run-manifest.json').read_text())
            for f in adir.iterdir():
                if f.suffix in {'.lean','.json'}:auto_files[f.name]=f.read_text()
        auto_manifest=manifest
        for i,record in enumerate(manifest['found']):
            t=tuple(record['table']);nm=f'auto{i}';mod=record['module']
            known[t]=nm;known_specs[nm]=(mod,record['namespace'],'')
            late[t]=('known',nm)
        unresolved=[tuple(t) for t in manifest['missing']]

    if getattr(args,'export_only',False):
        late_counts={tag:sum(1 for z in late.values() if z[0]==tag) for tag in sorted({z[0] for z in late.values()})}
        data={'family':family,'d0':d,'second':v,'bound':B,'slot':slot,'root':list(root),
              'known':[{'table':list(t),'name':nm} for t,nm in sorted(known.items())],
              'unresolved':[list(t) for t in unresolved],
              'auto_found':auto_manifest.get('found',[]),
              'auto_missing':auto_manifest.get('missing',[]),
              'late_counts':late_counts}
        out.mkdir(parents=True,exist_ok=True)
        (out/'residuals.json').write_text(json.dumps(data,indent=2)+chr(10))
        print('exported final residual census',len(data['unresolved']),'unresolved exact tables',
              len(data['known']),'known tables',flush=True)
        return

    if unresolved and (d,v)==(18,12):
        # AutoPump is an independent proof search over the remaining exact
        # machines. Its code convention uses 24 for halt, whereas Box17 uses
        # 0 for halt and 1..24 for transitions.
        root=Path(__file__).resolve().parents[2]
        apath=root/'im-results/agent48-raw139-f1-oneLA/autopump.py'
        spec=importlib.util.spec_from_file_location('bb6_d18v12_autopump',apath)
        autopump=importlib.util.module_from_spec(spec)
        sys.modules[spec.name]=autopump
        spec.loader.exec_module(autopump)
        rows=[]
        for t in list(unresolved):
            auto_table=[24 if c==0 else c-1 for c in t]
            trace=autopump.trace(auto_table,100000)
            cs=[autopump.evaluate(c,0) for c in trace]
            inds=autopump.defaultdict(list)
            for ii,cc in enumerate(cs):inds[cc].append(ii)
            def candidates_window(start):
                for ii,cc in sorted(enumerate(cs[start:start+400],start),
                    key=lambda x:(min(map(len,x[1][1:])),sum(map(len,x[1][1:])),x[0])):
                    q0,l0,r0=cc
                    for jj in range(ii+1,min(len(cs),ii+500)):
                        q1,l1,r1=cs[jj]
                        if q1!=q0 or len(l1)+len(r1)<=len(l0)+len(r0):continue
                        ls=autopump.insertions(l0,l1);rs=autopump.insertions(r0,r1)
                        if not ls or not rs:continue
                        for il,ir in autopump.product(ls,rs):
                            candidate=(q0,autopump.form(l0,il),autopump.form(r0,ir))
                            e=autopump.evaluate(candidate,2);ks=inds.get(e,[])
                            if any(k>jj for k in ks):yield ii,jj,candidate
            result=None;seen_candidates=set()
            for start in [0,4000,8000,16000,32000,64000,80000]:
                attempts=0
                for ii,jj,candidate in candidates_window(start):
                    key=(candidate[0],autopump.canonical(candidate[1]),autopump.canonical(candidate[2]))
                    if key in seen_candidates:continue
                    seen_candidates.add(key);attempts+=1
                    if attempts>250:break
                    solution=autopump.solve(auto_table,candidate,autopump.targetnext(candidate),200)
                    if solution:
                        result=(ii,candidate,solution);break
                if result:break
            if result is None:
                continue
            entry,family,solution=result
            ops,_end=solution
            groups=[];pending_steps=0;pump_cost=0;step_cost=0
            def auto_word(xs):
                return [x if isinstance(x,str) else '*'+x.p for x in xs]
            for op in ops:
                if op[0]=='step':
                    pending_steps+=1;step_cost+=1;continue
                if pending_steps:
                    groups.append(pending_steps);pending_steps=0
                side,_q,source_prefix,dest_prefix,pattern,output,k,source_tail,dest_tail=op[3]
                if side=='L':
                    lp,rp,left_tail,right_tail=source_prefix,dest_prefix,source_tail,dest_tail
                else:
                    lp,rp,left_tail,right_tail=dest_prefix,source_prefix,dest_tail,source_tail
                groups.append([side,lp,rp,pattern,output,auto_word(left_tail),auto_word(right_tail),k])
                pump_cost+=k
            if pending_steps:groups.append(pending_steps)
            slots=[]
            for c in t:
                if c==0:slots.append('---')
                else:
                    z=c-1;q=z//4;write=(z//2)%2;right=z%2
                    slots.append(f'{write}{"R" if right else "L"}{chr(65+q)}')
            table_string='_'.join(''.join(slots[i:i+2]) for i in range(0,12,2))
            idx=len(rows);row=[idx,table_string.replace('_',''),entry,
                [family[0],auto_word(family[1]),auto_word(family[2])],
                pump_cost,step_cost,groups]
            rows.append(row)
            nm=f'autopump{idx}';known[t]=nm
            known_specs[nm]=('Box33D18V12AutoPump',f'BB6.Agent13.Box33D18V12AutoPump.Leaf{idx}','')
            late[t]=('known',nm)
        if rows:
            certs=out/'d18v12-autopump-certs.jsonl'
            certs.parent.mkdir(parents=True,exist_ok=True)
            certs.write_text(''.join(json.dumps(row,separators=(',',':'))+'\n' for row in rows))
            emitter=root/'im-results/agent19-raw40-cut/emit_autopump.py'
            module=out/'Box33D18V12AutoPump.lean'
            with module.open('w') as stream:
                subprocess.run([sys.executable,str(emitter),str(certs),
                    'BB6.Agent13.Box33D18V12AutoPump'],cwd=root,check=True,stdout=stream)
            body=module.read_text()
            for idx in range(len(rows)):
                end=f'end Leaf{idx}'
                alias=('def partialTable : PartialMachine := table\n'
                    'theorem compatible_never (m : Machine) (hm : compatible partialTable m) : NeverHalts m :=\n'
                    '  never m hm\n'+end)
                if body.count(end)!=1:raise RuntimeError(f'AutoPump emitter missing unique Leaf{idx} end')
                body=body.replace(end,alias,1)
            module.write_text(body)
            auto_files[module.name]=body
            auto_files[certs.name]=certs.read_text()
        unresolved=[tuple(t) for t in unresolved if t not in known]
        print(f'AutoPump fallback: {len(rows)} closed / {len(unresolved)} unresolved',flush=True)
    if unresolved:
        out.mkdir(parents=True,exist_ok=True)
        for name,body in auto_files.items():(out/name).write_text(body)
        (out/'UNACCEPTED-unresolved.json').write_text(json.dumps({
            'd0':d,'second':v,'proposed_bound':B,
            'remaining':unresolved},indent=2)+'\n')
        print('unresolved leaves:',len(unresolved),flush=True)
        for t in unresolved[:100]:
            print('UNACCEPTED',list(t),flush=True)
        raise RuntimeError('incomplete discovery; no weighted bound certified')
    stack=[]
    for l in open('rle-1.txt'):
        a=list(map(int,l.split()));assert len(a)==21;stack.append([a[:12],a[12:16],a[16:20]])
    json.dump({'stack':stack,'block':[]},open('survivors.json','w'))
    greedy.BASE=[1<<a if a>=0 else (1<<25)-1 for a in fixed]
    greedy.domain_mask=lambda t:tuple(1<<a if a>=0 else greedy.BASE[i] for i,a in enumerate(t))
    def direct_run(t,params,limit):
        c=run(t,params,limit)
        if c is not None and any(t[s]<=0 for s,_,_ in c['states']):return None
        return c
    greedy.run=direct_run;greedy.HERE=work
    argv=sys.argv;sys.argv=['greedy.py'];greedy.main()
    sys.argv=['emit_proof.py',str(out)]
    import emit_proof as em
    sys.argv=argv;em.HERE=work;em.OUT=out
    shutil.rmtree(out,ignore_errors=True);out.mkdir(parents=True,exist_ok=True)
    for name,body in auto_files.items():(out/name).write_text(body)
    oldwrite=em.write
    def write(name,imports,body):
        oldwrite(name.replace('Box4',family),[i.replace('Box4',family) for i in imports],body.replace('Box4',family))
    em.write=write
    (out/(family+'Tree.lean')).write_text(f'import Box33DirectTree\nnamespace {ns}\nabbrev SafeBox := BB6.Agent13.Box33Direct.SafeBox\nend {ns}\n')
    if known:
        if known_specs:
            imports=''.join('import '+mod+'\n' for mod in sorted({v[0] for v in known_specs.values()}))
            txt=f'import {family}Tree\n'+imports+f'namespace {ns}\nopen BB6Coverage BB6.Agent13.Box33Direct\n'
            for nm in sorted(set(known.values())):
                _,qual,arg=known_specs[nm]
                txt+=f'def {nm} : Known {B} := ⟨{qual}.partialTable{arg}, good_never _ _ ({qual}.compatible_never{arg})⟩\n'
        else:
            txt=f'import {family}Tree\nimport {source}\nnamespace {ns}\nopen BB6Coverage BB6.Agent13.Box33Direct\n'
            for nm in sorted(set(known.values())):
                txt+=f'def {nm} : Known {B} := ⟨{source}.partialTable .{nm}, good_never _ _ ({source}.compatible_never .{nm})⟩\n'
        (out/(family+'DirectKnown.lean')).write_text(txt+f'end {ns}\n')
    boxes=em.bank_modules('B')
    masks=[tuple(e['mask']) for e in json.load(open('greedyboxes.json'))['boxes']]
    idx={(i,a):sum(1<<k for k,b in enumerate(masks) if (greedy.BASE[i] if a<0 else 1<<a)&~b[i]==0) for i in range(12) for a in range(-1,25)}
    def safe(t):
        bits=(1<<len(masks))-1
        for i,a in enumerate(t):
            bits&=idx[i,a]
            if not bits:return None
        return (bits&-bits).bit_length()-1
    Node=em.Node
    def late_node(t):
        b=safe(t)
        if b is not None:return Node(t,'a',(b,))
        z=late[t]
        if z[0]=='known':return Node(t,'known',(family+'DirectKnown',ns+'.'+z[1]))
        if z[0]=='halt':return Node(t,'h',(z[1],))
        if z[0] in ('cycle','side'):return Node(t,'c',tuple(z[1:]))
        if z[0]=='last':
            i=z[1];return Node(t,'l',(i,),[(0,late_node(replace(t,i,0)))])
        if z[0]=='hole':
            i=z[1];return Node(t,'b',(i,),[(a,late_node(replace(t,i,a))) for a in range(25)])
        raise ValueError((t,z))
    f=iter(open('directtree.txt'))
    def parse(t):
        line=next(f).split();k=line[0];a=tuple(map(int,line[1:]))
        if k=='b':kids=[(x,parse(replace(t,a[0],x))) for x in range(25)]
        elif k=='l':kids=[(0,parse(replace(t,a[0],0)))]
        else:kids=[]
        b=safe(t)
        if b is not None:return Node(t,'a',(b,))
        if k=='o':
            assert a==t
            return late_node(t)
        return Node(t,k,a,kids)
    tree=parse(root);assert next(f,None) is None
    # Split independent subtrees into small kernel-checked modules. The last-row
    # constructor participates in the same sharding rule as a 25-way branch.
    pending_shards=[]
    serial=0
    def materialize(node):
        nonlocal serial
        if node.size>384:
            kids=list(node.kids);sz=node.size
            for j,(_,u) in sorted(enumerate(kids),key=lambda x:-x[1][1].size):
                if sz<=384:break
                x,u=kids[j];ref=materialize(u);kids[j]=(x,Node(u.t,'known',ref));sz-=u.size-1
            node=Node(node.t,node.kind,node.args,kids)
        name=f'DN{serial:06d}';serial+=1;token='@'+name
        ks={};bs={}
        def render(n):
            if n.kind=='b':return f'.branch {n.args[0]} ['+','.join(f'({a},{render(c)})' for a,c in n.kids)+']'
            if n.kind=='l':return f'.last {n.args[0]} ({render(n.kids[0][1])})'
            if n.kind=='h':
                assert n.args[0]+6<=B
                return f'.leaf (.short {n.args[0]})'
            if n.kind=='c':
                e,k,d,b=n.args;return f'.leaf (.cycle {e} {k} {em.bools(d)} ({b}))'
            if n.kind=='a':return f'.leaf (.box {bs.setdefault(n.args[0],len(bs))})'
            if n.kind=='known':return f'.leaf (.known {ks.setdefault(tuple(n.args),len(ks))})'
            raise ValueError(n.kind)
        t=render(node);banks=[boxes[i] for i in bs];refs=list(ks)
        imports=frozenset(m for m,_ in banks+refs)
        decl=f'def p{name} : PartialMachine := {em.partial(node.t)}\ndef b{name} : Bank {B} := ⟨#[{",".join(r for _,r in refs)}],#[{",".join(r for _,r in banks)}]⟩\ndef t{name} : Tree := {t}\ntheorem ok{name} : audit b{name} 12 p{name} t{name} = true := by decide\ndef {name} : Known {B} := certified b{name} p{name} t{name} ok{name}\n'
        pending_shards.append(Shard(token,node.size,decl,imports))
        return token,ns+'.'+name
    token,ref=materialize(tree)
    assignments,groups=pack_shards(pending_shards,family)
    for mod,imports,bodies in groups:
        write(mod,imports|{family+'Tree'},f'namespace {ns}\n'+em.OPEN+'open BB6.Agent13.Box33Direct\n'+'\n'.join(bodies)+f'\nend {ns}\n')
    mod=assignments[token]
    write(f'{family}Closure',[mod,family+'Tree'],f'''namespace {ns}
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent13.Box33Direct
open BB6.Agent13.Box17 (tableEq tableEq_sound)
theorem sourceBound : ∀ m, compatible (Box33D0.child {d} {v}) m → WeightedBound {B} m := by
  have he : {ref}.p = Box33D0.child {d} {v} := tableEq_sound _ _ (by decide)
  exact he ▸ {ref}.good
#print axioms sourceBound
end {ns}
''')
    print('direct tree nodes',tree.size,'shards',serial,'modules',len(groups),'source proof still required',flush=True)
