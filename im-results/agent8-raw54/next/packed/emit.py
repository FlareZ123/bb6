import json,sys
from pathlib import Path
from collections import defaultdict

src=Path(sys.argv[1]);out=Path(sys.argv[2]);out.mkdir(exist_ok=True,parents=True)
c=json.loads(src.read_text()); block=int(sys.argv[3]) if len(sys.argv)>3 else 64; shard=int(sys.argv[4]) if len(sys.argv)>4 else 160
HEADER='import Raw54PackedCore\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nnamespace BB6.Agent8Raw54.Packed.Last\n'
END='end BB6.Agent8Raw54.Packed.Last\n'
PREFIX='Raw54PackedLast'
modules=[]
rowweights={}

def balanced(parts):
    if not parts:return '.empty'
    if len(parts)==1:return parts[0][1]
    j=len(parts)//2
    return f'(.branch {parts[j][0]} {balanced(parts[:j])} {balanced(parts[j:])})'

def write(name,s,imports=()):
    p=out/(PREFIX+name+'.lean');p.write_text(''.join('import '+PREFIX+x+'\n' for x in imports)+HEADER+s+END);modules.append(name)

def vec(name,entries,shards=False):
    width=max(1,max(entries.values(),default=0).bit_length());width=(width+3)//4*4
    blocks=defaultdict(dict)
    for i,v in entries.items():
        if v:blocks[i//block][i%block]=v
    parts=[]
    def add_part(start,vs):
        length=max(vs)+1
        cost=sum(rowweights.get(start+j,0) for j in vs)
        if shards and cost>shard and length>1:
            half=length//2
            lo={j:v for j,v in vs.items() if j<half}
            hi={j-half:v for j,v in vs.items() if j>=half}
            if lo:add_part(start,lo)
            if hi:add_part(start+half,hi)
            return
        bits=sum(v<<(width*j) for j,v in vs.items())
        parts.append((start,f'(.leaf {start} {length} 0x{bits:x})',cost))
    for b,vs in sorted(blocks.items()):add_part(b*block,vs)
    if shards:
        defs=[];links=[];names=[]
        groups=[]; group=[]; weight=0
        for part in parts:
            cost=part[2]
            if group and weight+cost>shard:
                groups.append(group);group=[];weight=0
            group.append(part);weight+=cost
        if group:groups.append(group)
        for j,x in enumerate(groups):
            tag=f'{name}Shard{j:04d}';defs.append(f'def {tag} : Tree := {balanced([(a,b) for a,b,_ in x])}\n');links.append((x[0][0],tag));names.append(tag)
        defs.append(f'def {name}Tree : Tree := {balanced(links)}\n')
        defs.append(f'def {name} : Vec := ⟨{width},{name}Tree⟩\n')
        write(name,''.join(defs));return names,width
    write(name,f'def {name} : Vec := ⟨{width},{balanced([(a,b) for a,b,_ in parts])}⟩\n')
    return [],width

def lists(name,entries,shards=False):
    ln=max((len(v) for v in entries.values()),default=0).bit_length();ln=max(1,ln)
    idx={};data={};n=0
    for i,x in sorted(entries.items()):
        if not x:continue
        idx[i]=(n<<ln)|len(x)
        for a in x:data[n]=a;n+=1
    names,w=vec(name+'Index',idx,shards)
    vec(name+'Data',data)
    return f'⟨{ln},{name}Index,{name}Data⟩',names,w

def graph(name,g):
    vec(name+'Delta',{2*i+b:j for i,b,j in g['delta']})
    incoming,_,_=lists(name+'Pred',{i:[2*j+b for b,j in v] for i,v in g['pred']})
    return f'⟨{name}Delta,{incoming}⟩'
L=graph('left',c['left']);R=graph('right',c['right']);rows=defaultdict(list)
for q,a,l,r in c['states']:rows[12*l+2*q+a].append(r)
rowweights.update({i:len(v) for i,v in rows.items()})
rs,names,width=lists('rows',rows,True)
T=[x for s in c['table'].split('_') for x in (s[:3],s[3:])]
lines=['def table : Table := fun q a => match q.val, a with\n']
for i,x in enumerate(T):
    if x!='---':lines.append(f'  | {i//2}, {str(bool(i%2)).lower()} => some ⟨{str(x[0]=="1").lower()}, {str(x[1]=="R").lower()}, {ord(x[2])-65}⟩\n')
lines.append('  | _, _ => none\n')
lines.append(f'def cert : Cert := ⟨{L},{R},{rs}⟩\n');lines.append('theorem start_checked : checkStart cert = true := by decide +kernel\n')
write('Data',''.join(lines),modules.copy())
checkmods=[]
for j in range(0,len(names),12):
    mod=f'Check{j//12:04d}';checkmods.append(mod)
    write(mod,''.join(f'theorem checked{i:04d} : {name}.all {width} (rowCheck table cert) = true := by decide +kernel\n' for i,name in enumerate(names[j:j+12],j)),['Data'])
def combine(ids):
    if len(ids)==1:return f'checked{ids[0]:04d}'
    j=len(ids)//2
    return f'andTrue ⟨{combine(ids[:j])},{combine(ids[j:])}⟩'
proof='theorem andTrue {a b : Bool} (h : a = true ∧ b = true) : (a && b) = true := by simp [h.1,h.2]\ntheorem rows_checked : checkRows table cert = true := by\n  change rowsIndexTree.all '+str(width)+' (rowCheck table cert) = true\n  exact '+combine(list(range(len(names))))+'\n'
proof+='theorem checked : check table cert = true := by simp only [check,start_checked,rows_checked,Bool.and_self]\n#print axioms checked\n'
write('Checked',proof,['Data']+checkmods);print('rows',len(rows),'shards',len(names),'modules',len(modules))
