#!/usr/bin/env python3
"""Untrusted wide-block trace discovery; emitted Lean checks every local row
and every exact trace chunk. Run from this directory or supply --out.
No native_decide, executable oracle, or assertion is used as proof evidence.
"""
import argparse
from collections import deque
from pathlib import Path

DEFAULT = '1RB0RE_1RC0RA_1RD0LC_1LE---_1LA1LF_1LA0LC'

def trace(table, width, chunk, cap):
    code=table.replace('_','')
    assert len(code)==36
    moves=[None if code[i:i+3]=='---' else (int(code[i]),code[i+1]=='R',ord(code[i+2])-65) for i in range(0,36,3)]
    rows=[]; rowids={}; left=deque(); right=deque()
    q=0; d=True; steps=0; count=0; chunk_rows=[]; chunks=[]
    def conf(): return q,d,list(left),list(right)
    start=conf(); chunk_cost=0
    while steps<=cap:
        a=right[0] if right else 0
        key=q,d,a
        if key not in rowids:
            i=0 if d else width-1; x=a; y=q; n=0
            seen=set()
            while True:
                mv=moves[2*y+((x>>i)&1)]
                if mv is None:
                    out=n,y,i,x,'query'; break
                if n+steps>=cap: raise RuntimeError('primitive cap reached in local row')
                st=y,i,x
                if st in seen: raise RuntimeError('internal cycle: no finite query')
                seen.add(st)
                w,di,y=mv;x=(x&~(1<<i))|(w<<i);n+=1
                if di and i+1==width:out=n,y,0,x,'right';break
                if not di and i==0:out=n,y,0,x,'left';break
                i+=1 if di else -1
            rowids[key]=len(rows);rows.append((q,d,a,*out))
        j=rowids[key]; _,_,_,n,y,i,x,kind=rows[j]
        if kind=='query':
            if chunk_rows:chunks.append((start,chunk_rows,chunk_cost,conf()))
            return moves,rows,chunks,j,steps+n
        chunk_rows.append(j);chunk_cost+=n;steps+=n;count+=1
        q=y;d=kind=='right'
        if right:right.popleft()
        if d:left.appendleft(x)
        else:
            right.appendleft(x);right.appendleft(left.popleft() if left else 0)
        if len(chunk_rows)==chunk:
            chunks.append((start,chunk_rows,chunk_cost,conf()));start=conf();chunk_rows=[];chunk_cost=0
    raise RuntimeError('primitive cap exceeded')

def emit(table, width, chunk, cap, out, stem, row_group, trace_group):
    moves,rows,chunks,last,steps=trace(table,width,chunk,cap)
    final_cost,query_q,query_i,query_a,kind=rows[last][3:]; query_b=(query_a>>query_i)&1
    assert kind=='query'
    if table==DEFAULT:assert (steps,query_q,query_b)==(9455593,3,1)
    ns=stem; out.mkdir(parents=True,exist_ok=True)
    imports=lambda names: ''.join(f'import {x}\n' for x in names)
    def header(names):return imports(names)+'set_option maxRecDepth 100000\nset_option maxHeartbeats 0\nnamespace '+ns+'\nopen BB6BlockFAR BB6WideBlock\n'
    def write(name,s): (out/(name+'.lean')).write_text(s+'\nend '+ns+'\n')
    bools=lambda x:str(bool(x)).lower()
    hx=lambda n:hex(n)
    word=lambda xs:'['+','.join(map(hx,xs))+']'
    def conf(c):q,d,l,r=c;return f'⟨{q},{bools(d)},{word(l)},{word(r)}⟩'
    machine='def machine : Table := fun q b =>\n  match q.val,b with\n'
    for j,m in enumerate(moves):
        if m is not None:
            w,d,q=m; machine+=f'  | {j//2},{bools(j%2)} => some ⟨{bools(w)},{bools(d)},{q}⟩\n'
    machine+='  | _,_ => none\n'
    base=stem+'Table';write(base,header(['WideBlock'])+machine)
    cache=[]
    for lo in range(0,len(rows),row_group):
        name=stem+f'Rows{lo//row_group:03}';cache.append(name)
        s=header([base])
        for j,(q,d,a,n,y,i,x,k) in enumerate(rows[lo:lo+row_group],lo):
            s+=f'def r{j} : CheckedRow machine {width} := ⟨⟨{q},{bools(d)},{hx(a)},⟨{n},{y},{i},{hx(x)},.{k}⟩⟩,by decide +kernel⟩\n'
        write(name,s)
    configs=stem+'Configs';s=header([base]);s+='def c0 : BB6WideBlock.Config := BB6WideBlock.Config.blank\n'
    for j,(_,_,_,c) in enumerate(chunks,1):s+=f'def c{j} : BB6WideBlock.Config := {conf(c)}\n'
    write(configs,s)
    groups=[];offset=0
    for lo in range(0,len(chunks),trace_group):
        name=stem+f'Trace{lo//trace_group:03}';groups.append(name)
        needed=sorted({i//row_group for _,rs,_,_ in chunks[lo:lo+trace_group] for i in rs})
        s=header([configs,*[cache[i] for i in needed]])
        part=chunks[lo:lo+trace_group]
        for j,(_,rs,k,_) in enumerate(part,lo):
            refs='['+','.join(f'r{i}' for i in rs)+']'
            s+=f'def t{j} : List (CheckedRow machine {width}) := {refs}\n'
            s+=f'theorem part{j} : BB6BlockFAR.run machine {k} (c{j}.render {width}) = some (c{j+1}.render {width}) :=\n  replayChecked_sound (by decide) t{j} c{j} {k} c{j+1} (by decide +kernel)\n'
        total=sum(x[2] for x in part)
        s+=f'theorem batch{lo//trace_group} : BB6BlockFAR.run machine {total} (c{lo}.render {width}) = some (c{lo+len(part)}.render {width}) := by\n'
        s+=f'  have h := part{lo}\n'
        for j in range(lo+1,lo+len(part)):s+=f'  have h := join machine {width} _ _ _ _ _ h part{j}\n'
        s+='  exact h\n';write(name,s)
    s=header([*groups,cache[last//row_group]])
    prefix=steps-final_cost
    s+=f'theorem prefix : BB6BlockFAR.run machine {prefix} (c0.render {width}) = some (c{len(chunks)}.render {width}) := by\n'
    s+='  have h := batch0\n'
    for j in range(1,len(groups)):s+=f'  have h := join machine {width} _ _ _ _ _ h batch{j}\n'
    s+='  exact h\n'
    s+=f'''theorem primitive_query : ∃ x, BB6BlockFAR.run machine {steps} primBlank = some x ∧
    x.q = {query_q} ∧ x.r 0 = {bools(query_b)} ∧ machine x.q (x.r 0) = none := by
  obtain ⟨x,h,hq,hb,hm⟩ := finish_query machine {width} (by decide) c{len(chunks)} r{last}.data r{last}.checked (by decide +kernel) (by decide)
  refine ⟨x,?_,hq,hb,hm⟩
  have hp := prefix
  rw [show c0.render {width} = primBlank from render_blank {width}] at hp
  rw [show {steps} = {prefix}+{final_cost} by decide,BB6BlockFAR.run_add,hp]
  exact h
#print axioms prefix
#print axioms primitive_query
'''
    write(stem,s)
    print(f'width={width} query={steps} q={query_q} b={query_b} unique={len(rows)} macro_exits={sum(len(x[1]) for x in chunks)} chunks={len(chunks)} unique_primitive={sum(x[3] for x in rows)} max_local={max(x[3] for x in rows)}')

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--table',default=DEFAULT);p.add_argument('--width',type=int,default=96);p.add_argument('--chunk',type=int,default=512);p.add_argument('--cap',type=int,default=10000000);p.add_argument('--out',type=Path,default=Path(__file__).parent);p.add_argument('--stem',default='Raw140725Wide');p.add_argument('--row-group',type=int,default=64);p.add_argument('--trace-group',type=int,default=8)
    a=p.parse_args();assert a.width>0 and a.chunk>0 and a.row_group>0 and a.trace_group>0;emit(a.table,a.width,a.chunk,a.cap,a.out,a.stem,a.row_group,a.trace_group)
