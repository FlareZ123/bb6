#!/usr/bin/env python3
"""Discover a framed symbolic orbit for literal Raw140 open descendant 482.
All local rows, boundary-safe replays, and repeat induction are checked in Lean.
The Python search, its equality heuristics, and its arithmetic are untrusted.
"""
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path
import argparse

TABLE='1RB---_1RC0LD_1RD0RF_1LB1LE_0RB0RE_1RE0RA'
W=6
P=(42,54,43,26,45)
CODE=TABLE.replace('_','')
MOVES=[None if CODE[i:i+3]=='---' else (int(CODE[i]),CODE[i+1]=='R',ord(CODE[i+2])-65) for i in range(0,36,3)]

@dataclass(frozen=True)
class Repeat:
    w: tuple

@lru_cache(None)
def macro(q,d,a):
    i=0 if d else W-1;s=0;seen=set()
    while 0<=i<W:
        key=q,i,a
        if key in seen:raise RuntimeError('internal cycle')
        seen.add(key)
        m=MOVES[2*q+((a>>i)&1)]
        if m is None:raise RuntimeError('undefined transition')
        w,d,q=m;a=(a&~(1<<i))|(w<<i);i+=1 if d else -1;s+=1
    return q,d,a,s

def mstep(c):
    q,d,L,R=c;side=R if d else L;a=side[0] if side else 0
    q2,d2,b,k=macro(q,d,a)
    if d:
        nxt=(q2,d2,[b]+L,R[1:]) if d2 else (q2,d2,L,[b]+R[1:])
    else:
        nxt=(q2,d2,[b]+L[1:],R) if d2 else (q2,d2,L[1:],[b]+R)
    return nxt,k,(q,d,a,q2,d2,b,k)

def cross(q,d,w,buf):
    c=(q,d,list(buf),list(w)) if d else (q,d,list(w),list(buf));start=c;rows=[];k=0
    for _ in range(100000):
        q,d,L,R=c
        if not (R if d else L):return start,c,k,rows
        c,cost,row=mstep(c);k+=cost;rows.append(row)
    raise RuntimeError('local crossing limit')

def expand(xs,n):
    return sum(([x] if isinstance(x,int) else list(x.w)*n for x in xs),[])

def same(a,b):
    return a[:2]==b[:2] and all(expand(a[2],n)==expand(b[2],n) and expand(a[3],n)==expand(b[3],n) for n in (0,1,2))

def symbolic():
    initial=(1,True,[36,18,37,45,Repeat(P)]+list(P)*4+[40],[42,18])
    goal=(1,True,[36,18,37,45]+list(P)*4+[Repeat(P)]+list(P)*4+[40],[42,18])
    c=initial;events=[];rows=[];start=c;fixed=0;variable=0
    for j in range(200000):
        if j and same(c,goal):
            if rows:events.append(('literal',start,c,rows,sum(x[-1] for x in rows)))
            assert (fixed,variable)==(31596,4320)
            return initial,c,events
        q,d,L,R=c;side=R if d else L
        if side and isinstance(side[0],Repeat):
            if rows:events.append(('literal',start,c,rows,sum(x[-1] for x in rows)));rows=[]
            w=side[0].w;other0=L if d else R;match=None
            for bsz in range(min(20,len(other0))+1):
                buf=other0[:bsz]
                if any(not isinstance(x,int) for x in buf):break
                a,b,k,rr=cross(q,d,w,buf);q2,d2,l2,r2=b
                if q2==q and d2==d and not (r2 if d else l2) and (l2 if d else r2)[:bsz]==buf:
                    other=(l2 if d else r2)[bsz:];match=(buf,other,a,b,k,rr);break
            if match is None:raise RuntimeError(f'no framed crossing at {j}')
            buf,other,a,b,k,rr=match;bsz=len(buf)
            nxt=(q,d,buf+[Repeat(tuple(other))]+L[bsz:],R[1:]) if d else (q,d,L[1:],buf+[Repeat(tuple(other))]+R[bsz:])
            events.append(('pump',c,nxt,rr,k,buf,w,other,a,b));variable+=k;c=nxt;start=c
        else:
            c,k,row=mstep(c);fixed+=k;rows.append(row)
    raise RuntimeError('symbolic orbit limit')

def prefix(target):
    target=(target[0],target[1],expand(target[2],0),expand(target[3],0));c=(0,True,[],[]);rows=[];chunks=[];start=c;k=0
    for _ in range(200000):
        if c==target:
            if rows:chunks.append((start,c,rows,sum(x[-1] for x in rows)))
            assert k==14346
            return chunks
        c,t,row=mstep(c);k+=t;rows.append(row)
        if len(rows)==128:
            chunks.append((start,c,rows,sum(x[-1] for x in rows)));start=c;rows=[]
    raise RuntimeError('prefix limit')

def lit(xs):return '['+','.join(map(str,xs))+']'
def split(xs):
    ids=[i for i,x in enumerate(xs) if isinstance(x,Repeat)]
    if not ids:return xs, None, []
    assert len(ids)==1;i=ids[0];return xs[:i],xs[i].w,xs[i+1:]
def expr(xs):
    a,w,b=split(xs)
    return lit(a) if w is None else f'{lit(a)} ++ rep {lit(w)} n ++ {lit(b)}'
def local(xs):return split(xs)[0]
def frame(xs):
    a,w,b=split(xs);return '[]' if w is None else f'(rep {lit(w)} n ++ {lit(b)})'
def bl(b):return str(bool(b)).lower()
def conf(c,variable=False):
    q,d,L,R=c;f=expr if variable else lit
    return f'⟨{q},{bl(d)},{f(L)},{f(R)}⟩'
def loc(c):return c[:2]+(local(c[2]),local(c[3]))
def row_expr(rows,ids):return '['+','.join(f'r{ids[x]}' for x in rows)+']'
def guard_proof(g):return '(by intro h; contradiction)' if g else '(by intro _; rfl)'

def emit(out):
    initial,last,events=symbolic();pre=prefix(initial);assert len(events)==145 and sum(e[0]=='pump' for e in events)==72
    allrows=list(dict.fromkeys(x for e in events for x in e[3]));allrows+=list(dict.fromkeys(x for p in pre for x in p[2] if x not in allrows));ids={r:i for i,r in enumerate(allrows)}
    out.mkdir(parents=True,exist_ok=True);NS='Raw140482Pump';header=lambda names: ''.join(f'import {n}\n' for n in names)+'set_option maxRecDepth 100000\nset_option maxHeartbeats 1000000\nset_option linter.unusedSimpArgs false\nnamespace '+NS+'\nopen BB6BlockFAR BB6WideBlock BB6WidePump\n'
    def write(name,s):(out/(name+'.lean')).write_text(s+'\nend '+NS+'\n')
    s=header(['WidePump'])+'def machine : Table := fun q b =>\n  match q.val,b with\n'
    for j,m in enumerate(MOVES):
        if m is not None:
            w,d,q=m;s+=f'  | {j//2},{bl(j%2)} => some ⟨{bl(w)},{bl(d)},{q}⟩\n'
    s+='  | _,_ => none\n'
    for j,(q,d,a,q2,d2,b,k) in enumerate(allrows):
        s+=f'def r{j} : CheckedRow machine {W} := ⟨⟨{q},{bl(d)},{a},⟨{k},{q2},0,{b},.{"right" if d2 else "left"}⟩⟩,by decide +kernel⟩\n'
    write(NS+'Rows',s)
    s=header([NS+'Rows'])
    states=[initial]+[e[2] for e in events]
    for j,c in enumerate(states):s+=f'def s{j} (n : Nat) : ZConfig := {conf(c,True)}\n'
    for j,c in enumerate([pre[0][0]]+[x[1] for x in pre]):s+=f'def p{j} : ZConfig := {conf(c)}\n'
    write(NS+'States',s)
    # Each frame-safe replay is computed on its finite literal portion only.
    mods=[]
    for lo in range(0,len(events),12):
        name=NS+f'Part{lo//12:02}';mods.append(name);s=header([NS+'States']);terms=[];constant=coefficient=0
        for j,e in enumerate(events[lo:lo+12],lo):
            kind,a,b,rows,k,*extra=e;refs=row_expr(rows,ids)
            s+=f'def rows{j} : List (CheckedRow machine {W}) := {refs}\n'
            if kind=='literal':
                l,r=frame(a[2]),frame(a[3]);lg,rg=l!='[]',r!='[]';assert (l,r)==(frame(b[2]),frame(b[3]))
                s+=f'''def za{j} : ZConfig := {conf(loc(a))}
def zb{j} : ZConfig := {conf(loc(b))}
theorem check{j} : safeReplay {bl(lg)} {bl(rg)} rows{j} za{j} = some ({k},zb{j}) := by decide +kernel
theorem t{j} (n : Nat) : BB6BlockFAR.run machine {k} ((s{j} n).render {W}) = some ((s{j+1} n).render {W}) := by
  have ha : za{j}.frame {l} {r} = s{j} n := by simp [za{j},s{j},ZConfig.frame,List.append_assoc]
  have hb : zb{j}.frame {l} {r} = s{j+1} n := by simp [zb{j},s{j+1},ZConfig.frame,List.append_assoc]
  have h := safeReplay_sound (M:=machine) (W:={W}) (by decide) {bl(lg)} {bl(rg)} rows{j} za{j} zb{j} {k} {l} {r} {guard_proof(lg)} {guard_proof(rg)} check{j}
  rw [ha,hb] at h
  exact h
''';constant+=k;terms.append(str(k))
            else:
                buf,src,dst,a0,b0=extra;q,d,L,R=a
                input_expr=f'⟨{q},true,{lit(buf)}++L,{lit(src)}++R⟩' if d else f'⟨{q},false,{lit(src)}++L,{lit(buf)}++R⟩'
                output_expr=f'⟨{q},true,{lit(buf)}++{lit(dst)}++L,R⟩' if d else f'⟨{q},false,L,{lit(buf)}++{lit(dst)}++R⟩'
                ltail,rtail=lit(L[len(buf):] if d else L[1:]),lit(R[1:] if d else R[len(buf):])
                aexpr=f'⟨{q},true,{lit(buf)}++{ltail},rep {lit(src)} n++{rtail}⟩' if d else f'⟨{q},false,rep {lit(src)} n++{ltail},{lit(buf)}++{rtail}⟩'
                bexpr=f'⟨{q},true,{lit(buf)}++rep {lit(dst)} n++{ltail},{rtail}⟩' if d else f'⟨{q},false,{ltail},{lit(buf)}++rep {lit(dst)} n++{rtail}⟩'
                s+=f'''def za{j} : ZConfig := {conf(a0)}
def zb{j} : ZConfig := {conf(b0)}
theorem check{j} : safeReplay true true rows{j} za{j} = some ({k},zb{j}) := by decide +kernel
theorem cross{j} (L R : List Nat) : BB6BlockFAR.run machine {k} (ZConfig.render {W} {input_expr}) = some (ZConfig.render {W} {output_expr}) := by
  have ha : za{j}.frame L R = {input_expr} := rfl
  have hb : zb{j}.frame L R = {output_expr} := by simp [zb{j},ZConfig.frame]
  have h := safeReplay_sound (M:=machine) (W:={W}) (by decide) true true rows{j} za{j} zb{j} {k} L R {guard_proof(True)} {guard_proof(True)} check{j}
  rw [ha,hb] at h
  exact h
theorem t{j} (n : Nat) : BB6BlockFAR.run machine (n*{k}) ((s{j} n).render {W}) = some ((s{j+1} n).render {W}) := by
  have ha : ({aexpr}:ZConfig) = s{j} n := by simp [s{j},List.append_assoc]
  have hb : ({bexpr}:ZConfig) = s{j+1} n := by simp [s{j+1},List.append_assoc]
  have h := pump_{"right" if d else "left"} machine {W} {q} {lit(buf)} {lit(src)} {lit(dst)} {k} cross{j} n {ltail} {rtail}
  rw [ha,hb] at h
  exact h
''';coefficient+=k;terms.append(f'n*{k}')
        end=lo+len(terms);s+=f'theorem batch{lo//12:02} (n : Nat) : BB6BlockFAR.run machine ({constant}+n*{coefficient}) ((s{lo} n).render {W}) = some ((s{end} n).render {W}) := by\n'
        s+=f'  have h := t{lo} n\n'
        for j in range(lo+1,end):s+=f'  have h := BB6WidePump.join machine {W} _ _ _ _ _ h (t{j} n)\n'
        s+='  have he : '+' + '.join(f'({t})' for t in terms)+f' = {constant}+n*{coefficient} := by omega\n  rw [he] at h\n  exact h\n'
        write(name,s)
    name=NS+'Prefix';s=header([NS+'States']);cost=0
    for j,(a,b,rows,k) in enumerate(pre):
        cost+=k;s+=f'''def preRows{j} : List (CheckedRow machine {W}) := {row_expr(rows,ids)}
theorem preCheck{j} : safeReplay false false preRows{j} p{j} = some ({k},p{j+1}) := by decide +kernel
theorem pre{j} : BB6BlockFAR.run machine {k} (p{j}.render {W}) = some (p{j+1}.render {W}) := by
  have ha : p{j}.frame [] [] = p{j} := rfl
  have hb : p{j+1}.frame [] [] = p{j+1} := rfl
  have h := safeReplay_sound (M:=machine) (W:={W}) (by decide) false false preRows{j} p{j} p{j+1} {k} [] [] {guard_proof(False)} {guard_proof(False)} preCheck{j}
  rw [ha,hb] at h
  exact h
'''
    s+=f'theorem blank_prefix : BB6BlockFAR.run machine {cost} primBlank = some ((s0 0).render {W}) := by\n  have h := pre0\n'
    for j in range(1,len(pre)):s+=f'  have h := BB6WidePump.join machine {W} _ _ _ _ _ h pre{j}\n'
    s+=f'  change BB6BlockFAR.run machine {cost} (ZConfig.blank.render {W}) = some ((s0 0).render {W}) at h\n  simpa only [BB6WidePump.render_blank] using h\n'
    write(name,s)
    s=header([*mods,name]);s+=f'''theorem section_return (n : Nat) : BB6BlockFAR.run machine (31596+n*4320) ((s0 n).render {W}) = some ((s0 (4+n)).render {W}) := by
  have h := batch00 n
'''
    for j in range(1,len(mods)):s+=f'  have h := BB6WidePump.join machine {W} _ _ _ _ _ h (batch{j:02} n)\n'
    costs=[(sum(e[4] for e in events[lo:lo+12] if e[0]=='literal'),sum(e[4] for e in events[lo:lo+12] if e[0]=='pump')) for lo in range(0,len(events),12)]
    s+='  have he : '+' + '.join(f'({c}+n*{k})' for c,k in costs)+' = 31596+n*4320 := by omega\n  rw [he] at h\n'
    s+=f'''  have hs : s{len(events)} n = s0 (4+n) := by simp [s{len(events)},s0,rep_add,rep,List.append_assoc]
  rw [hs] at h
  exact h

theorem iterate_sections (n : Nat) : ∃ k, n ≤ k ∧ BB6BlockFAR.run machine k primBlank = some ((s0 (4*n)).render {W}) := by
  induction n with
  | zero => exact ⟨14346,by decide,blank_prefix⟩
  | succ n ih =>
    obtain ⟨k,hk,h⟩ := ih
    have hr := section_return (4*n)
    refine ⟨k+(31596+4*n*4320),by omega,?_⟩
    rw [run_add,h]
    have he : 4+4*n = 4*(n+1) := by omega
    simpa only [he,Option.bind_some] using hr

theorem forever (n : Nat) : ∃ x, BB6BlockFAR.run machine n primBlank = some x := by
  obtain ⟨k,hk,h⟩ := iterate_sections n
  exact BB6WidePump.prefix_some machine _ _ n k hk h

#print axioms blank_prefix
#print axioms section_return
#print axioms forever
'''
    write(NS,s);print('unique rows',len(allrows),'events',len(events),'pumps',sum(e[0]=='pump' for e in events),'prefix chunks',len(pre))

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--out',type=Path,default=Path(__file__).parent);emit(p.parse_args().out)
