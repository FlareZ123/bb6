#!/usr/bin/env python3
"""Generate a bank level using bounded checks for each child chain, preserving leaf indexes."""
import argparse
from pathlib import Path

def main():
 p=argparse.ArgumentParser();p.add_argument('dag',type=Path);p.add_argument('out',type=Path);p.add_argument('--tag',required=True);p.add_argument('--width',type=int,required=True);p.add_argument('--chunk',type=int,default=128);p.add_argument('--group',type=int,default=4);a=p.parse_args();n=a.width;m=n//2;assert n>1 and n&(n-1)==0
 rows=[];levels={};ids={};roots=[]
 for i,line in enumerate(a.dag.read_text().splitlines()):
  w,q,h,s,Q,H,S,k,c,*refs=line.split();w,q,h,Q,H,k,c=map(int,(w,q,h,Q,H,k,c));assert len(s)==len(S)==w and len(refs)==c
  row=(w,(q,h+1,int(s[::-1],2)),(Q,H+1,int(S[::-1],2)),k,list(map(int,refs)))
  rows.append(row);ids[i]=levels.get(w,0);levels[w]=ids[i]+1
  if w==n:roots.append(i)
 assert roots
 mask=(1<<m)-1;ns=f'BB6.Agent50HierBlock.{a.tag}';base=f'Hier{a.tag}W{n}';prev=f'Hier{a.tag}W{m}'
 loc=lambda z:f'⟨{z[0]},{z[1]},{z[2]}⟩';summary=lambda A,B,k:f'⟨{loc(A)},{loc(B)},{k}⟩'
 header=lambda deps:'\n'.join('import '+d for d in deps)+f'\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nnamespace {ns}\nopen BB6Coverage BB6Coverage.Agent31Pump BB6.Agent7F344Controller\n'
 files=[];chunks=[];parts=[];leafs=[]
 for ri,r0 in enumerate(roots):
  _,z,end,cost,refs=rows[r0];start=z;assert refs;total=0;segments=[]
  for j in range(0,len(refs),a.chunk):
   cstart=z;cks=0;crefs=refs[j:j+a.chunk]
   for r in crefs:
    width,entry,exit,ck,_=rows[r];assert width==m
    q,h,w=z;Q,H,W=exit;assert 0<h<=n and 0<=H<=m+1 and 0<=W<=mask
    if h<=m:assert entry==(q,h,w&mask);z=(Q,H,W+((w>>m)<<m))
    else:assert entry==(q,h-m,w>>m);z=(Q,H+m,(w&mask)+(W<<m))
    cks+=ck
   total+=cks;name=f'root{n}_{ri}Seg{j//a.chunk}'
   segments.append((name,cstart,z,cks));chunks.append(f'theorem {name} : Good table {n} {summary(cstart,z,cks)} :=\n  scan_sound bankGood{m} {loc(cstart)} {loc(z)} {cks} [{",".join(str(ids[r]) for r in crefs)}] (by decide)\n')
  assert z==end and total==cost;parts.append(segments);leafs.append(summary(start,end,cost))
 for j in range(0,len(chunks),a.group):
  name=f'{base}SegPart{j//a.group:04d}';(a.out/(name+'.lean')).write_text(header([prev])+''.join(chunks[j:j+a.group])+f'end {ns}\n');files.append(name)
 lines=[header(files),f'''theorem good_join{n} {{p : PartialMachine}} {{n : Nat}} {{a b c : Local}} {{k l total : Nat}}
    (hk : k+l=total) (h : Good p n ⟨a,b,k⟩) (h' : Good p n ⟨b,c,l⟩) : Good p n ⟨a,c,total⟩ := by
  subst total
  intro L R
  exact join0 (h L R) (h' L R)
''']
 goods=[]
 for ri,seg in enumerate(parts):
  def join(a,b):
   if b-a==1:return seg[a]
   c=(a+b)//2;left,A,B,k=join(a,c);right,B1,C,l=join(c,b);assert B==B1
   name=f'root{n}_{ri}Join{a}_{b}';lines.append(f'theorem {name} : Good table {n} {summary(A,C,k+l)} :=\n  @good_join{n} table {n} {loc(A)} {loc(B)} {loc(C)} {k} {l} {k+l} rfl {left} {right}')
   return name,A,C,k+l
  name,A,B,k=join(0,len(seg));assert summary(A,B,k)==leafs[ri];goods.append(f'(leaf_good table {n} {leafs[ri]} [] {name})')
 def tree(xs,join):
  if len(xs)==1:return xs[0]
  return f'({join} {tree(xs[::2],join)} {tree(xs[1::2],join)})'
 lines.extend([f'def bank{n} : Bank := {tree([f"(Bank.leaf {s} [])" for s in leafs],"Bank.fork")}',f'theorem bankGood{n} : BankGood table {n} bank{n} := {tree(goods,"fork_good")}',f'#print axioms bankGood{n}',f'end {ns}'])
 (a.out/(base+'.lean')).write_text('\n'.join(lines)+'\n');print(f'width {n}: {len(roots)} roots, {len(chunks)} checked segments, {len(files)} segment modules')
if __name__=='__main__':main()
