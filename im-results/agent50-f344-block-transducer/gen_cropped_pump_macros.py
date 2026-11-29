#!/usr/bin/env python3
"""Restrict each controller path to its visited block prefix, preserve arbitrary exterior."""
import re
from gen_finite_calls import Cert,ls
from gen_phase_prefixes import generate
from gen_anchor_gaps import header,cfg,unpack,write,trim
from anchor_verify_plan import packed,ones
from suffix_acceleration import T

def canon(s):return tuple(trim(list(s)))
def front(m,n,var):return f'frontB {n-1} {var}' if m else f'ent B 6 (sixes {n-1} ++ false::{var}) []'
def active_prefix(s,N):
 t=list(s);span=1
 for j in range(N):
  q=12;i=0
  for _ in range(10000000):
   if i<0:break
   if i>=len(t):t.append(0)
   span=max(span,i+1);tr=T[q,t[i]];assert tr is not None
   q,d,t[i],k=tr;i+=d
  else:raise RuntimeError('call cap')
  assert q==23 and t[0]<8
 s=list(s)+[0]*max(0,len(t)-len(s));assert s[span:]==t[span:]
 # One extra genuine block permits lookahead in the compressed call generator.
 span=min(len(s),span+1)
 return tuple(s[:span]),tuple(t[:span]),tuple(s[span:]),tuple(t)

def macro(i,r,out):
 name=f'PumpEntryMacro{i:03d}';ns='BB6.Agent50F344Finite.'+name
 m,n,h=r['mode'],r['n'],r['head'];top=h+m
 start=unpack(packed(1,h,ones(top,'330'*m+'6'*n+r['initial'])))
 if r['kind']=='full':end=unpack(packed(1,h+4,ones(top+4,'330'*m+'6'*(n+1)+r['final'])))
 else:
  q=r['q'];h2=top-4*r['block']-q%4;end=unpack(packed(q//4,h2,ones(top,r['controller']+r['final'])))
 initial=tuple(int(x,16) for x in r['initial'])+(0,)*8;s,expected,tail,whole=active_prefix(initial,r['calls']);assert canon(whole)==canon(int(x,16) for x in r['final']),i
 c=Cert();t,p=c.safe_path(r['calls'],s);assert t==expected,(i,t,expected)
 lines=header(['AnchorPadding'],ns)+c.lines
 lines += [f'def exterior : List Bool := bits {ls(tail)}',f'def initialBits : List Bool := tailBits {ls(s)} exterior',f'def finalBits : List Bool := tailBits {ls(t)} exterior',f'def macroInput : Z0 := {front(m,n,"initialBits")}']
 if r['kind']=='full':
  goal=front(m,n+1,'finalBits');proof=f'finite_frontier{"B" if m else "A"} {n-1} initialBits finalBits ({p} exterior)'
 else:
  pre,goal,nn,_,d=generate(m,n,r['calls']+1,i,True);assert nn==n and d['q']==r['q'] and d['i']==r['block'],i;lines.append(pre);goal=re.sub(r'\bt\b','finalBits',goal);proof=f'phase{i}_prefix initialBits finalBits ({p} exterior)'
 lines += [f'def macroOutput : Z0 := {goal}',f'theorem raw : Exec macroInput macroOutput := {proof}',f'def input : Z0 := {cfg(start)}',f'def output : Z0 := {cfg(end)}','theorem reached : EqExec input output :=','  eqExec_padding (zeq_of_pad_eq macroInput input rfl (by decide) (by decide))','    (zeq_of_pad_eq macroOutput output rfl (by decide) (by decide)) (exec_eq raw)','#print axioms reached']
 write(out,name,ns,lines);return start,end,len(s),len(initial)
