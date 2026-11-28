"""Generate compact Lean certificate chunks from proposed F421 stop times."""
from pathlib import Path
from bisect import insort, bisect_right
import argparse
from interval_certificate import generate, check, LIVES, CREDITS


def gap(a,b,xs):
    result=0; n=len(xs)
    for x in xs:
        if b<=x: return result+((b-a)<<n)
        result+=(x-a)<<n
        a=x; n-=1
    return result+b-a


def make(h):
    rs,counts,_=generate(h)
    base=sum(r.stop>h for r in rs[:8]); pending=sorted(r.stop for r in rs[:8] if r.stop<=h)
    states=[(base,pending[:])]; events=[]
    for t,r in enumerate(rs[8:]):
        n=len(pending); cnt=base+n; assert cnt==counts[t]
        es=pending[bisect_right(pending,t+1):]
        cost=gap(t+1,min(r.stop,h),es); initial=1<<(n+1)
        if r.stop<=h:
            assert cost==initial
            e=(cnt,base,0); insort(es,r.stop)
        else:
            assert cost<initial
            e=(cnt,base,initial-cost); base+=1
        pending=es; events.append(e); states.append((base,pending[:]))
    assert states[-1]==(counts[-1],[])
    # Independent exact endpoint check against the segment-tree evaluator.
    pairs,_=check(rs,h)
    prev=0; last=CREDITS[-1]; tags=[]
    for j,r in enumerate(rs[:8]):
        if r.stop>h:
            cost=sum(8<<(sum(x.start<=t<x.stop for x in rs[:j])) for t in range(h))
            tags.append(((LIVES[j]<<(j+3))-cost,CREDITS[j]))
    for cnt,b,rem in events:
        last+=(16<<cnt)-1
        if rem: tags.append(((8<<b)*rem,last))
    decoded=[]
    for j,(p,q) in enumerate(tags):
        decoded.append((p,q-prev-(4<<j)));prev=q
    assert decoded==pairs
    return rs,states,events


def fmt_state(s): return f'⟨{s[0]},[{",".join(map(str,s[1]))}]⟩'
def fmt_events(es): return '['+','.join(f'⟨{c},{b},{r}⟩' for c,b,r in es)+']'

def write(h,chunk,out):
    rs,states,events=make(h)
    out.mkdir(exist_ok=True)
    head=['import F421PendingReplay','open F421PendingCore F421PendingReplay F421IntervalCertificate F421IntervalFast F421PhysicalLedger','set_option maxRecDepth 1000000','set_option maxHeartbeats 0','namespace F421PendingData']
    initial='def initial : List Row := ['+','.join(f'⟨0,{r.stop},{LIVES[j]<<(j+3)},{CREDITS[j]}⟩' for j,r in enumerate(rs[:8]))+']'
    lines=head+[initial, f'def start : Core := {fmt_state(states[0])}',f'def finish : Core := {fmt_state(states[-1])}',f'theorem start_eq : initCore {h} modelEmpty initial = start := by decide +kernel',f'theorem initial_ok : (checkRows 4 {h} (empty {max(1,h.bit_length())}) initial).isSome = true := by decide +kernel',f'theorem initial_valid : validRows 4 {h} [] initial := by',f'  cases he : checkRows 4 {h} (empty {max(1,h.bit_length())}) initial with','  | none => have hh:=initial_ok; simp [he] at hh','  | some s => exact (checkRows_sound 4 '+str(h)+' _ s [] initial (state_empty '+str(max(1,h.bit_length()))+' 4 '+str(h)+') (by decide) he).1','theorem initial_born : Born 0 initial := by intro r hr; simp [initial] at hr; rcases hr with h|h|h|h|h|h|h|h <;> subst r <;> decide','end F421PendingData']
    (out/'F421PendingInitial.lean').write_text('\n'.join(lines)+'\n')
    stops=[r.stop for r in rs[8:]]
    for j,t in enumerate(range(0,h,chunk)):
        n=min(chunk,h-t); e=t+n
        lines=['import F421PendingInitial','open F421PendingCore F421PendingReplay F421IntervalCertificate F421IntervalFast F421PhysicalLedger','set_option maxRecDepth 1000000','set_option maxHeartbeats 0','namespace F421PendingData',f'def st{j} : Core := {fmt_state(states[t])}',f'def en{j} : Core := {fmt_state(states[e])}',f'def xs{j} : List Nat := [{",".join(map(str,stops[t:e]))}]',f'def ev{j} : List Event := {fmt_events(events[t:e])}',f'theorem part{j} : run {h} 4 {t} st{j} xs{j} = some (en{j},ev{j}) := by decide +kernel',f'theorem len{j} : xs{j}.length = {n} := by decide +kernel',f'#print axioms part{j}','end F421PendingData']
        (out/f'F421PendingPart{j:03}.lean').write_text('\n'.join(lines)+'\n')
    print('horizon',h,'chunks',(h+chunk-1)//chunk,'peak pending',max(len(xs) for _,xs in states),'max rem bits',max(r.bit_length() for _,_,r in events))

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--horizon',type=int,default=32750);p.add_argument('--chunk',type=int,default=128);p.add_argument('--out',type=Path,default=Path('pending-data'));a=p.parse_args();write(a.horizon,a.chunk,a.out)
