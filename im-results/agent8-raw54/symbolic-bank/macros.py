import synth, json,sys
from pathlib import Path

def trace_to(p,z,pred,limit=100000):
    out=[z]
    for i in range(limit):
        z=synth.step(p,z)
        if z is None:raise ValueError('hit hole')
        out.append(z)
        if pred(z):return out
    raise ValueError('timeout')

def prove_general(p,initial,goal,base,slope,trace0,trace1,budget=150000):
    assert synth.evaluate(initial,0)==trace0[0] and synth.evaluate(initial,1)==trace1[0]
    assert synth.evaluate(goal,0)==trace0[-1] and synth.evaluate(goal,1)==trace1[-1]
    assert len(trace0)==base+1 and len(trace1)==base+slope+1
    prover=synth.Prover(p);stack=[(initial,0,0,())];seen=set()
    while stack:
        cur,b,s,phases=stack.pop();key=cur,b,s
        if key in seen:continue
        seen.add(key)
        if len(seen)>budget:break
        if b==base and s==slope and cur==goal:return phases,len(seen)
        if b>base or s>slope:continue
        if synth.evaluate(cur,0)!=trace0[b] or synth.evaluate(cur,1)!=trace1[b+s]:continue
        cand=[]
        for dst,phase in prover.cuts(cur):cand.append((dst,b,s,phases+(phase,)))
        for dst,n,phase in prover.sweeps(cur,slope-s):cand.append((dst,b,s+n,phases+(phase,)))
        dst=synth.step(p,cur)
        if dst is not None and b<base:
            if phases and phases[-1][0]=='bridge':cand.append((dst,b+1,s,phases[:-1]+(('bridge',phases[-1][1]+1),)))
            else:cand.append((dst,b+1,s,phases+(('bridge',1),)))
        stack.extend(cand)
    return None,len(seen)

def fixed_macro(p,z,z1,goal0,goal1):
    a=trace_to(p,z,lambda x:x==goal0);b=trace_to(p,z1,lambda x:x==goal1)
    return a,b

def try_quad(id):
    p=synth.decode(Path('remaining187.txt').read_text().splitlines()[id]);
    z=lambda n:(1,tuple('01'),tuple('1'*n))
    for c,inc in [(3,6),(4,2),(5,3),(6,4)]:
        a,b=fixed_macro(p,z(c),z(c+5),z(c+inc),z(c+inc+5));base=len(a)-1;slope=len(b)-len(a)
        print('start',id,c,inc,base,slope,flush=True)
        found=False
        for i in range(c+1):
            initial=(1,tuple('01'),tuple('1'*i)+('*11111',)+tuple('1'*(c-i)))
            for j in range(c+inc+1):
                goal=(1,tuple('01'),tuple('1'*j)+('*11111',)+tuple('1'*(c+inc-j)))
                proof,n=prove_general(p,initial,goal,base,slope,a,b,20000)
                if proof:
                    print('FOUND',id,c,i,j,len(proof),n,flush=True);print(json.dumps({'id':id,'c':c,'inc':inc,'initial':initial,'goal':goal,'base':base,'slope':slope,'phases':proof}),file=open('quad.jsonl','a'));found=True;break
            if found:break
        if not found:print('FAIL',id,c,flush=True)
if __name__=='__main__':
    for id in [177,180]:try_quad(id)
