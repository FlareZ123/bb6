"""H362 upstream internal era engine, in target D0/D1/B0 names.
Transcription of stepA0ZGo, stepIntZ, sweepLZ, split01RZ from pinned
272ee417... Proof.lean. This is diagnostic only; Lean source checks the new
counted outer identities, not this interpreter.
"""
def a0(l,z,zs):
    while True:
        if z==0:
            if not zs: return ('D','0111'+l,[])
            if zs[0]>0: l='11'+l;z=zs[0]-1;zs=zs[1:];continue
            if len(zs)==1:return ('D','1'+l,[])
            return ('0','1'+l,[zs[1]+1]+zs[2:])
        if z==1:
            if not zs:return ('D','1001'+l,[])
            return ('1','01'+l,zs)
        return ('0','01'+l,[z-2]+zs)
def step(mode,l,zs):
    if mode=='1':
        while zs and zs[0]==1:
            l='10'+l;zs=zs[1:]
        if not zs:return ('D','10'+l,[])
        if zs[0]==0:
            if len(zs)==1:return ('D','0100'+l,[])
            if zs[1]==0:return ('H',l,zs)
            return a0('00'+l,zs[1]-1,zs[2:])
        return ('0','10'+l,[zs[0]-2]+zs[1:])
    if mode=='0':
        while True:
            if l.startswith('10') or l=='1':l=l[2:];zs=[1]+zs
            elif l.startswith('010') or l=='01':l=l[3:];zs=[2]+zs
            else:break
        lp=l.ljust(3,'0')
        if lp[0]=='1':return ('1',l[2:],[1]+zs)
        if lp[1]=='1':return ('1',l[3:],[2]+zs)
        return a0('1'+l[2:],0,zs)
    raise ValueError(mode)
def era(l,cap=10000):
    m='0';z=[]
    for i in range(cap):
        m,l,z=step(m,l,z);l=l.rstrip('0')
        if m in 'DH':return m,l,z,i+1
    return 'long',l,z,cap
def main():
    import re
    l='011'; n=5000
    for i in range(n):
        m,l,z,_=era(l)
        assert m=='D',(i,m,l,z)
        blocks=l.split('00')
        for k,b in enumerate(blocks):
            a=re.fullmatch(r'(0?)(10)*(1+)',b)
            assert a,(i,k,b)
            if k<len(blocks)-1:assert len(a[3])%2==1
            else:assert len(a[3])%2==0 or len(a[3])==1
            if k>0:assert not a[1]
    print('sample completed',n)
    print('prepared counterexamples',era('011011'),era('0100100101'))
if __name__=='__main__':main()
