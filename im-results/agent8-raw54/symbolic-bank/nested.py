import synth,macros,json,itertools
from pathlib import Path
rows=Path('remaining187.txt').read_text().splitlines()

def fit(id,name,q,l,r,Q,L,R):
    p=synth.decode(rows[id]); z=(q,tuple(l),tuple(r));g=(Q,tuple(L),tuple(R));z0=synth.evaluate(z,0);z1=synth.evaluate(z,1);g0=synth.evaluate(g,0);g1=synth.evaluate(g,1)
    try:a,b=macros.fixed_macro(p,z0,z1,g0,g1)
    except ValueError as e:print(id,name,'trace fail',e,flush=True);return False
    base=len(a)-1;slope=len(b)-len(a)
    print(id,name,'cost',base,slope,flush=True)
    ph,n=macros.prove_general(p,z,g,base,slope,a,b,100000)
    if ph:
        print('FOUND',id,name,len(ph),n,flush=True)
        with open('nested.jsonl','a') as f:f.write(json.dumps(dict(id=id,name=name,initial=z,goal=g,base=base,slope=slope,phases=ph))+'\n')
        return True
    print('FAIL',id,name,n,flush=True);return False

def w(s):return list(s)
def mk(*x):return [a for b in x for a in (list(b) if not b.startswith('*') else [b])]

def try56():
    # inner arbitrary-tail absorption, a = k+2
    for i in range(3):
        if fit(56,'inner',3,mk('00','1'*i,'*1','1'*(2-i),'01','L'),[],3,mk('00','1'*i,'*1','1'*(5-i),'L'),[]):break
    # final sweep D a=k+2 => A n=k+3
    for i in range(3):
        if fit(56,'finish',3,mk('00','1'*i,'*1','1'*(2-i)),[],0,[],mk('10','1'*i,'*1','1'*(3-i))):break
    # convert A n=4k+c to D with 2k+2 repeats 01 (block 0101)
    for c in [1,3]:
        found=False
        for i in range(c+1):
            for j in range(3):
                if fit(56,'entry'+str(c),0,[],mk('10','1'*i,'*1111','1'*(c-i)),3,mk('0011','01'*j,'*0101','01'*(2-j)),[]):found=True;break
            if found:break

def try126():
    for i in range(3):
        if fit(126,'inner',3,mk('00','1'*i,'*1','1'*(2-i),'011','L'),[],3,mk('00','1'*i,'*1','1'*(6-i),'L'),[]):break
    for i in range(3):
        if fit(126,'finish',3,mk('00','1'*i,'*1','1'*(2-i)),[],5,[],mk('10','1'*i,'*1','1'*(3-i))):break
    for i in range(3):
        if fit(126,'lastblock',3,mk('00','1'*i,'*1','1'*(2-i),'01111'),[],3,mk('00','1'*i,'*1','1'*(8-i)),[]):break
    # F n=3k+3 gives D 00 11 (011)^k 01111
    for i in range(4):
        if fit(126,'entry3',5,[],mk('10','1'*i,'*111','1'*(3-i)),3,mk('0011','*011','01111'),[]):break
    # F n=3k+4 gives D 00 1111 (011)^k 01111
    for i in range(5):
        if fit(126,'entry4',5,[],mk('10','1'*i,'*111','1'*(4-i)),3,mk('001111','*011','01111'),[]):break
    # F n=3k+11 gives D 00 11 00 11 (011)^(k+2) 01111
    found=False
    for i in range(12):
        for j in range(3):
            if fit(126,'entry11',5,[],mk('10','1'*i,'*111','1'*(11-i)),3,mk('00110011','011'*j,'*011','011'*(2-j),'01111'),[]):found=True;break
        if found:break
    # exceptional first stage for double zero; n=3k+14 and remaining k+1 blocks? check D after 229+5*k
    # n=14 D 00 1^16 01111 ; for n17 D a16 011 01111. 
    # input D 00 11 00 11 (011)^(k+3) 01111
    for j in range(4):
        if fit(126,'doublezero',3,mk('00110011','011'*j,'*011','011'*(3-j),'01111'),[],3,mk('00'+'1'*16,'*011','01111'),[]):break

if __name__=='__main__':try56();try126()
