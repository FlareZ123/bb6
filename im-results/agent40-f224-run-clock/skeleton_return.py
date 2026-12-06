"""Find repeated run skeletons with nonnegative ordinary-span growth.
A candidate is not a pump: exact time-stretched return remains to prove.
"""
from check import run_step
from b_return import marker_step

def spans(s):
    i=0
    while i+1<len(s):
        a=s[i]
        if a in (3,4) and s[i+1]==1:
            j=i+2
            while s[j:j+2]==(a,1):j+=2
            yield i,j,a
            i=j
        else:i+=1

def skeleton(s):
    key=[];counts=[];prev=0
    for pos,end,tile in spans(s):
        key.extend(s[prev:pos]);key.append(-tile)
        counts.append((end-pos)//2);prev=end
    key.extend(s[prev:])
    return tuple(key),counts

def main():
    s=(3,);states=[]
    for i in range(7599):
        states.append(s)
        s=run_step(s)
        assert s is not None
    a,b=states[941],states[7598]
    ka,ca=skeleton(a);kb,cb=skeleton(b)
    assert ka==kb
    d=[y-x for x,y in zip(ca,cb)]
    assert all(x>=0 for x in d)
    growth=[(p,t,m) for (p,e,t),m in zip(spans(a),d) if m]
    assert growth==[(2,3,376),(81,3,56),(89,3,96),(149,3,96),
        (211,3,112),(241,3,120),(255,3,120),(269,3,88),
        (278,3,12),(284,3,12),(290,3,12),(296,3,12),(302,3,2)]
    print('skeleton recurrence',941,7598,'start length',len(a),'end length',len(b))
    print('growth (start run offset, tile, added count)',growth)
    print('skeleton',ka)
    print('initial span counts',ca)
    print('later span counts',cb)
    print('No same-duration pump is implied; markers can cross the scanner boundary.')
if __name__=='__main__':main()
