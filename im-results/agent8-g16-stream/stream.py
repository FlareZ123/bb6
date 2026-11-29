"""Exact G16 event-stream acceleration (no fixed-width arithmetic)."""
class Base:
    passive_only=False
    def __init__(self):self.t=-1
    def next(self):
        self.t+=1
        return self.t,2,0

class Stream:
    def __init__(self,source,a):
        self.source=source;self.a=a
        self.seen={};self.history=None
        self.cycle=None;self.phase=0;self.shift=0;self.duration=0
        self.passive_only=False
    def next(self):
        while self.cycle is None:
            ev=self.source.next()
            if ev is None or self.source.passive_only:
                self.source=None;self.history=None;self.seen.clear();self.cycle=[]
                return None
            t,d,p=ev
            if p==0:
                if self.history is None:self.history=[]
                old=self.seen.get(self.a)
                if old is not None:
                    j,old_t=old
                    self.duration=t-old_t
                    self.cycle=self.history[j:]
                    self.shift=self.duration
                    self.history=None;self.seen.clear();self.source=None
                    self.passive_only=all(v<0 for _,v in self.cycle)
                    break
                self.seen[self.a]=(len(self.history),t)
            if d<0:self.a-=d;continue
            r=self.a+d
            if r%2:self.a=(r+9)//2;v=-((r+3)//2)
            else:self.a=r//2+2;v=r//2-2
            assert v>=0 or r%2
            if self.history is not None:self.history.append((t,v))
            return t,v,None
        if not self.cycle:return None
        p=self.phase;t,d=self.cycle[p];self.phase+=1
        t+=self.shift
        if self.phase==len(self.cycle):self.phase=0;self.shift+=self.duration
        return t,d,p

def orbit(limit):
    src=Stream(Base(),9);a=10;depth=2
    for k in range(limit):
        while True:
            ev=src.next()
            if ev is None or src.passive_only:return 'trap',k
            t,d,_=ev
            if d<0:a-=d;continue
            P=a+d+2;u=P+2;break
        print(k+1,t,P,depth,flush=True)
        if u&(u-1)==0:return 'hit',k+1
        digits=[]
        while P%2==0:
            digits.append(P//2+1);P=P//2-1
        digits.extend([(P+1)//2+3,(P+1)//2])
        for x in digits[:-1]:src=Stream(src,x)
        a=digits[-1];depth+=len(digits)-1
    return 'limit',limit

if __name__=='__main__':
    import sys,time
    t=time.monotonic();print(orbit(int(sys.argv[1])));print('seconds',time.monotonic()-t)
