"""Exact subset DP for F(x)=[Mx=0]. Compare minimum width and total residual count."""
import random,json,time,os,pathlib,itertools
P=pathlib.Path
def solve(a):
    n=len(a); N=1<<n
    ranks=bytearray(N)
    def visit(mask,i,b):
        ranks[mask]=len(b)
        for j in range(i,n):
            v=a[j]
            while v and v.bit_length() in b:v^=b[v.bit_length()]
            visit(mask|1<<j,j+1,{**b,v.bit_length():v} if v else b)
    visit(0,0,{})
    w=[(1<<(r+ranks[N-1-i]-ranks[-1]))+int(ranks[N-1-i]<ranks[-1]) for i,r in enumerate(ranks)]
    peak=[1]*N; vol=[1]*N
    for i in range(1,N):
        t=i;p=v=10**12
        while t:
            j=i^(t&-t);t&=t-1
            p=min(p,peak[j]);v=min(v,vol[j])
        peak[i]=max(w[i],p);vol[i]=v+w[i]
    cap=peak[-1]; constrained=[10**12]*N;constrained[0]=1
    for i in range(1,N):
        if w[i]>cap:continue
        t=i
        while t:
            j=i^(t&-t);t&=t-1
            constrained[i]=min(constrained[i],constrained[j]+w[i])
    def trace(d):
        i=N-1;order=[]
        while i:
            j=next(j for j in range(n) if i>>j&1 and d[i^(1<<j)]+w[i]==d[i])
            i^=1<<j;order.append(j)
        return order[::-1]
    return [cap,vol[-1],constrained[-1],trace(vol),trace(constrained)]
def save(file,data):
    tmp=P(file+'.tmp');tmp.write_text(json.dumps(data)+'\n');tmp.replace(file)
if __name__=='__main__':
    f=P('state.json')
    s=json.loads(f.read_text()) if f.exists() else dict(next=0,hits=0,best=0)
    while True:
        i=s['next'];rng=random.Random(i);n=6+min(11,i//100,i%12);r=rng.randrange(2,n)
        a=[rng.randrange(1,1<<r) for _ in range(n)]
        z=solve(a);gap=z[2]-z[1]
        if gap:
            s['hits']+=1
            if gap>s['best'] or n<s.get('smallest',100):
                save('witness-%d.json'%i,dict(seed=i,columns=a,result=z))
                s.update(best=max(gap,s['best']),smallest=min(n,s.get('smallest',100)))
        s.update(next=i+1,updated=time.time(),last=z[:3])
        if i%10==0 or gap:save('state.json',s)
        if i%50==0:time.sleep(1)
