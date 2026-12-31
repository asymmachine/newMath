"""Independent short-word check for G = D∘b_P (second implementation, written separately from ../verify.py).
Exact one-step image of a union of cylinders S on an interval of length m: y on an interval of length m+2 is in G(S)
iff for some c, x = b(z) restricted to the interval lies in S, where z_0=c, z_{k+1}=z_k^y_k (z has length m+3),
x_i = z_{i+1} ^ [(z_i, z_{i+2}, z_{i+3}) == P].  (y on [a-1,b+1) determines z on [a-1,b+2) up to the bit c.)"""
import numpy as np, sys, itertools
def image(S,m,P):
    n=m+2; Y=np.arange(1<<n,dtype=np.int64); out=np.zeros(1<<n,bool)
    yb=[(Y>>k)&1 for k in range(n)]
    for c in (0,1):
        z=[np.full(1<<n,c,np.int64)]
        for k in range(n): z.append(z[-1]^yb[k])
        idx=np.zeros(1<<n,np.int64)
        for i in range(m):
            f=((z[i]==P[0])&(z[i+2]==P[1])&(z[i+3]==P[2])).astype(np.int64)
            idx|=(z[i+1]^f)<<i
        out|=S[idx]
    return out,n
def contained(S,m,maxlen):
    """all (len, word) with the cylinder on some subinterval of length <= maxlen contained in S"""
    res=[]
    for q in range(0,maxlen+1):
        for p in range(0,m-q+1):
            A=S.reshape(1<<(m-p-q),1<<q,1<<p).all(axis=(0,2))
            for v in np.flatnonzero(A): res.append((q,int(v)))
    return res
def run(P,K,maxsteps=30,cap=22,ns=None):
    for n in (ns or range(1,K)):
        worst=0;used_exact=0
        import os; lo,hi=map(int,os.environ.get("WR","0,99999").split(",")); hi=min(hi,1<<n)
        for w in range(lo,hi):
            # BFS over single cylinders (exact one-step containment), words up to length n+4
            seen={(n,w)};fr=[(n,w)];t=0;done=False
            while fr and not done and t<maxsteps:
                t+=1;nf=[]
                for (m,u) in fr:
                    S=np.zeros(1<<m,bool);S[u]=True
                    I,mm=image(S,m,P)
                    if I.all(): done=True;break
                    for (q,v) in contained(I,mm,min(n+4,mm)):
                        if q<n: done=True;break
                        if (q,v) not in seen: seen.add((q,v));nf.append((q,v))
                    if done:break
                fr=nf
            if not done:
                # exact union iteration
                S=np.zeros(1<<n,bool);S[w]=True;m=n;t=0
                while True:
                    S,m=image(S,m,P);t+=1
                    if S.all() or any(q<n for q,_ in contained(S,m,n-1)):break
                    assert m+2<=cap,(P,n,w,'cap reached')
                used_exact+=1
            worst=max(worst,t)
        print(P,'length',n,'all words reach shorter/full; max steps',worst,'exact-union used',used_exact,flush=True)
if __name__=='__main__':
    P=tuple(map(int,sys.argv[1]));run(P,int(sys.argv[2]),ns=list(map(int,sys.argv[3:])) or None)
