"""Finite checks behind README.md. D(x)_i=x_i+x_{i+1}; b_P flips cell i iff (x_{i-1},x_{i+1},x_{i+2})=P."""
import itertools as I, numpy as np, sys, functools
from leo import R, push, margins
W=lambda n:I.product((0,1),repeat=n)
def beta(u,P):
    n=len(u);o=[]
    for i in range(n):
        c=[(u[j]==p if 0<=j<n else None) for j,p in zip((i-1,i+1,i+2),P)]
        o.append(u[i] if False in c else None if None in c else 1-u[i])
    return o
def diff(u): return tuple(a^b for a,b in zip(u,u[1:]))
@functools.lru_cache(maxsize=None)
def word_moves(w,P,E=2):
    """all (el,er,y) with Cyl(y) inside D b_P(Cyl w), from u = b_P(w) with ends chosen and extended"""
    v=beta(w,P);near=[i for i,x in enumerate(v) if x is None];out={}
    for el in range(E+1):
        for er in range(E+1):
            for q in W(len(near)):
                u=list(v)
                for i,x in zip(near,q):u[i]=x
                for p in W(el+er):
                    U=list(p[:el])+u+list(p[el:])
                    if beta(U,P)[el:el+len(w)]==list(w): out.setdefault((el,er),set()).add(diff(U))
    return out
def end_moves(side,k,P,E=2):
    M={}
    for w in W(k):
        v=beta(w,P);S=set()
        rng=range(1,k) if side=='R' else range(0,k-2)      # cells of b(w) not hidden by the far end
        near=[i for i in rng if v[i] is None]
        for q in W(len(near)):
            u=list(v)
            for i,x in zip(near,q):u[i]=x
            u=[u[i] for i in rng]
            for e in range(E+1):
                for p in W(e):
                    if side=='R':
                        U=u+list(p);z=beta(U,P);ok=z[1:k-1]==list(w[2:k]);c=e-1
                    else:
                        U=list(p)+u;z=beta(U,P);ok=z[e:e+k-4]==list(w[:k-4]);c=e
                    if ok:S.add((c,diff(U)))
        M[w]=S
    return M
def value(side,k,P,N,E=2):
    num=lambda y:int(''.join(map(str,y)),2)
    M=end_moves(side,k,P,E);V=[0]*(1<<k);h=[]
    G=[]
    for w in W(k):
        m=[]
        for c,y in M[w]:
            r=k-len(y)
            if r<=0:t=[num(y[-k:] if side=='R' else y[:k])]
            else:t=[num(x+y if side=='R' else y+x) for x in W(r)]
            m.append((c,t))
        G.append(m)
    for _ in range(N):
        V=[min(c+max(V[z] for z in t) for c,t in m) for m in G];h.append(max(V))
    return h
def main(name,P,f,K=9,N=45,E=2):
    # 1 involution, 2 the rule is D o b_P
    for w in W(9):
        assert beta(beta(w,P),P)[3:5]==list(w[3:5]) if None not in beta(w,P)[1:7] else 1
    for w in W(5):
        z=beta((0,)+w+(0,0),P)
        b=lambda a,b_,c,d:b_^((a,c,d)==P)
        assert f(*w)%2==b(*w[:4])^b(*w[1:])
    assert margins(f)[0]==(2,0)   # so push() with margins (2,0) gives exact images
    # 3 every word move is a true inclusion for the rule itself (exact image, lengths 1..8)
    # f uses y_i=psi(x_i..x_{i+4}), so b acts on cell i+1: images shift by one cell
    for n in range(1,9):
        for w in W(n):
            S=np.zeros(1<<n,bool);S[int(''.join(map(str,w)),2)]=1
            T,a=push(f,S,0,2,0);s=T.size.bit_length()-1
            for (el,er),ys in word_moves(w,P).items():
                for y in ys:
                    lo=-1-el; # y occupies cells lo..lo+len(y)-1
                    L=min(a,lo);H=max(a+s,lo+len(y));free=[i for i in range(L,H) if not lo<=i<lo+len(y)]
                    for q in W(len(free)):
                        c=dict(zip(free,q));c.update({lo+i:t for i,t in enumerate(y)})
                        j=0
                        for i in range(a,a+s):j=j<<1|c[i]
                        assert T[j],(w,y)
    print(name,'moves verified against the rule, lengths 1-8',flush=True)
    # 4 words shorter than K
    for n in range(1,K):
        worst=exact=0
        for w in W(n):
            seen={w};fr=[w];t=0;ok=False
            while fr and not ok and t<60:
                t+=1;nf=[]
                for u in fr:
                    for ys in word_moves(u,P).values():
                        for y in ys:
                            if len(y)<n:ok=True
                            elif len(y)<=n+4 and y not in seen:seen.add(y);nf.append(y)
                    if ok:break
                fr=nf
            if not ok:            # single cylinders do not suffice: take the exact image until it is everything
                S=np.zeros(1<<n,bool);S[int(''.join(map(str,w)),2)]=1;t=0
                while not S.all():
                    z=push(f,S,0,2,0);assert z is not None,(name,w,'window too large')
                    S=z[0];t+=1
                exact+=1
            worst=max(worst,t)
        print(name,'length',n,'reaches a shorter word, or everything, in <=',worst,'(exact image used for',exact,'words)',flush=True)
    l,r=value('L',K,P,N,E),value('R',K,P,N,E)
    print(name,'K',K,'first t with L+R<0:',next((i+1 for i in range(N) if l[i]+r[i]<0),None),l[-1],r[-1],flush=True)
if __name__=='__main__':
    # find how C factors: C=g o D
    g={}
    for w in W(5):
        d=diff(w);assert g.setdefault(d,R['C'](*w)%2)==R['C'](*w)%2
    assert all(g[d]==d[1]^((d[0],d[2],d[3])==(0,1,0)) for d in W(4)); print('C = b_010 o D')
    assert all(R['A'](*w)%2==(lambda d:d[1]^((d[0],d[2],d[3])==(1,0,1)))(diff(w)) for w in W(5)); print('A = b_101 o D')
    # paper's formulas as printed are the lambdas in leo.R
    main('B',(1,0,1),R['B'])
    main("C'",(0,1,0),lambda a,b,c,d,e:(b+(a+1)*c*(d+1)+c+(b+1)*d*(e+1))%2,K=10,N=80,E=3)
