# Check the three formulas against b_P∘D or D∘b_P (up to shift) on all 2^n inputs, and check b_P is an involution.
import itertools
A=lambda x1,x2,x3,x4,x5:(x2+x3+(x1+x2)*(x3*x4+(x3+x4+1)*x5))%2
B=lambda x1,x2,x3,x4,x5:(x2+x3+x1*(x3+1)*x4+x2*(x4+1)*x5)%2
C=lambda x1,x2,x3,x4,x5:(x2+(x1+x2)*(x3*x4+x3*x5+x3+x4*x5)+x3*(x4+x5)+x4*x5)%2
def bP(P,x):  # x list (cyclic); flip i if (x[i-1],x[i+1],x[i+2])==P
    n=len(x);return [x[i]^((x[i-1],x[(i+1)%n],x[(i+2)%n])==P) for i in range(n)]
D=lambda x:[x[i]^x[(i+1)%len(x)] for i in range(len(x))]
def ca(f,x):n=len(x);return [f(*[x[(i+k)%n] for k in range(5)]) for i in range(n)]
def shifteq(a,b):
    n=len(a);return [s for s in range(-6,7) if all(a[i]==b[(i+s)%n] for i in range(n))]
import random
random.seed(1)
for name,f in [('A',A),('B',B),('C',C)]:
  for P in [(1,0,1),(0,1,0)]:
    for comp in ['bD','Db']:
      ok=None
      for n in range(7,15):
        for x in itertools.product([0,1],repeat=n):
          x=list(x);y=ca(f,x);z=bP(P,D(x)) if comp=='bD' else D(bP(P,x))
          s=set(shifteq(z,y))
          ok=s if ok is None else ok&s
          if not ok:break
        if not ok:break
      if ok:print(name,P,comp,'shift',sorted(ok))
for P in [(1,0,1),(0,1,0)]:
  bad=sum(bP(P,bP(P,list(x)))!=list(x) for n in range(5,15) for x in itertools.product([0,1],repeat=n))
  print('involution',P,'failures',bad)
