from search import solve
from itertools import permutations
from random import Random
for i in range(40):
    g=Random(i);a=[g.randrange(8) for _ in range(6)]
    def span(b):
        s={0}
        for x in b:s|={x^v for v in s}
        return s
    def cost(p):
        b=[a[j] for j in p]
        w=[len({tuple(x==y for y in sorted(span(b[k:]))) for x in span(b[:k])}) for k in range(7)]
        return max(w),sum(w)
    z=[cost(p) for p in permutations(range(6))]
    h,v,c,q,t=solve(a)
    assert min(z)==(h,c) and min(y for x,y in z)==v and cost(q)[1]==v and cost(t)==(h,c)
print('40 x 720 OK')
