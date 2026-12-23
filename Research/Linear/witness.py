from itertools import permutations,product
from collections import defaultdict
a=[5,1,6,2,1,7,7,7,7]
def valid(x):
    s=0
    for b,c in zip(x,a):
        if b:s^=c
    return s==0
table=[(x,valid(x)) for x in product(range(2),repeat=9)]
width={}
for mask in range(512):
    rows=defaultdict(list)
    for x,y in table:rows[tuple(b for j,b in enumerate(x) if mask>>j&1)].append(y)
    width[mask]=len(set(map(tuple,rows.values())))
best={}
for p in permutations(range(9)):
    m=0;w=[1]
    for j in p:
        m|=1<<j;w.append(width[m])
    h=max(w)
    if h not in best or sum(w)<best[h][0]:best[h]=(sum(w),p,w)
print(sorted(best.items())[:3])
assert min(best)==3 and best[3][0]==25 and min(v[0] for v in best.values())==24
