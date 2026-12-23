from itertools import product
from functools import lru_cache
@lru_cache(None)
def span(cols):
    a={0}
    for c in cols: a |= {x^c for x in a}
    return tuple(sorted(a))
@lru_cache(None)
def test(u,v):
    # Each row is the truth table on distinct suffix syndromes.
    # Duplicating equal columns never changes the number of distinct rows.
    k=len(set(u)&set(v))
    total=0
    for b in range(8):
        rows={tuple(x^y==b for y in v) for x in u}
        possible=any(any(row) for row in rows)
        expect=k+int(len(u)>k) if possible else 1
        if len(rows)!=expect: raise ValueError((u,v,b,rows,expect))
        total+=possible
    return total
for n in range(1,7):
    count=sat=0
    for a in product(range(8), repeat=n):
        # Enumerate all ordered matrices; any subset cut permutes to a prefix.
        for i in range(n+1):
            sat+=test(span(a[:i]),span(a[i:]))
            count+=8
    print(n,count,sat,count-sat,test.cache_info().currsize,flush=True)
