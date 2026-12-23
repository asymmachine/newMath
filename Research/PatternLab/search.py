from collections import Counter
from itertools import product,combinations
import random
D=[(i,j) for i,j in product(range(-1,2),repeat=2) if i or j]
def step(a):
 c=Counter((x+i,y+j) for x,y in a for i,j in D)
 return frozenset(p for p,v in c.items() if v==3 or v==2 and p in a)
def shifted(a,i,j):return frozenset((x+i,y+j) for x,y in a)
def kind(a):
 if not a:return 'empty'
 if len(a)>10:return '-'
 b=step(a)
 if a==b:return 'block' if len(a)==4 and len({x for x,y in a})==2 and len({y for x,y in a})==2 else 'still'
 if step(b)==a:return 'blink' if len(a)==3 else 'cycle'
 if len(a)==5 and any(step(step(step(b)))==shifted(a,i,j) for i,j in product((-1,1),repeat=2)):return 'glide'
 return '-'
cells=list(product(range(-2,3),repeat=2))
inside=list(product(range(-1,2),repeat=2))
def run(a,plan,T=10):
 for t in range(T):
  a=step(a|set(plan.get(t,[])))
 return a
if __name__=='__main__':
 r=random.Random(81)
 for k in range(12000):
  a=frozenset(r.sample(cells,r.randint(6,11)))
  if min(x for x,y in a)>-2 or max(x for x,y in a)<2 or min(y for x,y in a)>-2 or max(y for x,y in a)<2:continue
  base=kind(run(a,{}))
  if base not in ['block','empty','blink','glide']:continue
  d={base:None}
  b=a
  for t in range(6):
   for p in inside:
    if p not in b:
     end=run(b,{0:[p]},10-t)
     d.setdefault(kind(end),(t,p,sorted(end)))
   b=step(b)
  if set(['block','blink','glide']).issubset(d):
   print(k,sorted(a),d,flush=True)
   if 'empty' in d:break
