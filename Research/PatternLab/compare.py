from audit import seed, cases, states
from search import *
def experiment():
 for title,plans in [
   ('initial', [{0:[p]} for p in inside if p not in seed]),
   ('pinned', [{t:[p] for t in range(6)} for p in inside]),
   ('pulse', [{t:[p]} for t in range(6) for p in inside if p not in states(None)[t]]),
   ('two', [{t:[p],u:[q]} for t,u in combinations(range(6),2) for p,q in product(inside,repeat=2)
     if p not in states(None)[t] and q not in run(seed,{t:[p]},u)])]:
  count=Counter(kind(run(seed,plan)) for plan in plans)
  print(title,len(plans),count)
 for c in cases[1:]:
  t,p=c; target=kind(states(c)[10])
  print(c,target,Counter(kind(run(seed^{z},{t:[p]})) for z in cells))
if __name__=='__main__':experiment()
def feedback():
 for mode in ['block','blink','glide']:
  solved=[]
  for z in cells:
   a=seed^{z}
   options=[(t,p) for t in range(6) for p in inside if kind(run(a,{t:[p]}))==mode]
   if options:solved.append((z,options[0]))
  print(mode,len(solved),solved)
if __name__=='__main__':feedback()
