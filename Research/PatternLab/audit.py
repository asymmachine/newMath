from search import *
seed=frozenset([(-2,1),(-1,-2),(-1,-1),(-1,0),(-1,1),(-1,2),(0,2),(1,2),(2,-1),(2,0),(2,2)])
cases=[None,(1,(-1,1)),(1,(0,1)),(3,(-1,0))]
def states(c):
 a=seed; l=[a]
 for t in range(24):
  a=step(a|({c[1]} if c and t==c[0] else set())); l.append(a)
 return l
if __name__=="__main__":
    for c in cases:
     s=states(c)
     print(c,[(i,len(a),kind(a)) for i,a in enumerate(s[:12])],sorted(s[10]),[d for d in D if shifted(s[10],*d)==s[14]])
    for t in range(6):
     a=states(None)[t]
     print(t,sorted(a),[(p,kind(run(a,{0:[p]},10-t))) for p in inside if p not in a])
