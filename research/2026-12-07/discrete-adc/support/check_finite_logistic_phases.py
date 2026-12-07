from fractions import Fraction as F
from pathlib import Path
import json
N=16
coeff=[F(i*(N-i),N)for i in range(N+1)]
def code(r,i):
 z=min(F(N),max(F(0),r*coeff[i]))+F(1,2)
 return z.numerator//z.denominator
points=sorted({F(0),F(4)}|{F(2*k+1,2)/a for a in coeff if a for k in range(N)if 0<F(2*k+1,2)/a<4})
def cycles_of(row):
 found=set()
 for start in range(N+1):
  path=[];seen={};x=start
  while x not in seen:seen[x]=len(path);path.append(x);x=row[x]
  cyc=path[seen[x]:];least=min(cyc);j=cyc.index(least);found.add(tuple(cyc[j:]+cyc[:j]))
 return sorted(found)
regions=[];window=[]
for L,U in zip(points,points[1:]):
 r=(L+U)/2;row=[code(r,i)for i in range(N+1)];assert row==[code(L,i)for i in range(N+1)]
 for i,k in enumerate(row):
  a=coeff[i]
  assert F(k)-F(1,2)<=a*L
  assert a*U<=F(k)+F(1,2)
  assert a or a*U<F(k)+F(1,2)
 cyc=cycles_of(row);regions.append({'left':str(L),'right':str(U),'left_closed':True,'right_closed':False,'witness':str(r),'map':row,'cycles':[list(c)for c in cyc]})
 if row[11]==12 and row[12]==11:window.append((L,U))
assert window and window[0][0]==F(7,2)and window[-1][1]==F(40,11)
assert all(window[i][1]==window[i+1][0]for i in range(len(window)-1))
out={'model':'N16 half-up clipped rational logistic map, 0<=r<=4','phase_cells':regions,'r4_map':[code(F(4),i)for i in range(N+1)],'r4_cycles':[list(c)for c in cycles_of([code(F(4),i)for i in range(N+1)])],'certificate_checks':'Every interval has exact rational lower-cell and upper-cell inequalities for every code; no numerical floats. Upper endpoints excluded. r4 checked separately.','codes11_12_exact_window':['7/2','40/11'],'phase_cell_count':len(regions),'cycle_periods':sorted({len(c)for z in regions for c in z['cycles']})}
Path(__file__).with_name('N16-exact-phase-cells.json').write_text(json.dumps(out,indent=2));print({k:out[k]for k in ['phase_cell_count','cycle_periods','codes11_12_exact_window']})
