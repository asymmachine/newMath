import mpmath as m,csv
m.mp.dps=60
s=[m.mpf(row['superstable_r']) for row in csv.DictReader(open('cascade.csv'))]
roots=[]
with open('crossings.csv','w') as h:
 w=csv.writer(h);w.writerow(['old_period','flip_r','gap_ratio'])
 for k,(a,b) in enumerate(zip(s,s[1:])):
  p=2**k
  def eq(x,r):
   y=x;d=1
   for i in range(p):
    d*=r*(1-2*y);y=r*y*(1-y)
   return y-x,d+1
  x,r=m.findroot(eq,(m.mpf('.5'),a+(b-a)*m.mpf('.8')))
  assert a<r<b and max(map(abs,eq(x,r)))<m.mpf('1e-45')
  roots.append(r)
  w.writerow([p,m.nstr(r,38),m.nstr((roots[-2]-roots[-3])/(r-roots[-2]),22) if k>=2 else ''])
