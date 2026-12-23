"""Superstable logistic parameter sequence and exact finite-population count kernel."""
import mpmath as mp
import numpy as np
import csv
mp.mp.dps=65
def f(r,k):
 x=mp.mpf('.5')
 for _ in range(2**k):x=r*x*(1-x)
 return x-mp.mpf('.5')
roots=[mp.mpf(2),1+mp.sqrt(5)]
for k in range(2,11):
 s=roots[-1]; gap=roots[-1]-roots[-2]
 z=mp.findroot(lambda r:f(r,k),(s+gap*.19,s+gap*.24),tol=mp.mpf('1e-54'))
 assert s<z and abs(f(z,k))<mp.mpf('1e-48') and abs(f(z,k-1))>mp.mpf('1e-10')
 roots.append(z)
with open('cascade.csv','w') as out:
 w=csv.writer(out);w.writerow(['period','superstable_r','gap_ratio'])
 for i,r in enumerate(roots):
  a=(roots[i-1]-roots[i-2])/(r-roots[i-1]) if i>1 else None
  w.writerow([2**i,mp.nstr(r,38),mp.nstr(a,22) if a else ''])
# 12 fresh independently sampled neighbors per cell, with replacement.
# P(alive | j live) = r*j*(12-j)/132, valid for r<=11/3.
# Independent updates give Bin(N, r*x*(1-x)) exactly given count N*x.
rng=np.random.default_rng(9001)
with open('finite.csv','w') as out:
 w=csv.writer(out);w.writerow(['N','period','rmse','signal','separated_fraction'])
 for N in (1024,16384,1048576):
  for i in range(1,8):
   r=float(roots[i]);p=2**i; x=.5; a=np.full(1024,x)
   for _ in range(p//2):x=r*x*(1-x);a=rng.binomial(N,r*a*(1-a))/N
   signal=abs(x-.5)
   w.writerow([N,p,np.mean((a-x)**2)**.5,signal,np.mean(abs(a-x)<signal/2)])
