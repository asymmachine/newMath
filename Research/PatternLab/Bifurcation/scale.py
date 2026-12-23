import numpy as np,csv
rng=np.random.default_rng(7921)
with open('scale.csv','w') as h:
 w=csv.writer(h);w.writerow(['N','r','sites','trials','plus','minus','unresolved'])
 for n in (32,64,128,256,512):
  x=rng.normal(0,1e-8,(96,n))
  z=np.stack([x]*6)
  z[1,:,0]+=1e-6
  z[2,:,:4]+=1e-6
  z[3,:,::n//4]+=1e-6
  z[4,:,:4]+=2.5e-7
  z[5,:,::n//4]+=2.5e-7
  pu=np.ones((6,96),bool);pd=pu.copy()
  for t in range(1,2049):
   z=z*(-1.01-3.01*z)
   z=.5*z+.25*(np.roll(z,1,axis=2)+np.roll(z,-1,axis=2))
   if t>2016:
    v=z*(-1)**t
    pu&=np.all(v>.01,axis=2);pd&=np.all(v<-.01,axis=2)
  for name,a,b in zip(['none','one','cluster4','spread4','clusterQuarter','spreadQuarter'],pu.sum(1),pd.sum(1)):
   w.writerow([n,3.01,name,96,a,b,96-a-b])
