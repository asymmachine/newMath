"""Exact local one-step coefficients E[density_next]/r for a cyclic 12-site window."""
from fractions import Fraction as Q
for name,x in [('alternate',[0,1]*64),('block',[0]*64+[1]*64)]:
 n=len(x)
 for d in range(n):
  a=x[d:]+x[:d]
  counts=[sum((a+a)[i:i+12]) for i in range(n)]
  mu=Q(sum(x),n)
  var=sum((Q(j,12)-mu)**2 for j in counts)/n
  coef=Q(sum(j*(12-j) for j in counts),132*n)
  assert coef==Q(12,11)*(mu*(1-mu)-var)
 print(name,mu,var,coef)
