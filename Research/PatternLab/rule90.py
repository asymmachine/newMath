"""Exact reachable rank for a binary periodic Rule 90 ring, post-step XOR pulses."""
def rank(n,sites,T):
 mask=(1<<n)-1
 basis={}
 for i in sites:
  v=1<<i
  for t in range(T):
   x=v
   while x and x.bit_length() in basis:x^=basis[x.bit_length()]
   if x:basis[x.bit_length()]=x
   v=(((v<<1)&mask)|(v>>(n-1)))^((v>>1)|((v&1)<<(n-1)))
 return len(basis)
if __name__=='__main__':
 for n in (8,16,32,64):
  for sites in ([0],[0,1],[0,n//2]):
   print(n,sites,[rank(n,sites,t) for t in (1,2,4,8,16,32,64)])
