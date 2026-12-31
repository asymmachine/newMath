import numpy as np,sys
R={'A':lambda a,b,c,d,e:(b+c+(a+b)*(c*d+(c+d+1)*e))%2,
'B':lambda a,b,c,d,e:(b+c+a*(c+1)*d+b*(d+1)*e)%2,
'C':lambda a,b,c,d,e:(b+(a+b)*(c*d+c*e+c+d*e)+c*(d+e)+d*e)%2}
# word on n cells -> integer, leftmost cell = most significant bit. y_i=psi(x_i..x_{i+4})
def image(f,n):
    x=np.arange(1<<n,dtype=np.int64); y=np.zeros_like(x)
    for i in range(n-4):
        b=[(x>>(n-1-i-j))&1 for j in range(5)]
        y=(y<<1)|f(*b)
    return x,y
def margins(f):
    # least (l,r): y on [-l,3+r] determines exactly 2 x-blocks on [0,3], for every y word
    out=[]
    for tot in range(0,15):
        for l in range(tot+1):
            r=tot-l; n=l+4+r+4   # x on [-l, 7+r]
            x,y=image(f,n); c=(x>>(4+r))&15
            t=np.zeros((1<<(n-4),16),bool); t[y,c]=1
            s=t.sum(1)
            if s.min()==2==s.max(): out.append((l,r))
        if out: return out
def trim(S,a):
    # S bool array on window starting at a; drop cells it does not depend on at the ends
    while S.size>1:
        h=S.size//2
        if (S[:h]==S[h:]).all(): S=S[:h];a+=1;continue
        if (S[0::2]==S[1::2]).all(): S=S[0::2];continue
        break
    return S,a
def push(f,S,a,l,r):
    s=S.size.bit_length()-1
    # x-window [a-l, a+s-1+r+4]
    n=l+s+r+4
    if n>25: return None
    x,y=image(f,n); T=np.zeros(1<<(n-4),bool)
    T[y[S[(x>>(r+4))&(S.size-1)]]]=1
    return trim(T,a-l)
if __name__=='__main__':
  for k,f in R.items():
    M=margins(f); print(k,'margins',M,flush=True)
    if not M: continue
    l,r=M[0]
    for w in range(1,6):
      for c in range(1<<w):
        S=np.zeros(1<<w,bool);S[c]=1;a=0;h=[]
        for t in range(40):
          z=push(f,S,a,l,r)
          if z is None: h.append('big');break
          S,a=z; h.append((a,S.size.bit_length()-1,round(float(S.mean()),3)))
          if S.all(): break
        print(k,format(c,'0%db'%w),h[:14],len(h),flush=True)
