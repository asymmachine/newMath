// Independent end-game for G = D∘b_P (second implementation, written separately from ../verify.py).
// b_P flips cell i iff (x[i-1],x[i+1],x[i+2]) == P. D(u)_j = u_j ^ u_{j+1}.
// Step: G(Cyl w) ⊇ Cyl(D u) for any word u with b(Cyl u) ⊆ Cyl w.
// LEFT end: w occupies [0,l). u occupies [-e, ...). State = w[0..K). Move = (e, ext values on [-e,0)).
//  Possible u-windows v on [0,K): b(x)_i = w_i for i in [0,K-2) for every unknown cell left of u (only x_{-1} matters when e=0).
//  Next state = (D u)[-e, -e+K) which needs u up to index K-e; u_K (e=0) is adversarial. Cost +e.
// RIGHT end mirrored: state = w[l-K,l); constraints at i in [l-K+1,l); next = (D u) last K cells; u_{l-K-1} adversarial when e=0. Cost e-1.
// Window-edge cells: the constraint at the 2 (left) / 1 (right) inner-edge positions must hold for SOME value of the cells beyond the window.
// Adversary picks any consistent v and any adversarial bit. Value iteration: V_T = min_move max_adv (cost + V_{T-1}).
#include <bits/stdc++.h>
using namespace std;
int P0,P1,P2,K,EM;
int main(int ac,char**av){P0=atoi(av[1]);P1=atoi(av[2]);P2=atoi(av[3]);K=atoi(av[4]);EM=atoi(av[5]);int TM=atoi(av[6]);
 int S=1<<K;
 for(int side=0;side<2;side++){
  // transitions: for each state, list of moves, each a list of (next state) ; cost per move
  vector<vector<pair<int,vector<int>>>> tr(S);
  for(int w=0;w<S;w++){
   for(int e=0;e<=EM;e++)for(int c=0;c<(1<<e);c++){
    set<int> nxt;
    // build arrays: index offset OFF so that position p maps to p+OFF
    for(int v=0;v<S;v++){
     bool okall=true;
     // unknown outer cells: 2 bits (enough; only one matters)
     for(int t=0;t<4&&okall;t++){
      // construct x on [-e-2, K+2) for LEFT; mirrored for RIGHT by working in reversed coordinates? keep explicit.
      int OFF=e+2,N=K+e+4; vector<int>x(N,-1),W(N,-1);
      if(side==0){ // left: ext on [-e,0), v on [0,K), outer t on [-e-2,-e)
        for(int k=0;k<e;k++)x[OFF-e+k]=c>>k&1;
        for(int k=0;k<K;k++){x[OFF+k]=v>>k&1;W[OFF+k]=w>>k&1;}
        x[OFF-e-1]=t&1;x[OFF-e-2]=t>>1&1;
        for(int i=0;i<K-2;i++){int p=OFF+i;int f=(x[p-1]==P0&&x[p+1]==P1&&x[p+2]==P2);if((x[p]^f)!=W[p]){okall=false;break;}}
        if(okall){bool ex=false;for(int r=0;r<4&&!ex;r++){x[OFF+K]=r&1;x[OFF+K+1]=r>>1&1;bool g=true;
          for(int i=K-2;i<K;i++){int p=OFF+i;int f=(x[p-1]==P0&&x[p+1]==P1&&x[p+2]==P2);if((x[p]^f)!=W[p])g=false;}ex=g;}
          if(!ex)okall=false;}
      } else { // right: v on [l-K,l) mapped to [0,K); ext on [K,K+e); outer t on [K+e,K+e+2)
        int O2=2; vector<int>y(K+e+4,-1),W2(K+e+4,-1);
        for(int k=0;k<K;k++){y[O2+k]=v>>k&1;W2[O2+k]=w>>k&1;}
        for(int k=0;k<e;k++)y[O2+K+k]=c>>k&1;
        y[O2+K+e]=t&1;y[O2+K+e+1]=t>>1&1;
        for(int i=1;i<K;i++){int p=O2+i;int f=(y[p-1]==P0&&y[p+1]==P1&&y[p+2]==P2);if((y[p]^f)!=W2[p]){okall=false;break;}}
        if(okall){bool ex=false;for(int r=0;r<2&&!ex;r++){y[O2-1]=r;int p=O2;int f=(y[p-1]==P0&&y[p+1]==P1&&y[p+2]==P2);ex=((y[p]^f)==W2[p]);}
          if(!ex)okall=false;}
      }
     }
     if(!okall)continue;
     // next state(s)
     for(int a=0;a<2;a++){ // adversarial bit
      if(side==0){ vector<int>u(K+e+1); for(int k=0;k<e;k++)u[k]=c>>k&1; for(int k=0;k<K;k++)u[e+k]=v>>k&1; u[K+e]=a; // u on [-e,K]
        int ns=0;for(int j=0;j<K;j++)ns|=(u[j]^u[j+1])<<j; nxt.insert(ns);
        if(e>0)break; // u_{K-e} within window when e>=1 -> no adversarial bit needed
      } else { vector<int>u(K+e+1); u[0]=a; for(int k=0;k<K;k++)u[1+k]=v>>k&1; for(int k=0;k<e;k++)u[1+K+k]=c>>k&1; // u on [l-K-1, l+e)
        // D u last K cells: positions [l+e-1-K, l+e-1): u index from (l+e-1-K)-(l-K-1)=e to e+K
        int ns=0;for(int j=0;j<K;j++)ns|=(u[e+j]^u[e+j+1])<<j; nxt.insert(ns);
        if(e>0)break;
      }
     }
    }
    if(!nxt.empty())tr[w].push_back({side==0?e:e-1,vector<int>(nxt.begin(),nxt.end())});
   }
   if(tr[w].empty()){printf("side %d state %d has no legal move\n",side,w);}
  }
  vector<long>Vv(S,0);
  for(int T=1;T<=TM;T++){vector<long>NV(S,LONG_MAX);
   for(int w=0;w<S;w++)for(auto&m:tr[w]){long mx=LONG_MIN;for(int n:m.second)mx=max(mx,(long)m.first+Vv[n]);NV[w]=min(NV[w],mx);}
   Vv=NV;long mx=*max_element(Vv.begin(),Vv.end());printf("%s T=%d worst=%ld\n",side?"R":"L",T,mx);}
 }
}
