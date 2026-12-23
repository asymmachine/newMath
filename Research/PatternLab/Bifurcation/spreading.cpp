// Directed site percolation. Identical noise for all policies and all p within a trial.
#include <random>
#include <cstdio>
#include <algorithm>
using W=__uint128_t;
int main(){
 constexpr int N=128,T=256,R=2048;
 const int ps[]={650,680,695,700,705,710,715,720,730,750,800};
 const char* names[]={"one","adjacent","opposite","repeat","four","late","feedback","reference"};
 int alive[11][8]={},hit[11][8]={},spent[11][8]={};
 long long mass[11][8]={};
 std::mt19937 g(152026);
 for(int trial=0;trial<R;trial++){
  W a[11][8]={};bool retried[11]={};
  for(int t=0;t<T;t++){
   W masks[11]={};
   for(int i=0;i<N;i++){
    unsigned long long u=1000ULL*g();
    for(int j=0;j<11;j++)if(u<(1ULL<<32)*ps[j]) masks[j]|=W(1)<<i;
   }
   for(int j=0;j<11;j++){
    W *x=a[j];
    if(!t){x[0]=1;x[1]=3;x[2]=1|(W(1)<<64);x[3]=1;
     x[4]=x[2]|(x[2]<<32);x[6]=1;x[7]=~W(0);}
    if(t==128){x[3]|=1;x[5]=1;}
    if(t>0 && !x[6] && !retried[j]){x[6]=1;retried[j]=true;spent[j][6]++;}
    for(int l=0;l<8;l++)x[l]=(x[l]|(x[l]<<1)|(x[l]>>127))&masks[j];
   }
  }
  for(int j=0;j<11;j++)for(int l=0;l<8;l++){
   W v=a[j][l];int c=__builtin_popcountll(v)+__builtin_popcountll(v>>64);
   alive[j][l]+=c>0;hit[j][l]+=c>=32;mass[j][l]+=c;
  }
 }
 puts("p,policy,trials,survive,at_least_32,mean_live,feedback_retries");
 for(int j=0;j<11;j++)for(int l=0;l<8;l++)printf("%.3f,%s,%d,%d,%d,%.6f,%d\n",ps[j]/1000.,names[l],R,alive[j][l],hit[j][l],mass[j][l]/double(R),spent[j][l]);
}
