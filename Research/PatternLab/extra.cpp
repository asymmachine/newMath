#include <random>
#include <vector>
#include <iostream>
using namespace std;
int main(){
 cout<<"width,p,time,synced,trials,mean_distance\n";
 for(int n:{32,64,128})for(int pc:{55,60,65,70,75,80}){
 int N=n*n,hit[2]={};long long err[2]={};
 for(int rep=0;rep<48;rep++){
 mt19937 gen(10000*n+rep);vector<unsigned char>a(N),b(N),c(N),d(N);
 for(int i=0;i<N;i++){a[i]=gen()&1;b[i]=gen()&1;}
 int dif=1;
 for(int t=1;t<=256;t++){
 if(dif){
 dif=0;
 for(int y=0;y<n;y++)for(int x=0;x<n;x++){
 int j=y*n+x,l=(x+n-1)%n-x,r=(x+1)%n-x,u=((y+n-1)%n-y)*n,v=((y+1)%n-y)*n;
 auto life=[&](const unsigned char* z){int k=z[l]+z[r]+z[u]+z[v]+z[u+l]+z[v+l]+z[u+r]+z[v+r];return k==3||(k==2&&z[0]);};
 c[j]=life(&a[j]);d[j]=life(&b[j]);
 if(100ULL*gen() < (1ULL<<32)*pc)d[j]=c[j];
 dif+=c[j]!=d[j];
 }
 swap(a,c);swap(b,d);
 }
 if(t==64||t==256){int i=t==256;hit[i]+=!dif;err[i]+=dif;}
 }
 }
 for(int i=0;i<2;i++)cout<<n<<','<<pc<<','<<(i?256:64)<<','<<hit[i]<<",48,"<<double(err[i])/(48*N)<<endl;
 }
}
