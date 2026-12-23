// x_i=x*+z_i. Centering prevents the uniform fixed point drifting due to roundoff.
#include <random>
#include <cstdio>
#include <cmath>
#include <algorithm>
int main(){
 const int n=128,R=96;
 std::mt19937 gen(31217);
 std::normal_distribution<double> normal;
 double noise[R][n];for(auto &a:noise)for(auto &z:a)z=normal(gen);
 puts("r,sigma,plan,time,trials,phase_plus,phase_minus,mean_abs");
 for(double r:{2.99,3.001,3.01,3.05,3.20,3.44})for(double sigma:{0.,1e-8,1e-6})
 for(int plan=0;plan<5;plan++){
  int plus[3]={},minus[3]={};double amp[3]={};
  int reps=sigma==0?1:R;
  for(int trial=0;trial<reps;trial++){
   double a[n],b[n];for(int i=0;i<n;i++)a[i]=sigma*noise[trial][i];
   int pos=0,neg=0;
   for(int t=0;t<=2048;t++){
    bool pu=true,pd=true;for(double z:a){double v=(t%2?-z:z);pu&=v>0.01;pd&=v< -0.01;} pos=pu?pos+1:0;neg=pd?neg+1:0;
    if(t==128||t==512||t==2048){
     int j=t==128?0:t==512?1:2;
     
     for(double z:a){amp[j]+=fabs(z);}
     plus[j]+=pos>=32;minus[j]+=neg>=32;
    }
    if(t==2048)break;
    if((t==0&&plan==1)||(t==1&&plan==2))a[0]+=1e-6;
    if(t==0&&plan>=3)for(int i=0;i<4;i++)a[plan==3?i:32*i]+=1e-6;
    for(int i=0;i<n;i++)b[i]=a[i]*((2-r)-r*a[i]);
    for(int i=0;i<n;i++)a[i]=.5*b[i]+.25*(b[(i+1)%n]+b[(i+n-1)%n]);
   }
  }
  const char* names[]={"none","one0","one1","cluster4","spread4"};
  for(int j=0;j<3;j++)printf("%.4f,%g,%s,%d,%d,%d,%d,%.9g\n",r,sigma,names[plan],128<<(2*j),reps,plus[j],minus[j],amp[j]/(n*reps));
 }
}
