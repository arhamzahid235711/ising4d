// Exploratory random graph search. Floating point only. No code result is a proof.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <algorithm>
#include <random>
#include <vector>
#include <array>
#include <tuple>
#include <cstring>
using namespace std;
const int N=10;
using realnum=long double;
using matrix=array<array<realnum,N>,N>;
int n,F;
realnum z[1<<N], mass[1<<N], G[1<<N][N][N], conn[1<<N][N][N];
realnum t[N][N];
vector<tuple<int,int,realnum>> edges;
mt19937_64 gen(20261215);
double U(){return generate_canonical<double,53>(gen);}
void sample(int nnew){
 n=nnew; F=(1<<n)-1;
 memset(t,0,sizeof(t)); edges.clear();
 double q=U(),a=U()*1.5-0.5;
 for(int i=1;i<n;i++){
  int j0=gen()%i;
  for(int j=0;j<i;j++)if(j==j0 || U()<q){
    double x=tanh(pow(10.,a-1.7*U()));
    edges.emplace_back(i,j,x); t[i][j]=x;
  }
 }
 for(int s=0;s<=F;s++){
  int k=__builtin_popcount(s);
  for(int b=s;;b=(b-1)&s){mass[b]=0;if(!b)break;}
  mass[0]=1; realnum norm=1;
  for(auto [i,j,x]:edges){
    int e=(1<<i)+(1<<j);
    if((e&s)!=e)continue;
    for(int b=s^(1<<i);;b=(b-1)&(s^(1<<i))){
     realnum l=mass[b],r=mass[b^e]; mass[b]=l+r*x; mass[b^e]=l*x+r;
     if(!b)break;
    }
    norm/=1-x*x;
  }
  z[s]=mass[0]*mass[0]*norm;
  for(int i=0;i<n;i++)for(int j=0;j<=i;j++){
    realnum g= ((s>>i)&(s>>j)&1)? mass[(1<<i)^(1<<j)]/mass[0]:0;
    G[s][i][j]=G[s][j][i]=g;
    realnum val=z[s]*g;
    if(g!=0)for(int b=(s-1)&s;b;b=(b-1)&s) val-=conn[b][i][j]*z[s^b];
    conn[s][i][j]=conn[s][j][i]=val;
  }
 }
}
realnum gamma(int s,int v,int x,int y,int a,int b){
 realnum sum=0;
 for(int k=s;k;k=(k-1)&s)if(k>>v&1) sum+=conn[k][v][v]*z[s^k]*(G[s][x][y]-G[s^k][x][y])*(G[s][a][b]-G[s^k][a][b]);
 return sum/z[s];
}
realnum actual(int s,int x,int y,int marks){
 int req=(1<<x)|(1<<y)|marks;
 realnum sum=0; for(int k=s;k;k=(k-1)&s)if((k&req)==req) sum+=conn[k][x][y]*z[s^k];
 return sum/z[s];
}
realnum chain(int s,int x,int y,int marks){
 if(!marks)return G[s][x][y];
 realnum sum=0; for(int b=marks;b;b=b&(b-1)){
  int i=__builtin_ctz(b);sum+=G[s][x][i]*chain(s,i,y,marks^(1<<i));
 }return sum;
}
void printgraph(){
 for(auto [i,j,x]:edges)printf("%d %d %.12Lg\n",i,j,x);
 fflush(stdout);
}
int main(int argc,char **argv){
 int trials=argc>1?atoi(argv[1]):1000,nv=argc>2?atoi(argv[2]):6;
 long double worst=0,worstj=0,worstvv=0;
 for(int trial=1;trial<=trials;trial++){
  sample(nv);
  for(int k=1;k<=F;k++)if(k%4==0){
   int s=F^k; int u=0,v=1;
   realnum f=G[F][u][v]-G[s][u][v];
   if(f<1e-10L || f>1.-1e-13)continue;
   for(int w=2;w<n;w++)if(s>>w&1){
    realnum E=0,e=0;
    for(int b=s;b;b=(b-1)&s)if(b%4==0 && b>>w&1){
     realnum h=G[F^b][u][v]-G[s^b][u][v];
     E+=h*h*conn[b][w][w]*z[s^b];e+=h*conn[b][w][w]*z[s^b];
    }
    E/=z[s];e/=z[s];
    if(e>f*(1+1e-7L)){printf("even mean fails!\n");}
    if(E>f*f*(1+1e-7L)){printf("harm fails #%d k=%d w=%d: E %.15Lg f2 %.15Lg ratio %.15Lg e %.15Lg f %.15Lg\n",trial,k,w,E,f*f,E/f/f,e,f);printgraph();return 0;}
    worst=max(worst,E/f/f);
   }
  }
  for(int u=0;u<3;u++)for(int v=u+1;v<4;v++){
    int a=0,b=1,w=4;
    auto cov=[&](int D){
      if(!(D>>a&1 && D>>u&1 && D>>b&1 && D>>v&1))return realnum(0.);
      return (a==u?G[D][b][v]:b==v?G[D][a][u]:b==u?G[D][a][v]:realnum(1.))-G[D][a][b]*G[D][u][v];
    }; if(a!=u && b!=v && b!=u)continue;
    realnum f=cov(F),E=0;if(f<1e-8L)continue;
    for(int s=F;s;s=(s-1)&F)if(s>>w&1){
       realnum g=cov(F^s); E+=conn[s][w][w]*z[F^s]*g*g;
    }E/=z[F];
    if(E>f*f*(1+1e-7L)){printf("cov fails #%d uv=%d,%d: E %.15Lg f2 %.15Lg ratio %.15Lg\n",trial,u,v,E,f*f,E/f/f);printgraph();return 0;}
    worstj=max(worstj,E/f/f);
  }
  if(trial%10000==0){printf("%d: %.10Lg %.10Lg\n",trial,worst,worstj);fflush(stdout);}
 }
}
