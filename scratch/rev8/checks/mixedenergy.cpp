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

int main(int argc,char**argv){
 int trials=(argc<2?20000:atoi(argv[1])),size=(argc<3?7:atoi(argv[2]));
 for(int trial=1;trial<=trials;trial++){
  sample(size);int a=0,b=1,x=2,y=3,f=4,g=5;
  realnum s=0,neg=0,pos=0;
  for(int i=F;i;i=(i-1)&F) if((i&15)==3&&conn[i][a][b]>0){
    for(int j=F^i;j;j=(j-1)&(F^i)) if((j&15)==12&&conn[j][x][y]>0){
      realnum v=conn[i][a][b]*conn[j][x][y]*z[F^i^j]/z[F];
      realnum c=G[F][f][g]-G[F^i][f][g]-G[F^j][f][g]+G[F^i^j][f][g];
      s+=v*c;neg+=max(-v*c,realnum(0));pos+=max(v*c,realnum(0));
    }
  }
  if(s<-1e-15&&s<-pos*1e-6){printf("BAD %.12Lg %.12Lg at %d trials\n",neg,pos,trial);printgraph();return 1;}
 }
 printf("%d tests done\n",trials);
}
