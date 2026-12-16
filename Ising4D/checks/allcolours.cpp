/* All partitions and source choices on a small labelled graph. */
#include <algorithm>
#include <array>
#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
using I=int64_t;
void fwht(vector<I>& x){
 for(size_t k=1;k<x.size();k*=2)
  for(size_t j=0;j<x.size();j+=2*k)for(size_t i=j;i<j+k;i++){
    I y=x[i+k];x[i+k]=x[i]-y;x[i]+=y;
 }
}
I sign(int a){return 1-2*__builtin_parity(a);}
struct Graph{
 int n,m,s;vector<int>x,y;
 int kerLen;vector<U> ker;
 int target;
 bool init(){
   ker.clear();m=x.size();target=0;
   s=1<<(n-1);
   int masks[32]={};U edge[32]={};
   for(int i=0;i<m;i++){
      U a=(1ULL<<x[i])^(1ULL<<y[i]), b=1ULL<<i;
      target^=a;
      while(a){
        int j=__builtin_ctzll(a);
        if(!masks[j]){masks[j]=a;edge[j]=b;break;}
        a^=masks[j];b^=edge[j];
      }
      if(!a)ker.push_back(b);
   }
   kerLen=ker.size();return kerLen==m-n+1;
 }
 void show(int a,int b,I L,I R){
   int c=target^a^b;
   cout<<"G "<<n<<" "<<m<<" terminals "<<a<<","<<b<<","<<c<<" disjoint "<<L<<" powers "<<R<<"\n";
   for(int i=0;i<m;i++)cout<<x[i]<<"-"<<y[i]<<" ";cout<<"\n"<<flush;
 }
 void comp(U h,vector<int>& vals){
   int A[32];
   for(int i=0;i<n;i++)A[i]=i;
   vals.resize(1);
   vals[0]=0;
   for(;h;h&=h-1){
    int f=__builtin_ctzll(h),u=A[x[f]],v=A[y[f]];
    if(u==v)continue;
    int t=(1<<x[f])^(1<<y[f]);
    int l=vals.size();for(int i=0;i<l;i++)vals.push_back(vals[i]^t);
    for(int j=0;j<n;j++)if(A[j]==v)A[j]=u;
   }
 }
 bool examine(bool pairOnly){
   vector<I> N(s*s),R(s*s);
   if(m>26||kerLen>20){cerr<<"size!\n";abort();}
   // number of assignments to colours 1,2,3 with boundary row x,y, Fourier transform
   for(int a=0;a<s;a++)for(int b=0;b<s;b++){
       I res=1;
       for(int i=0;i<m;i++){
          int d=(1<<x[i])^(1<<y[i]);
          res*=1+sign((a*2)&d)+sign((b*2)&d);
       }
       N[a*s+b]=res;
   }
   fwht(N);for(auto&z:N){assert(z%(s*s)==0);z/=s*s;}
   vector<int> vals;vals.reserve(s);
   U h=(1ULL<<m)-1;
   for(int i=1;i<=1<<kerLen;i++){
      comp(h,vals);
      auto rank=__builtin_popcountll(h)-__builtin_ctz(vals.size());
      for(int a:vals){
        if(pairOnly&&__builtin_popcount(a)!=2)continue;
        I* row=R.data()+(a>>1)*s;
        for(int b:vals)row[b>>1]+=1LL<<rank;
      }
      if(i<1<<kerLen) h^=ker[__builtin_ctz(i)];
   }
   for(int a=0;a<s;a++)for(int b=0;b<s;b++){
     int i=a*s+b;
     int A=a*2+__builtin_parity(a),B=b*2+__builtin_parity(b);
     if(pairOnly&&__builtin_popcount(A)!=2)continue;
     if(R[i]<N[i]){
       show(A,B,N[i],R[i]);return false;
     }
   }
   return true;
 }
};
int main(int argc,char**argv){
 int mode=argc>1?atoi(argv[1]):0;
 int trials=argc>2?atoi(argv[2]):1000;
 int N=argc>3?atoi(argv[3]):7;
 int K=argc>4?atoi(argv[4]):9;
 mt19937 gen(argc>5?atoi(argv[5]):17);
 int checked=0;
 if(mode<2){
 for(int i=0;i<trials;i++){
   int n=4+gen()%(N-3),k=2+gen()%(K-1);
   Graph g;g.n=n;
   auto add=[&g](int u,int v){if(u!=v){g.x.push_back(u);g.y.push_back(v);}};
   if(gen()%2){
   for(int j=1;j<n;j++)add(j,gen()%j);
   }else{
     for(int j=1;j<n;j++)add(j,j-1);
     add(0,n-1);
   }
   for(int j=0;j<k;j++)add(gen()%n,gen()%n);
   if(!g.init())continue;
   if(!g.examine(mode==1))return 1;
   checked++;
 }
 }else{
  int n;string s;
  while(cin>>n>>s){
    Graph g;g.n=n;
    assert(s.size()%2==0);
    for(int l=0;l<s.size();l+=2){g.x.push_back(s[l]-'0');g.y.push_back(s[l+1]-'0');}
    assert(g.init());
    if(g.kerLen>K)continue;
    if(!g.examine(mode==3))return 1;
    checked++;
  }
 }
 cout<<"mode "<<mode<<" checked "<<checked<<"\n";
}
