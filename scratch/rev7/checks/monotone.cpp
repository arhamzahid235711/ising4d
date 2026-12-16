// Exact coloured counts on finite labelled multigraphs.
// Build with c++ -std=c++17 -O3 three_colours.cpp -o three_colours
// Invocations are documented in checks/README.md.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>
using namespace std;
using U=uint64_t;
struct Graph {
 int n,m;
 vector<int>x,y;
 void add(int u,int v){x.push_back(u);y.push_back(v);m++;}
 // Eliminate on boundary vectors. Get kernel basis and one witness.
 vector<U> ker;
 U masks[32], edge[32];
 int target;
 bool init(){
   ker.clear(); target=0;
   fill(masks,masks+32,0);fill(edge,edge+32,0);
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
   return (int)ker.size()==m-n+1;
 }
 U seed(U q)const{
   U b=0;
   while(q){int j=__builtin_ctzll(q);assert(masks[j]);q^=masks[j];b^=edge[j];}
   return b;
 }
 int col[32],tin[32],tinid,term;
 int last[32],nextarc[128],endpt[128];
 bool all;
 int dfs(int i,int inh=-1){
    int lo=tin[i]=++tinid;
    for(int j=last[i];j>=0;j=nextarc[j]){
       if(j==inh)continue;
       int v=endpt[j];
       if(!tin[v]){
          int z=dfs(v,j^1);lo=min(lo,z);
          if(z>tin[i] && col[v]==term)all=false;
          col[i]+=col[v];
       }else lo=min(lo,tin[v]);
    }
    return lo;
 }
 // t[] are terminal multiplicities outside the root 0
 U ways(U h, const int* t,int count, bool left){
   fill(last,last+n,-1);
   int arcs=0;
   for(;h;h&=h-1){
      int f=__builtin_ctzll(h),u=x[f],v=y[f];
      nextarc[arcs]=last[u];last[u]=arcs;endpt[arcs++]=v;
      nextarc[arcs]=last[v];last[v]=arcs;endpt[arcs++]=u;
   }
   term=count;fill(col,col+n,0);fill(tin,tin+n,0);
   for(int i=0;i<count;i++)col[t[i]]++;
   tinid=0;
   all=true;dfs(0);
   if(col[0]!=count || (left && !all)) return 0;
   int rank=arcs/2-n+1;
   for(int i=1;i<n;i++)if(!tin[i]){dfs(i);rank++;}
   assert(rank>=0&&rank<63);
   return 1ULL<<rank;
 }
 U sum(int*t,int count,bool left){
   int q=0;for(int i=0;i<count;i++)q^=1^(1<<t[i]);
   U h=seed(q),res=0;
   for(U i=1;i<=(1ULL<<ker.size());++i){
      res+=ways(h,t,count,left);if(i<(1ULL<<ker.size()))h^=ker[__builtin_ctzll(i)];
   }
   return res;
 }
 void show(int*t,U l,U r){
   cout<<"G "<<n<<" "<<m<<" terminals 0 "<<t[0]<<" "<<t[1]<<" "<<t[2]<<" L/R "<<l<<"/"<<r<<"\n";
   for(int i=0;i<m;i++)cout<<x[i]<<"-"<<y[i]<<" ";cout<<"\n"<<flush;
 }
};
static int comp(int n,const Graph& g,U h,int*A,int*m=nullptr) {
  for(int i=0;i<n;i++)A[i]=i;
  int k=n;
  for(;h;h&=h-1){
    int f=__builtin_ctzll(h),u=A[g.x[f]],v=A[g.y[f]];
    if(u==v)continue;
    for(int j=0;j<n;j++)if(A[j]==v)A[j]=u;
    --k;
  }
  return k;
}
int main(int argc,char**argv){
 int mode=argc>1?atoi(argv[1]):0;
 int trials=argc>2?atoi(argv[2]):10000;
 int N=argc>3?atoi(argv[3]):8;
 int K=argc>4?atoi(argv[4]):9;
 mt19937 gen(argc>5?atoi(argv[5]):17);
 int strict=0;
 for(int i=0;i<trials;i++){
   int n=3+gen()%(N-2),k=1+gen()%K;
   Graph g{n,0};
   for(int j=1;j<n;j++)g.add(j,gen()%j);
   for(int j=0;j<k;j++){
     int u=gen()%n,v=gen()%n;if(v!=u)g.add(u,v);
   }
   if(g.m>55||!g.init())continue;
   int t[3]={1,1,1};U l=0,r=0;
   U full=(1ULL<<g.m)-1;
   int cc[32];int B=gen()%(1<<n);B^=__builtin_parity(B);
   U h0=0;
   int first=g.m;
   if(mode==1)for(int a=0,ll=gen()%n;a<ll;a++){g.add(gen()%n,gen()%n);h0|=1ULL<<(g.m-1);}
   for(int choose=0;choose<2;choose++){
     U h=mode==2?g.seed(g.target^(choose*3)):0;
     if(mode==3)h=g.seed(g.target^(choose*3));
     for(U j=1;j<=(1ULL<<g.ker.size());++j){
       U hh=mode<2?((choose?h:h^full)|h0):h;
       int kcomp=comp(n,g,hh,cc);
       int chk=0;
       if(mode>=2)for(int a=0;a<n;a++)if(B>>a&1)chk^=1<<cc[a];
       U ok= (!chk && (cc[0]==cc[1] || (choose&&mode>=2))) ? (1ULL<<((mode<2)?0:__builtin_popcountll(hh)-n+kcomp)):0;
       (choose?l:r)+=ok;
       if(j<(1ULL<<g.ker.size()))h^=g.ker[__builtin_ctzll(j)];
     }
   }
   if(l>r){cout<<"COUNTEREXAMPLE first "<<first<<" B="<<B<<" boundary total="<<g.target<<" ";g.show(t,l,r);return 1;}
   if(l<r)strict++;
 }
 cout<<"mode "<<mode<<" trials "<<trials<<" strict "<<strict<<" other equal.\n";
}