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
int main(int argc,char**argv){
 int trials=argc>1?atoi(argv[1]):10000;
 int N=argc>2?atoi(argv[2]):8;
 int K=argc>3?atoi(argv[3]):9;
 mt19937 gen(argc>4?atoi(argv[4]):45);
 double best[3]={0,0,0};int nonzero[3]={0,0,0},accepted=0;
 for(int i=0;i<trials;i++){
   int n=3+gen()%(N-2),k=2+gen()%(K-1);
   Graph g{n,0};int mode=gen()%3,t[3]={1,1,1};
   if(mode==1)t[2]=2;
   if(mode==2){if(n<4)continue;t[1]=2;t[2]=3;}
   if(gen()%2){
     // Three edge-disjoint paths, plus arbitrary cycles.
     for(int j=0;j<3;j++){int from=0;
       for(int a=0,l=gen()%(n/2+1);a<l;a++){
         int to=gen()%n;if(to!=from)g.add(from,to);from=to;
       }
       if(from!=t[j])g.add(from,t[j]);
     }
     int len=gen()%4;
     for(int j=0;j<len;j++){
       int u=gen()%n,v=gen()%n;if(v!=u){g.add(u,v);g.add(u,v);}
     }
   }else{
     for(int j=1;j<n;j++)g.add(j,gen()%j);
     int a=0;for(int j=0;j<3;j++)a^=1^(1<<t[j]);
     for(int j=2;j<k;j++){
       int u=gen()%n,v=gen()%n;if(v!=u)g.add(u,v);
     }
     for(int j=0;j<g.m;j++)a^=(1<<g.x[j])^(1<<g.y[j]);
     vector<int>odd;for(int j=0;j<n;j++)if(a&(1<<j))odd.push_back(j);
     shuffle(odd.begin(),odd.end(),gen);
     for(int j=1;j<(int)odd.size();j+=2)g.add(odd[j-1],odd[j]);
   }
   if(g.m>55||g.m-n+1>K||!g.init())continue;
   accepted++;
   U l=g.sum(t,3,true);if(!l)continue;
   nonzero[mode]++;
   for(int j=0;j<3;j++){
     rotate(t,t+1,t+3);
     if(j&&mode==0)continue;
     U r=g.sum(t,2,false);
     if(l>r){cout<<"COUNTEREXAMPLE ";g.show(t,l,r);return 1;}
     double rr=double(l)/r;
     if(rr>best[mode]){best[mode]=rr;cout<<"mode "<<mode<<" ";g.show(t,l,r);}
   }
 }
 cout<<"trials "<<trials<<" connected and in limits "<<accepted<<" nonzero "<<nonzero[0]<<" "<<nonzero[1]<<" "<<nonzero[2]<<" best "<<best[0]<<" "<<best[1]<<" "<<best[2]<<"\n";
}
