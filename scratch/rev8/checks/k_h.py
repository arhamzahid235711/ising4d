from regression import *
def test(n=7,N=500,p=.7,beta=.25,M=.25):
  v=signs(n);xx=np.column_stack([np.ones(len(v)),v])
  ab=np.array(list(combinations(range(n),2)));T=np.prod(v[:,ab],axis=2)
  rng=np.random.default_rng(353)
  worst=np.zeros((3,2,2))
  minH=0;maxH=0;minQ=0;maxQ=0;minQ1=0;maxQ1=0
  for t in range(N):
    j=np.triu((rng.random((n,n))<p)*beta*rng.uniform(.1,1.9,size=(n,n)),1)
    J=j+j.T
    h=rng.uniform(0,M*2,n)
    w=np.exp(.5*(v*(v@J)).sum(axis=1)+v@h);w/=w.sum()
    m=w@v;G=(xx.T*w)@xx;U=np.linalg.inv(G)
    P=U@(xx.T*w)@T;F=T-xx@P
    K=(F.T*w)@T;minH=min(minH,K.min())
    Z=(F.T*(w*(v[:,0]-m[0])))@F
    overlap=(ab[:,None,:,None]==ab[None,:,None,:]).sum(axis=(2,3))
    touch=(ab[:,0]==0)
    for a in range(3):
      for b in range(2):
        for c in range(2):
          mask=(overlap==a)&(touch[:,None]==b)&(touch[None,:]==c)
          if mask.any():worst[a,b,c]=max(worst[a,b,c],Z[mask].max())
    R=U[1:,1:]
    ID=np.eye(n)
    V=K[:,[(i,j) in [(0,k) for k in range(1,n)] for i,j in ab]]
    Q=V@R[1:,1:]@V.T
    minQ=min(minQ,Q.min());maxQ=max(maxQ,Q.max())
    # directional: D_{b} where b=C^-1 m
    Z=(F.T*(w*((v-m)@(R@m))))@F
    maxH=max(maxH,Z.max())
    Q1=V@R[1:,1:];minQ1=min(minQ1,Q1.min());maxQ1=max(maxQ1,Q1.max())
  print(beta,M,'worst',np.round(worst.reshape(-1),6),'Kmin,Drad max, Qmin/max, min:max Cm:',np.round([minH,maxH,minQ,maxQ,minQ1,maxQ1],7))
if __name__=='__main__':
 for b in [.12,.25,.55]:
  for m in [.1,.6,1.3]:test(beta=b,M=m)
