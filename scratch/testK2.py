from regression import *
def testK(n=8, trials=500, beta=.18, p=.5):
 v=signs(n);rng=np.random.default_rng(192)
 abc=np.array(list(combinations(range(0,n),3)))
 B=np.prod(v[:,abc],axis=2)
 bad=0;maxpos=-10.;maxneg=-1; maxnegrel=-1
 for rep in range(trials):
  j=np.triu((rng.random((n,n))<p)*beta*rng.uniform(.4,1.6,size=(n,n)),1);J=j+j.T
  fy=np.exp(.5*(v*(v@J)).sum(axis=1));fy/=fy.sum()
  G=(v.T*fy)@v;U=np.linalg.inv(G);K=(U[0,:]@(v.T*fy))@B
  prod=np.prod(G[0,abc],axis=1)
  extra=np.prod(G[0,abc[:,1:]],axis=1)*0+(abc[:,0]==0)*G[abc[:,1],abc[:,2]]; K-=extra; ratio=-K/(1e-10+2*prod)
  if K.max()>maxpos:maxpos=K.max();spec=(J,G,U,K,abc[np.argmax(K)])
  if K.max()>1e-8:bad+=1
  if ratio.max()>maxneg:maxneg=ratio.max();specneg=(J,G,U,K,abc[np.argmax(ratio)])
  maxnegrel=max(maxnegrel,ratio.max()/U[0,0])
 return [bad,maxpos,maxneg,maxnegrel],spec,specneg
if __name__=='__main__':
 for b in [.05,.15,.3,.55,.9,1.2]:
  for p in [.35,.65,1.]:
   res,s,t=testK(8,2000,b,p);print(b,p,np.round(res,8))
   if res[1]>1.e-6:np.savez('../../scratch/res-bad.npz', J=s[0], H=s[4])
