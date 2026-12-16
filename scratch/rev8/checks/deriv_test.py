from regression import *
def study(n=8,trials=1000,beta=.18,p=.6):
 v=signs(n);rng=np.random.default_rng(192)
 abc=np.array(list(combinations(range(1,n),3)));ab=np.array(list(combinations(range(1,n),2)))
 B=np.prod(v[:,abc],axis=2);E=np.prod(v[:,ab],axis=2)
 props={}
 for rep in range(trials):
  j=np.triu((rng.random((n,n))<p)*beta*rng.uniform(.4,1.6,size=(n,n)),1);J=j+j.T
  fy=np.exp(.5*(v*(v@J)).sum(axis=1));fy/=fy.sum()
  G=(v.T*fy)@v;U=np.linalg.inv(G);P=U@(v.T*fy)@B;F=B-v@P
  k=(F.T*(v[:,0]*fy))@E
  L=-(F.T*(fy*(v@U[0])*v[:,0]))@v
  for a in [0,1,2]:
   I=(abc[:,None,:,None]==ab[None,:,None,:]).sum(axis=(2,3))==a
   props['k'+str(a)]=min(props.get('k'+str(a),0),k[I].min())
  for a in [0,1]:
   I=(abc[:,:,None]==np.arange(1,n)).sum(axis=1)==a
   props['L'+str(a)]=min(props.get('L'+str(a),0),L[:,1:][I].min())
  props['radial']=min(props.get('radial',0),(L@J[0]).min())
 return {k:round(float(val),10) for k,val in props.items()}
if __name__=='__main__':
 for b in [.05,.15,.35,.65,1.]:
  print(b,study(8,1000,b))
