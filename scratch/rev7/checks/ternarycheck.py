import numpy as np
from itertools import product
def randomcode(m,r,rng):
  mat=rng.integers(0,2,(r,m),dtype=int)
  mat[:,:r]=np.eye(r,dtype=int)
  A=np.array(list(product([0,1],repeat=r)),dtype=int)@mat%2
  B=np.array(list(product([0,1],repeat=m-r)),dtype=int)
  B=np.pad(B,((0,0),(r,0)))
  return A,B,mat
def examine(m=8,r=4,trials=20):
 rng=np.random.default_rng(45)
 for i in range(trials):
    A,B,mat=randomcode(m,r,rng)
    C=B[:,None,:]^A[None,:,:]
    X=C.reshape((-1,m))
    M=((X@X.T)==0).reshape((len(B),len(A),len(B),len(A)))
    N=M.sum(axis=(1,3))
    d=M[0].sum(axis=2)
    Z=((d>0)*d[:,0,None]).T@(d>0)
    if np.any(Z<N):
        a,b=np.argwhere(Z<N)[0]
        print('counter',(m,r),Z[a,b],N[a,b],mat,B[a],B[b])
        return False
 return True
if __name__=='__main__':
 for m in range(5,12):
    for r in range(2,m):
      if not examine(m,r,80 if m<9 else 3): break
