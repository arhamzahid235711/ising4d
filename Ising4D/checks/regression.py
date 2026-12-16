"""Small graph experiments on inverse correlations and vertex deletion."""
import numpy as np
from itertools import product,combinations
from functools import lru_cache

@lru_cache(None)
def signs(n):
    return np.asarray(list(product([1.,-1.],repeat=n)),dtype=np.float64)

def corr(J):
    v=signs(len(J))
    flat=np.exp(.5*(v*(v@J)).sum(axis=1))
    return (v.T*flat)@v/flat.sum()

def stat(n=8,p=.5,count=1000,width=.16,seed=254):
    rng=np.random.default_rng(seed)
    worst=[0.,0.,0.,0.]
    spec=[None]*4
    for i in range(count):
        j=np.triu((rng.random((n,n))<p)*width*rng.uniform(.4,1.6,size=(n,n)),1)
        J=j+j.T
        G=corr(J)
        U=np.linalg.inv(G)
        H=U.copy()
        np.fill_diagonal(H,0.)
        m=np.abs(G)>1.e-5
        np.fill_diagonal(m,False)
        m[J>0]=False
        C=-H/np.where(m,G**3,1)
        d=rng.integers(n)
        W=J.copy()
        W[:,d]=0.
        W[d,:]=0.
        S=corr(W)
        S[d,d]=0.
        A=(G-S)@U
        scores=[H.max(),-A.min(),np.abs(C*m).max(),np.abs(A[:,d]).max()]
        for k,t in enumerate(scores):
            if t>worst[k]:
                worst[k]=t
                spec[k]=(J,G,H,A,d)
    return worst,spec

if __name__=="__main__":
    for p in [.3,.5,.7]:
        for b in [.15,.35,1.]:
            w,s=stat(8,p,3000,b)
            print(p,b, np.round(w,8))
            if w[0]>1.e-7:
                print(np.round(s[0][0],3),np.round(s[0][2],6))

