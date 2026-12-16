import numpy as np
from itertools import product
from functools import lru_cache
@lru_cache(None)
def signs(n):
    return np.array([(1,)+v for v in product([1,-1],repeat=n-1)],dtype=np.float64)

def reflection(J):
    n=len(J)
    v=signs(n)
    spinPair=v[:,None,:]*v[None,:,:]
    en=np.einsum('si,ij,sj->s',v,J,v)/2
    w=np.exp(en);Z=w.sum()
    W={};E={}
    for verts in range(1,1<<n,2):
        mask=(verts>>np.arange(n))%2
        e=np.einsum('si,ij,sj->s',v*mask,J,v*mask)/2
        E[verts]=e
        W[verts]=np.exp(e[:,None]+e[None,:])
    for verts in range(2,1<<n,2):
        mask=(verts>>np.arange(n))%2
        e=np.einsum('si,ij,sj->s',v*mask,J,v*mask)/2
        E[verts]=e
        W[verts]=np.exp(e[:,None]+e[None,:])
    W[0]=1.
    H={}
    for verts in range(1,1<<n,2):
        z=W[verts].copy()
        for h in H:
            if not h&~verts:z-=H[h]*W[verts^h]
        H[verts]=z
    R=sum(H[h]*W[((1<<n)-1)^h] for h in H if h&2)
    M=v[:,1,None]*R/Z**2
    M_2=M-(w@v[:,1]/Z)*(w[:,None]*w[None,:]/Z**2)
    had=np.ones((len(v),len(v)))
    for i in range(1,n):had*=np.where(v[None,:,i]<0,v[:,None,i],1)
    Q=had.T@M_2@had
    return M,M_2,Q
if __name__=='__main__':
 rng=np.random.default_rng(44)
 for n in range(3,8):
    low=0.;mint=0.
    for i in range(10):
        j=np.triu(rng.uniform(.05,.65,(n,n)),1);J=j+j.T
        m,m2,Q=reflection(J)
        low=min(np.linalg.eigvalsh(Q).min(),low)
        mint=min(Q.min(),mint)
        if low<-1.e-7:
            print(n,low,np.round(Q,3) if n<5 else '',flush=True)
            break
    print(n,low,mint)
