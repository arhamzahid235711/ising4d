"""Residual cubic Gram tests. Floating point only, no theorem depends on these experiments."""
from regression import *
import itertools
def perm3(G,A,B):
    def mats(ia,ib):
        return G[A[:,ia,None],B[None,:,ib]]
    r=0
    for j,k,l in itertools.permutations(range(3)):
        r=r+mats(0,j)*mats(1,k)*mats(2,l)
    return r
def examine(n,count,p,beta,seed=2458):
    rng=np.random.default_rng(seed)
    v=signs(n); ABC=np.array(list(combinations(range(n),3)))
    T=np.prod(v[:,ABC],axis=2)
    pos=0.;upper=0.;maxratio=0.;maxD=0.;maxS=0.;worstU=0.
    E=np.eye(n)
    Pmat=sum(E[:,ABC[:,q]] for q in range(3))
    for t in range(count):
        j=np.triu((rng.random((n,n))<p)*beta*rng.uniform(.1,1.9,size=(n,n)),1)
        J=j+j.T
        w=np.exp(.5*(v*(v@J)).sum(axis=1));w/=w.sum()
        G=(v.T*w)@v;U=np.linalg.inv(G)
        H=(v.T*w)@T
        P=U@H
        K=(T.T*w)@T-H.T@P
        Bnd=perm3(G,ABC,ABC)
        main=sum(E[:,ABC[:,q]]*G[ABC[:,(q+1)%3],ABC[:,(q+2)%3]][None,:] for q in range(3))
        D=(main-P)/2
        d0=np.prod(G[:,ABC],axis=2)
        maxD=max(maxD,(D-d0).max(),(-D).max())
        maxS=max(maxS,(-P*Pmat).max())
        U0=U.copy();np.fill_diagonal(U0,0.)
        worstU=max(worstU,U0.max())
        if K.min()<-pos:pos=-K.min()
        if (K-Bnd).max()>upper:upper=(K-Bnd).max()
        maxratio=max(maxratio,np.max(K/(1.e-9+Bnd)))
    return [pos,upper,maxratio,maxD,maxS,worstU]
if __name__=='__main__':
    for p,b in itertools.product([.28,.48,.9],[.08,.25,.6]):
        print(p,b,np.round(examine(9,1600,p,b),8),flush=True)
