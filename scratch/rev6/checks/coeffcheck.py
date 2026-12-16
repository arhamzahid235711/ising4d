import numpy as np
from itertools import product, combinations
from collections import Counter
from math import comb
def cauchy(n,A,B,inv=False):
    signs=np.array(list(product([1,-1],repeat=n-1)),dtype=np.int64)
    N=2**(n-1)
    X=np.concatenate([np.ones((N,1),dtype=np.int64),signs],axis=1)
    if inv:
        R=X[:,list(i for i in range(n) if i!=A)];S=X[:,list(i for i in range(n) if i!=B)]
    else:
        R=np.column_stack([X,X[:,A].prod(axis=1)])
        S=np.column_stack([X,X[:,B].prod(axis=1)])
    coefs=Counter()
    edges=list(combinations(range(n),2))
    mask=(np.stack([X[:,i]==X[:,j] for i,j in edges],axis=1)).astype(int)
    l=np.array(list(combinations(range(N),R.shape[1])))
    W=(-(-1)**(A+B) if inv else 1)*np.rint(np.linalg.det(R[l])*np.linalg.det(S[l])).astype(np.int64)
    print('Cauchy',n,A,B,'pos/neg',np.sum(W>0),np.sum(W<0))
    for m,v in zip(mask[l[W!=0]].sum(axis=1),W[W!=0]):coefs[tuple(m.tolist())]+=v
    coefs={k:v for k,v in coefs.items() if v!=0}
    print('distinct nonzero',len(coefs),'negative',sum(v<0 for v in coefs.values()))
    return coefs
def test(coefs,squares=1,trials=2000):
    m=np.array(list(coefs));v=np.array(list(coefs.values()))//min(abs(c) for c in coefs.values())
    rng=np.random.default_rng(24651)
    def compute(q):
        b=np.array([[comb(squares*i,k) for k in range(squares*m.max()+1)] for i in range(m.max()+1)])
        return (b[m,q].prod(axis=1)*v).sum()
    bad=[]
    vec=m[v<0]
    for f in vec[:100]:
        x=compute(f*squares)
        if x<0:bad.append((x,tuple(map(int,f))))
    if not bad:
        for i in range(trials if len(vec) else 0):
            f=vec[rng.integers(len(vec))]
            q=rng.integers(0,1+squares*f)*rng.integers(0,2,len(f))
            x=compute(q)
            if x<0:bad.append((x,tuple(map(int,q))));break
    print('shifted bad?',min(bad) if bad else 'no sample')
if __name__=='__main__':
 for n in [4,5]:
    for a in range(1,n-2):
        c=cauchy(n,[0,1,2],[a,a+1,a+2])
        test(c)
    c=cauchy(n,0,1,True);test(c)
