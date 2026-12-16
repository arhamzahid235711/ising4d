"""Exact checks that keep depleted graphs on the right side of identities.

Run python3 disjoint.py without -O. The nonuniform ferromagnetic graphs
include cut edges and triangles. Every listed spin covariance is computed
by a Walsh sum independent of the component expansion of the current mass.
The current masks retain all positive even counts as well as the odd counts.
"""
from collections import Counter
from functools import cache
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
from marked_currents import Experiment, bits, subsets


def check(exp):
    V = exp.V
    vol = range(exp.n)
    stats = Counter()
    Z = exp.z
    g = cache(exp.g)

    @cache
    def ev(U, *indices):
        mask = 0
        for i in indices:
            if not U & (1 << i):
                return Q(0)
            mask ^= 1 << i
        return Q(exp.spins[U][mask], exp.spins[U][0])

    @cache
    def split(U,a,x,b,y):
        return (ev(U,a,x,b,y) + g(U,a,x)*g(U,b,y) -
                g(U,a,b)*g(U,x,y) - g(U,a,y)*g(U,x,b))/2

    def W(a,x):
        return exp.W[min(a,x),max(a,x)]

    @cache
    def triple(a,x,b,y,c,z):
        return sum(w*split(V^K,b,y,c,z) for K,w in W(a,x).items())/Q(Z**2)

    @cache
    def disjoint(a,x,b,y):
        result = Counter()
        for S,p in exp.laws[exp.boundary((a,x))].items():
            for T,q in exp.laws[exp.boundary((b,y))].items():
                C = exp.components[S|T]
                if C[a] != C[b]:
                    result[C[a],C[b]] += p*q
        assert sum(result.values()) == Z**2*split(V,a,x,b,y)
        return result

    for x,a,y,b in product(vol, repeat=4):
        I = g(V,x,a)*g(V,y,b)-split(V,x,a,y,b)
        bound = g(V,x,a)*g(V,x,y)*g(V,x,b)
        for i,j,m,k in exp.ed:
            theta = Q(m*m-k*k, m*m+k*k)
            for u,v in ((i,j),(j,i)):
                bound += theta*g(V,v,a)*sum(
                    w*g(V^K,y,v)*g(V^K,v,b)
                    for K,w in W(x,u).items())/Z**2
        assert I <= bound
        stats["restricted AG with tanh"] += 1
        if I == bound:
            stats["AG ties"] += 1

    @cache
    def delta(K,L,c,d):
        return g(V,c,d)-g(V^K,c,d)-g(V^L,c,d)+g(V^K^L,c,d)

    for a,x,b,y in product(vol, repeat=4):
        joint = disjoint(a,x,b,y)
        for c,d in exp.pairs:
            # Include also c=d. The perturbation at this pair is constant.
            U = g(V,c,d)
            def der(*t):
                return ev(V,c,d,*t)-U*ev(V,*t)
            def bil(i,j,k,l):
                return der(i,j)*g(V,k,l)+g(V,i,j)*der(k,l)
            true = (der(a,x,b,y)+bil(a,x,b,y)-bil(a,b,x,y)-bil(a,y,x,b))/2
            pos = (triple(a,c,d,x,b,y)+triple(a,d,c,x,b,y)
                   +triple(b,c,d,y,a,x)+triple(b,d,c,y,a,x))
            val = sum(w*delta(K,L,c,d) for (K,L),w in joint.items())/Q(Z**2)
            assert true == pos-2*val, (a,x,b,y,c,d,true,pos,val)
            stats["differential J"] += 1
            if any(delta(K,L,c,d)<0 for K,L in joint):
                stats["negative pointwise"] += 1
            if val < 0:
                stats["negative average"] += 1
            if val > 0:
                stats["positive average"] += 1
            t0 = triple(a,x,b,y,c,d)
            assert t0 == triple(c,d,b,y,a,x) == triple(b,y,a,x,c,d)
            stats["triple order"] += 1

    @cache
    def partition(F):
        return sum(w for H,w in exp.laws[0].items() if not H & F)

    @cache
    def hull(F):
        mask = 0
        for i in bits(F):
            mask |= exp.ends[i]
        return mask

    for E in subsets(exp.E):
        if not E:
            continue
        for F in subsets(exp.E^E):
            if F == 0 or hull(E) & hull(F):
                continue
            # The denominator product is itself a product of current sums.
            unlinked = 0
            for S,p in exp.laws[0].items():
                for T,q in exp.laws[0].items():
                    if T & (E|F):
                        continue
                    if not exp.expand(hull(E), S|T) & hull(F):
                        unlinked += p*q
            assert unlinked <= partition(E)*partition(F) <= Z*partition(E|F)
            stats["partition"] += 1
    return stats


def run():
    assert __debug__
    graphs = [
        (1, []),
        (3, [(0,1,7,5), (1,2,5,2)]),
        (4, [(0,1,2,1), (2,3,13,6)]),
        (4, [(0,1,7,4), (1,2,11,9), (2,3,3,2), (0,3,4,3)]),
        (4, [(i,j,10+i+3*j,9+j) for i,j in combinations(range(4),2)]),
        (5, [(0,1,7,6), (0,2,4,3), (0,3,3,2), (1,3,8,3), (1,4,20,19), (2,4,5,4)]),
    ]
    total = Counter()
    for n, edges in graphs:
        row = check(Experiment(n,edges))
        total.update(row)
        print(n, 'vertices,',len(edges),'edges.',dict(row),flush=True)
    assert total["negative pointwise"] and total["positive average"]
    print('All checks passed.',dict(total))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions.")
    run()
