"""Exact checks of the real-field identities, contact terms and bridges.

Run python3 fields.py. No nonstandard packages. All arithmetic in the main
checks is integral or rational. A field h_x is encoded by exp(h_x)=m_x/k_x.
The code sums the spin side at nonzero fields independently of the
zero-field current side and the currents with an additional field vertex.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from marked_currents import Experiment, bits, subsets


def indices(n, power):
    return product(range(n), repeat=power)


def sinh(m, k):
    return F(m*m-k*k, 2*m*k)


def tanh(m, k):
    return F(m*m-k*k, m*m+k*k)


class Statistics:
    def __init__(self, exp, fields):
        self.V = exp.V
        assert len(fields) == exp.n
        self.weights = {}
        for U in subsets(self.V):
            tab = Counter()
            for neg in subsets(U):
                w = F(1, 2**U.bit_count())
                for a,b,m,k in exp.ed:
                    q = (1<<a) | (1<<b)
                    if (q & U) == q:
                        w *= F(k,m) if (neg & q).bit_count() == 1 else F(m,k)
                for i in bits(U):
                    m,k = fields[i]
                    w *= F(k,m) if neg & (1<<i) else F(m,k)
                for A in subsets(U):
                    tab[A] += -w if (neg & A).bit_count() & 1 else w
            self.weights[U] = tab

    def ev(self, U, *xs):
        mask = 0
        for x in xs:
            if not U & (1<<x):
                return F(0)
            mask ^= 1<<x
        return self.weights[U][mask] / self.weights[U][0]

    def tau(self, U, a, b):
        return self.ev(U,a,b) - self.ev(U,a)*self.ev(U,b)

    def bond(self, U, a, b, x):
        return self.ev(U,a,b,x) - self.ev(U,a,b)*self.ev(U,x)

    def pressure_factor(self, zero, U, K):
        # exp(-2 R_U(K)), valid also for nonconstant positive fields
        return (self.weights[U ^ K][0] * zero.weights[U][0] /
                (self.weights[U][0] * zero.weights[U ^ K][0]))**2


def real(exp, fields, second):
    stats = Counter()
    n, V = exp.n, exp.V
    zero = Statistics(exp, [(1,1)]*n)
    v, w = Statistics(exp, fields), Statistics(exp, second)
    W = lambda a,b: exp.W[min(a,b),max(a,b)]
    # Direct spin check of deletion and the pressure exponent.
    for U in subsets(V):
        for K in subsets(U):
            assert v.pressure_factor(zero,U,K) <= prod(
                1-tanh(*fields[i])**2 for i in bits(K))
            for a in bits(U):
                bound = sum((zero.ev(U,a,x)-zero.ev(U^K,a,x))*tanh(*fields[x])
                            for x in range(n))
                # Increment in a single positive field h is bounded by
                # tanh(h) times the covariance at the original field.
                assert 0 <= v.ev(U,a)-v.ev(U^K,a) <= bound
                stats["site deletion"] += 1
    for a,x in indices(n,2):
        mass = W(a,x)
        total = sum(t*v.pressure_factor(zero,V,K) for K,t in mass.items())
        assert total == exp.z**2*v.tau(V,a,x)
        stats["field covariance"] += 1
        for b in range(n):
            def val(a,b,x):
                return sum(t*v.pressure_factor(zero,V,K)*v.ev(V^K,b)
                           for K,t in W(a,x).items())
            assert val(a,b,x) + val(b,a,x) == exp.z**2*v.bond(V,a,b,x)
            assert 0 <= v.bond(V,a,b,x) <= sum(
                tanh(*fields[y])*(zero.ev(V,a,b,x,y)-zero.ev(V,a,b)*zero.ev(V,x,y))
                for y in range(n))
            stats["field derivative"] += 1
    # Disconnected component pairs with two different real field tests.
    for a,x,b,y in indices(n,4):
        if a == b:
            continue
        lhs = sum(t*v.pressure_factor(zero,V,K)*w.tau(V^K,b,y)
                  for K,t in W(a,x).items())
        rhs, by_set = F(0), Counter()
        for S,swt in exp.laws[exp.boundary((a,x))].items():
            for T,twt in exp.laws[exp.boundary((b,y))].items():
                C = exp.components[S|T]
                K, L = C[a], C[b]
                if K != L:
                    by_set[K,L] += swt*twt
        for (K,L), t in by_set.items():
            rhs += t*v.pressure_factor(zero,V,K)*w.pressure_factor(zero,V^K,L)
        assert lhs == rhs
        stats["two field tests"] += 1
    return stats


def ghost(exp, fields):
    n = exp.n
    v = Statistics(exp,fields)
    extra = [(i,n,m,k) for i,(m,k) in enumerate(fields) if m>k]
    E = Experiment(n+1, exp.ed + extra)
    stats = Counter()
    for a,b in indices(n,2):
        if a == b:
            continue
        for i in range(n):
            assert (E.jnum(a,i,b,n)+E.jnum(a,n,b,i)) == E.z**2*v.bond(exp.V,a,b,i)
            stats["field vertex"] += 1
        # Look at bridges in the support, regardless of the positive odd
        # multiplicity on the first colour or even multiplicity on the second.
        # A bridge in the ghost star must be last on any simple path.
        piv, unit = Counter(), Counter()
        for S,t in E.laws[E.boundary((a,n))].items():
            for T,u in E.laws[E.boundary((b,n))].items():
                seen = 0
                for j, (x,_,m,k) in enumerate(extra, start=exp.nb):
                    if not S & (1<<j):
                        continue
                    C = E.components[(S|T) & ~(1<<j)][a]
                    if C & (1<<n):
                        continue
                    # If b lies on the a side the second current
                    # also crosses this cut oddly. Such a bridge cannot
                    # have just one unit in the sum.
                    if C & (1<<b):
                        assert T & (1<<j)
                        stats["shared support bridge"] += 1
                        continue
                    seen += 1
                    assert C & (1<<x)
                    ordinary = E.components[(S|T) & exp.E]
                    assert ordinary[a] != ordinary[b]
                    cosh = F(m*m+k*k, 2*m*k)
                    piv[x] += t*u/(sinh(m,k)*cosh)
                    if not T & (1<<j):
                        # Sum with weight of count one divided by h_x.
                        unit[x] += t*u/sinh(m,k)
                assert seen <= 1
        for x,_,m,k in extra:
            assert piv[x] == unit[x] == E.jnum(a,x,b,n)
            stats["field bridge"] += 1
    return stats


def translation(exp):
    # Test on transitive finite cyclic groups. Each edge parameter exp(J)
    # must be constant on translations of that unoriented edge.
    n, V = exp.n, exp.V
    sh = {}
    for a,b,m,k in exp.ed:
        sh[a,b] = sh[b,a] = F(m**4-k**4,4*m*m*k*k)
    assert all(sh[(a+1)%n,(b+1)%n] == sh[a,b] for a,b in sh)
    G = [exp.g(V,0,a) for a in range(n)]
    chi, B = sum(G), sum(q*q for q in G)
    z2 = exp.z**2
    g = sum(exp.g(V,0,x)*exp.g(V,b,y) - F(exp.jnum(0,x,b,y),z2)
            for x,b,y in indices(n,3))/chi**4
    # Unnormalised number of bridges integrated over X and ordered bonds.
    bridge = sum(sh[a,b]*exp.jnum(0,a,b,x) for (a,b) in sh for x in range(n))
    direct = F()
    single = Counter()
    moment = Counter()
    for x in range(n):
        for S,u in exp.laws[exp.boundary((0,x))].items():
            C = exp.components[S][0]
            single[C] += F(u, exp.z*chi)
            for T,w in exp.laws[0].items():
                total = S|T
                k = sum(not (exp.components[total^(1<<j)][0] & (1<<x))
                        for j in bits(total))
                assert k <= C.bit_count()-1
                direct += u*w*k
    assert direct == bridge
    m = sum(w*C.bit_count() for C,w in single.items())
    assert m >= 1 + bridge/(z2*chi)
    assert sum(single.values()) == 1
    for C,w in single.items():
        for a,b in product(bits(C), repeat=2):
            moment[(b-a)%n] += w
    assert all(moment[d] <= 2*chi*G[d] for d in range(n))
    left0, left1, left2 = F(),F(),F()
    for K,a in single.items():
        for L,b in single.items():
            for shift in range(n):
                rotated = (L<<shift & V) | (L>>(n-shift))
                count = (K&rotated).bit_count()
                left0 += a*b*int(count>0)
                left1 += a*b*count
                left2 += a*b*count**2
    assert left0 <= chi**2*g and left1 == m*m
    assert left2 == sum(z*z for z in moment.values()) <= 4*chi**2*B
    assert left1**2 <= left0*left2
    assert (1/chi+bridge/(z2*chi**2))**4 <= 4*B*g
    return Counter({"translated overlap":1})


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    field = [(1,1),(17,16),(9,4),(15,7),(7,3)]
    second = [(23,11),(14,9),(8,7),(9,7),(1,1)]
    graphs = [
        (2, [(0,1,2,1)]),
        (3, [(0,1,15,13),(1,2,8,5)]),
        (3, [(0,1,11,10),(0,2,5,3),(1,2,7,4)]),
        (4, [(0,1,2,1),(2,3,7,4)]),
        (4, [(0,1,5,4),(1,2,20,13),(2,3,13,7),(0,3,7,2)]),
        (5, [(0,1,7,6),(0,2,5,2),(0,3,8,7),(1,3,5,3),(1,4,20,19),(2,4,5,4)]),
    ]
    totals = Counter()
    for n, graph in graphs:
        exp = Experiment(n,graph)
        checks = real(exp,field[:n],second[:n])
        if len(graph)+n-1<=7:
            checks.update(ghost(exp,field[:n]))
        print(n,"vertices,",len(graph),"physical bonds.",dict(checks),flush=True)
        totals.update(checks)
    for n in range(3,9):
        for m,k in [(7,6),(5,2)]:
            totals.update(translation(Experiment(n,[(a,(a+1)%n,m,k) for a in range(n)])))
    totals.update(translation(Experiment(4,[(a,b,5+(b-a==2),3) for a,b in combinations(range(4),2)])))
    print("All checks passed.",dict(totals))


if __name__ == "__main__":
    main()
