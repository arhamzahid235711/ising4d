"""Rational finite tests for reflection folds and the auxiliary pair of spin layers.

The single-current sums use marked_currents.Experiment. The bilayer spin sums
use independent direct enumeration of pairs of spin configurations. No
truncation of a multiplicity or Taylor series is involved.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod
from marked_currents import Experiment, bits, subsets


def fold(k, nh, edges, flat=()):
    # Left vertices have indices 0,...,k-1. The next k belong to the
    # right. The last nh vertices are on the reflecting plane.
    n = 2*k + nh
    mirror = [i+k if i < k else i-k if i < 2*k else i for i in range(n)]
    full_edges = list(edges)+[(mirror[i], mirror[j], m, r) for i,j,m,r in edges]+list(flat)
    example = Experiment(n,full_edges)
    plane = sum(1<<i for i in range(2*k,n))
    left = list(range(k))
    onside = left + list(bits(plane))
    counts = Counter()

    def proj(i):
        return min(i,mirror[i])

    def missed(total):
        # Boolean exploration from the fixed vertices on the projected graph.
        s = plane
        while True:
            old = s
            for l in bits(total):
                i, j = map(proj,full_edges[l][:2])
                if i == j or min(i,j) >= 2*k:  # no horizontal propagation on H needed
                    continue
                e = (1<<i)|(1<<j)
                if e & s:
                    s |= e
            if old == s:
                return sum(1<<i for i in range(n) if not s & (1<<proj(i)))

    rem = {U:missed(U) for U in range(1<<example.nb)}
    D, Z, G = example.V, example.z, example.g
    law = lambda u,v: example.laws[example.boundary((u,v))]
    for y in onside:
        p = G(D,y,mirror[y])
        assert sum(wt for T,wt in example.laws[0].items() if not (rem[T]>>y)&1) == Z*p
        counts["fold hit"] += 1
        for a in left:
            for x in onside:
                ax = (1<<a)|(1<<x)
                first = sum(wt for T,wt in law(a,x).items() if rem[T] & (1<<x))
                assert first == Z*(G(D,a,x)-G(D,a,mirror[x]))
                counts["source difference"] += 1
                event = sum(wt for T,wt in law(a,x).items()
                            if rem[T] & (1<<x) and not rem[T] & (1<<y))
                inserted = sum(wt*G(rem[T],a,x) for T,wt in example.laws[0].items()
                               if rem[T]&ax == ax and not rem[T] & (1<<y))
                assert event == inserted
                assert event <= first*p
                counts["folded exposure"] += 1
    return counts


class Pair:
    """A finite graph copied twice with exp(rung strength) given as a rational."""

    def __init__(self, exp, ratios, U):
        self.U = U
        states = {}
        for minus in subsets(U):
            states[minus] = prod(F(r,m) if (minus & exp.ends[i]).bit_count()==1 else F(m,r)
                                 for i,(_,_,m,r) in enumerate(exp.ed)
                                 if exp.ends[i] & U == exp.ends[i])
        self.same, self.diff = Counter(), Counter()
        Z = F()
        for a,b in product(states,repeat=2):
            wt = states[a]*states[b]
            for x in bits(U):
                m, r = ratios[x]
                wt *= F(r,m) if ((a^b)>>x)&1 else F(m,r)
            Z += wt
            for x,y in product(bits(U),repeat=2):
                self.same[x,y] += -wt if ((a>>x)^(a>>y))&1 else wt
                self.diff[x,y] += -wt if ((a>>x)^(b>>y))&1 else wt
        self.normalised = Z/sum(states.values())**2
        for x,y in product(bits(U),repeat=2):
            self.same[x,y] /= Z
            self.diff[x,y] /= Z
            assert self.same[x,y] >= 0 and self.diff[x,y] >= 0

    def both(self,x,y):
        return self.same[x,y]+self.diff[x,y]


def layers(n, edges, ratios):
    exp = Experiment(n,edges)
    D = exp.V
    pairs = {U:Pair(exp, ratios, U) for U in subsets(D)}
    F0 = pairs[D]
    counts = Counter()
    for K in subsets(D):
        rem = pairs[D ^ K]
        assert rem.normalised <= F0.normalised
        for x in range(n):
            delta = F0.diff[x,x] - rem.diff[x,x]
            assert 0 <= delta <= 2*sum(F0.same[x,v]*F0.diff[x,v] for v in bits(K))
            counts["rung response"] += 1
    for x,y in product(range(n), repeat=2):
        mass = exp.W[min(x,y),max(x,y)]
        rhs = sum(w*prod(F(*ratios[z]) for z in bits(K))*pairs[D^K].normalised
                  for K,w in mass.items())
        assert rhs == F0.both(x,y)*F0.normalised*exp.z**2
        counts["bilayer identity"] += 1
        # This coefficient is 2 tanh(lambda / 2), a lower bound on lambda.
        cost = sum(exp.g(D,x,z)*F(2*(m-r),m+r)*F0.both(z,y)
                   for z,(m,r) in enumerate(ratios))
        assert F0.diff[x,y] <= cost
        assert F0.both(x,y) <= exp.g(D,x,y) + cost
        counts["bilayer exit"] += 1
    return counts


def main():
    if not __debug__:
        raise RuntimeError("Enable Python assertions.")
    totals = Counter()
    for case in [
        (1,1,[(0,2,5,3)]),
        (2,1,[(0,4,9,5),(0,1,8,7),(1,4,5,2)]),
        (2,2,[(0,4,3,2),(0,1,7,3),(1,5,4,3)],[(4,5,5,2)]),
        (3,1,[(0,1,5,4),(1,2,5,3),(0,6,7,5),(2,6,10,7)]),
        (3,2,[(0,1,7,5),(1,6,7,4),(2,7,3,2)]),
    ]:
        totals.update(fold(*case))
    for n,edges in [
        (1,[]),
        (2,[(0,1,2,1)]),
        (3,[(0,1,9,7),(1,2,10,3),(0,2,5,4)]),
        (4,[(0,1,2,1),(2,3,8,7)]),
        (4,[(0,1,3,2),(0,3,9,7),(1,2,12,11),(2,3,7,3),(0,2,4,3)]),
        (5,[(0,1,7,4),(1,2,4,3),(2,3,6,5),(3,4,10,9),(0,4,5,2)]),
    ]:
        for rungs in ([(5,3)]*n, [(1,1),(10,7),(3,1),(1,1),(5,4)][:n]):
            totals.update(layers(n,edges,rungs))
    print("All checks passed.",dict(totals))


if __name__ == "__main__":
    main()

