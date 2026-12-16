"""Exact finite tests for notes/audit-survival.md (1)-(3).

Run python3 survival_exchange.py with assertions enabled.  On a six-cycle
with inner edge 01, collar sites 2,5 and exterior edge 34, we retain
the adaptive deleted set and the data determining it.  For the remote
exchange we use a source and an independent sourceless current on graphs
which may have different couplings (including zero) off the inner box.

As in marked_currents.py, exp(J)=m/k gives integer class weights
2mk, (m-k)^2, m^2-k^2 for zero, positive even, and odd counts after
multiplying by 2mk.  All multiplicities are included.  These are
finite tests of the identities and their explicit exceptional masses.
They do not test the decay of an exceptional mass across a growing gap.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import product
from math import prod

from marked_currents import Experiment, bits

INNER = (1 << 0) | (1 << 1)
OUTER = (1 << 3) | (1 << 4)
stats = Counter()


def cycle(exterior):
    # Vertices 0,1,2,5 span the common part of all graphs.
    ratios = [(4, 3), (7, 5), *exterior, (3, 2)]
    return Experiment(6, [(i, (i + 1) % 6, m, k)
                          for i, (m, k) in enumerate(ratios)])


def exposure(graph):
    """Check adaptive exposure and an exact tested third-current switch."""
    V = graph.V
    big = V ^ OUTER
    g = cache(graph.g)

    def local(H, support, p):
        return graph.comp[H, support & graph.inside[H]][p]

    @cache
    def law(p, x):
        return [(s, u) for s, u in graph.laws[graph.boundary((p, x))].items() if u]

    @cache
    def switched(S, t, b, y):
        # Conditional probability of connecting b,y off S, using the
        # second current after switching plus a sourceless one on D-S.
        U = V ^ S
        if (1 << b | 1 << y) & S:
            return Fraction(0)
        inside = graph.inside[U]
        z = hit = 0
        for u, w in law(0, 0):
            if u & ~inside:
                continue
            z += w
            if graph.components[u | (t & inside)][b] & (1 << y):
                hit += w
        assert z == graph.spins[U][0]
        return Fraction(hit, z)

    for p in bits(INNER):
        b = 1 - p
        for x, y in product(range(6), repeat=2):
            right = Counter()
            new = Counter()
            disconnection = 0
            for s, u in law(p, x):
                for t, w in law(b, y):
                    small = local(INNER, s | t, p)
                    incident = t & ~graph.inside[V ^ small]
                    new[s, small, incident] += u * w * switched(small, t, b, y)
                    if not small & (1 << b):
                        disconnection += u * w
                    if not graph.components[t][b] & small:
                        U = graph.expand(small, t)
                        # Keep the first support, local sum cluster and the
                        # second support incident to the entire exposed union.
                        right[s, small, U, t & graph.inside[U]] += u * w

            left = Counter()
            old = Counter()
            larger, crossing, exact_global = 0, 0, 0
            for s, u in law(p, x):
                for t, w in law(0, 0):
                    small = local(INNER, s | t, p)
                    enlarged = local(big, s | t, p)
                    U = graph.expand(small, t)
                    mass = u * w
                    incident = t & ~graph.inside[V ^ small]
                    old[s, small, incident] += mass * g(V ^ small, b, y)
                    left[s, small, U, t & graph.inside[U]] += mass * g(V ^ U, b, y)
                    larger += mass * g(V ^ enlarged, b, y)
                    global_cluster = graph.components[s | t][p]
                    exact_global += mass * g(V ^ global_cluster, b, y)
                    if graph.expand(INNER, t) & OUTER:
                        crossing += mass * g(V, b, y)
                    else:
                        assert U & enlarged == U
            # Both sides have the same denominator Z_D^2.  The depleted
            # correlations in graph.g are evaluated by a separate spin sum.
            assert left == right
            assert old == new
            earlier = sum(right.values())
            adaptive = sum(old.values())
            assert exact_global == graph.jnum(p, x, b, y)
            assert exact_global <= larger <= earlier + crossing
            assert exact_global <= larger <= adaptive <= disconnection
            assert earlier <= adaptive
            stats["adaptive exposure and survival inequalities"] += 1
            stats["adaptive switch atoms tested"] += len(set(old) | set(new))
            stats["strict lower bounds on local disconnection"] += int(adaptive < disconnection)
            stats["adaptive tests with repeated pairs"] += int(p == x or b == y)
            stats["positive excess over exposed mass before crossing error"] += int(larger > earlier)
            stats["exposure atoms tested"] += len(set(left) | set(right))


def classes(graph):
    """Keep the three count classes separately on every edge."""
    table = defaultdict(dict)
    for word in product(range(3), repeat=graph.nb):
        weight = prod(weights[c] for weights, c in zip(graph.w, word))
        if not weight:
            continue
        boundary = support = 0
        for i, c in enumerate(word):
            if c:
                support |= 1 << i
            if c == 2:
                boundary ^= graph.ends[i]
        table[boundary][word] = (support, weight)
    assert sum(u for _, u in table[0].values()) == graph.z
    return table


def exchange(first, reference):
    """Move v,x to colour two, with graphs in the reversed order."""
    red, blue = classes(first), classes(reference)
    for v in bits(OUTER):
        for x in range(6):
            boundary = first.boundary((v, x))
            joint, independent = Counter(), Counter()
            good_left, good_right = Counter(), Counter()
            bad, total = 0, 0
            for r, (s, u) in red[boundary].items():
                for b, (t, w) in blue[0].items():
                    union = first.expand(OUTER, s | t)
                    swap = first.inside[union]
                    r2 = tuple(b[i] if swap & (1 << i) else r[i] for i in range(first.nb))
                    b2 = tuple(r[i] if swap & (1 << i) else b[i] for i in range(first.nb))
                    # A single involution on every pair of count words,
                    # including the ones where the tests are not preserved.
                    s2, u2 = blue[0][r2]
                    t2, w2 = red[boundary][b2]
                    assert s | t == s2 | t2
                    assert u * w == u2 * w2
                    mass = u * w
                    total += mass
                    joint[r[0], r[3]] += mass
                    independent[b[0], r[3]] += mass
                    if union & INNER:
                        bad += mass
                    else:
                        assert (r[0], r[3]) == (r2[0], b2[3])
                        good_left[r[0], r[3]] += mass
                        # Evaluate the reference independently, by reversing
                        # the graph and source order before the exchange.
                        good_right[b[0], r[3]] += mass
                    stats["two-domain count word pairs"] += 1
            assert total == first.g(first.V, v, x) * first.z * reference.z
            assert good_left == good_right
            tv = sum(abs(joint[c] - independent[c]) for c in set(joint) | set(independent))
            assert tv <= 2 * bad
            stats["joint variation bounds"] += 1
            stats["nonzero joint distance with some good mass"] += int(tv > 0 and bad < total)
            stats["coincident remote endpoints"] += int(v == x)


def run():
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    cases = [
        cycle([(4, 3), (5, 4), (8, 5)]),
        cycle([(7, 5), (3, 2), (6, 5)]),
        cycle([(1, 1), (4, 3), (5, 4)]),
        cycle([(3, 2), (1, 1), (1, 1)]),
    ]
    for graph in cases:
        exposure(graph)
    for first, reference in product(cases, repeat=2):
        if first is not reference:
            exchange(first, reference)
    assert stats["nonzero joint distance with some good mass"] > 0
    assert stats["positive excess over exposed mass before crossing error"] > 0
    for label, total in stats.items():
        print(total, label)


if __name__ == "__main__":
    run()
