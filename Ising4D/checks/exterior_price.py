"""Exact finite-volume tests of the exposure identities in notes/exterior-price.tex.

Run python3 -B Ising4D/checks/exterior_price.py from the repository root.
The helper in marked_currents.py sums all edge counts by parity and support,
including positive even counts. Here every ordered quadruple is tested, even
if repeated terminals cancel and if the specified sources have zero mass.
Deleted-graph correlations are obtained independently by summing the spins.

All weights in a pair of currents have common denominator experiment.z**2.
The checks concern finite identities only. They do not test a mixing estimate.
"""
from collections import Counter
from fractions import Fraction
from itertools import product

from marked_currents import Experiment, bits, subsets


def reached(roots, start):
    """Union of the components of all vertices in a bit mask."""
    output = 0
    for vertex in bits(start):
        output |= roots[vertex]
    return output


def test_graph(n, edges):
    graph = Experiment(n, edges)
    total = Counter()
    vertices = graph.V
    regions = list(subsets(vertices))
    choices = list(product(range(n), repeat=2))
    laws = {p: graph.laws[graph.boundary(p)] for p in choices}
    masses = {p: sum(laws[p].values()) for p in choices}
    comps = graph.components
    # This independent representation uses spin sums on every induced subgraph.
    g = {(p, deleted): graph.g(vertices ^ deleted, *p)
         for p in choices for deleted in regions}

    def closure(region, support, start):
        roots = graph.comp[region, support & graph.inside[region]]
        return reached(roots, region & start)

    # C in the proof of (set-union-hit) is sampled with two sourceless currents.
    sourceless = graph.laws[0]
    unions = {h: Counter() for h in regions}
    for s, ws in sourceless.items():
        for t, wt in sourceless.items():
            for h in regions:
                unions[h][reached(comps[s | t], h)] += ws * wt

    for ax in choices:
        a, _ = ax
        # In the supplemented pair, K0 is found inside H, then U uses
        # WHOLE second-colour components, with no restriction to H.
        exposed = {h: Counter() for h in regions}
        for s, ws in laws[ax].items():
            for t, wt in sourceless.items():
                for h in regions:
                    k0 = closure(h, s | t, comps[s][a])
                    u = reached(comps[t], k0)
                    assert not (k0 & ~u) and not (u & ~comps[s | t][a])
                    exposed[h][u] += ws * wt

        for by in choices:
            b, _ = by
            # Direct evaluation of both original events in the ax,by pair.
            hit = Counter()
            avoid = Counter()
            for s, ws in laws[ax].items():
                for t, wt in laws[by].items():
                    union = comps[s | t][a] | comps[s | t][b]
                    for h in regions:
                        if closure(h, s | t, comps[s][a]) & comps[t][b]:
                            hit[h] += ws * wt
                        if not h & union:
                            avoid[h] += ws * wt

            p = graph.W[tuple(sorted(ax))]
            q = graph.W[tuple(sorted(by))]
            independent = {
                v: sum(wk * wl for k, wk in p.items() for l, wl in q.items()
                       if k & l & v) for v in regions
            }
            for h in regions:
                difference = sum(w * (g[by, 0] - g[by, u])
                                 for u, w in exposed[h].items())
                assert hit[h] == difference
                total["annular identity"] += 1
                # Every V containing H is allowed. The exception is measured
                # on the supplemented first arm, before any reciprocal test.
                for extra in subsets(vertices ^ h):
                    v = h | extra
                    bad = sum(w for u, w in exposed[h].items() if u & ~v)
                    assert hit[h] * graph.z**2 <= (
                        independent[v] + masses[by] * graph.z * bad)
                    total["annular bound"] += 1
                complementary = sum(w * g[ax, c] * g[by, c]
                                    for c, w in unions[h].items())
                assert avoid[h] == complementary
                total["set avoidance"] += 1
                touch = masses[ax] * masses[by] - avoid[h]
                upper = (masses[by] * sum(w for k, w in p.items() if k & h)
                         + masses[ax] * sum(w for k, w in q.items() if k & h))
                assert touch * graph.z <= upper
                total["set bound"] += 1
    return total


def wrong_deleted_sets():
    # e^J=2 on 0--1, a=x=0, b=y=1, H={0}. The true event is a
    # positive even second count. K0={0} always gives zero difference.
    # Deleting the full first sum component includes first-only hits.
    g = Experiment(2, [(0, 1, 2, 1)])
    actual = small = whole = 0
    for s, ws in g.laws[0].items():
        for t, wt in g.laws[0].items():
            actual += ws * wt * bool(g.components[t][1] & 1)
            small += ws * wt * (1 - g.g(g.V ^ 1, 1, 1))
            whole += ws * wt * (1 - g.g(g.V ^ g.components[s | t][0], 1, 1))
    result = tuple(Fraction(w, g.z**2) for w in (actual, small, whole))
    assert result == (Fraction(1, 5), 0, Fraction(9, 25))
    print("True event, deleting K0 only, deleting full component", *result)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled.")
    cases = [
        (1, []),
        (2, [(0, 1, 2, 1)]),
        (3, [(0, 1, 3, 2), (1, 2, 5, 3)]),
        (4, [(0, 1, 7, 5), (1, 2, 1, 1), (2, 3, 8, 5)]),
        (4, [(0, 1, 2, 1), (0, 2, 5, 3), (1, 2, 6, 5), (2, 3, 9, 4)]),
        (4, [(0, 1, 7, 4), (1, 2, 11, 9), (2, 3, 3, 2), (0, 3, 4, 3)]),
    ]
    counts = Counter()
    for size, bonds in cases:
        counts.update(test_graph(size, bonds))
    print("All finite checks passed.", dict(counts))
    wrong_deleted_sets()
