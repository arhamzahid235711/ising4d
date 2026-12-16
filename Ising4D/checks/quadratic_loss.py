"""Finite identities for notes/quadratic-loss.tex, using exact rational sums.

Run python3 -B Ising4D/checks/quadratic_loss.py from the repository root.
Each root has a fixed terminal profile, normalised only on the FULL graph.
All ordered triples are included, allowing coincidences. The underlying
enumerator in marked_currents.py sums every multiplicity, grouped by support
and parity. The spin oracle evaluates disconnection on each induced graph.
No finite check here can establish the estimates with logarithmic cutoffs.
"""
from collections import Counter
from fractions import Fraction
from itertools import product

from marked_currents import Experiment, bits, subsets


def graph_tests(n, edges):
    counts = Counter()
    full = (1 << n) - 1
    masks = list(subsets(full))
    roots = range(n)
    models = {u: Experiment(n, [bond for bond in edges
                                if u >> bond[0] & 1 and u >> bond[1] & 1])
              for u in masks}
    whole = models[full]

    for profile in (lambda p, y: 1,
                    lambda p, y: 2 + p + y*y + 3*(p == y),
                    lambda p, y: int(p == y)):
        h = {}
        for p in roots:
            z = sum(whole.g(full, p, y) * profile(p, y) for y in roots)
            h[p] = [profile(p, y) / z for y in roots]
            assert all(isinstance(value, Fraction) for value in h[p])

        # W[u,p] and Palm[u,p] use the same h[p] on every subgraph.
        w = {}
        palm = {}
        row = {}
        for u, graph in models.items():
            z2 = graph.z**2
            for p in roots:
                w[u, p] = Counter()
                palm[u, p] = Counter()
                for x, y in product(bits(u), repeat=2):
                    for k, mass in graph.W[tuple(sorted((x, y)))].items():
                        if not mass:
                            continue
                        assert k & ~u == 0
                        if x == p:
                            w[u, p][k] += mass * h[p][y] / z2
                        if k >> p & 1:
                            palm[u, p][k] += mass * h[p][x] * h[p][y] / z2
                row[u, p] = sum(graph.g(u, p, y) * h[p][y] for y in roots)
                assert row[u, p] == sum(w[u, p].values())
                assert row[u, p]**2 == sum(palm[u, p].values())
                if u == full:
                    assert row[u, p] == 1
                counts["row and Palm mass"] += 1

        deficit = {(p, t): 1 - row[full ^ t, p] for p in roots for t in masks}
        touch = {(p, t): sum(x for k, x in w[full, p].items() if k & t)
                 for p in roots for t in masks}
        assert all(0 <= deficit[key] <= touch[key] for key in deficit)

        # On the full graph independently build the two current support laws.
        currents = {p: Counter() for p in roots}
        for p, y in product(roots, repeat=2):
            law = whole.laws[whole.boundary((p, y))]
            for s, mass in law.items():
                currents[p][s] += mass * h[p][y] / whole.z

        for a, b in product(roots, repeat=2):
            # The spin formula supplies J and I in all depleted graphs.
            j = {}
            interaction = {}
            for u, graph in models.items():
                j[u] = 0
                if u >> a & 1 and u >> b & 1:
                    j[u] = sum(graph.jnum(a, x, b, y) * h[a][x] * h[b][y]
                               for x, y in product(bits(u), repeat=2)) / graph.z**2
                interaction[u] = row[u, a] * row[u, b] - j[u]
                assert 0 <= interaction[u] <= interaction[full]

            # Direct support counting on the connected and disconnected events.
            connected = Counter()
            separated = Counter()
            for s, x in currents[a].items():
                for t, y in currents[b].items():
                    if not x * y:
                        continue
                    k = whole.components[s | t][a]
                    l = whole.components[s | t][b]
                    if k == l:
                        connected[k] += x * y
                    else:
                        separated[k, l] += x * y
            assert sum(connected.values()) == interaction[full]
            assert sum(separated.values()) == j[full]
            joints = {(k, l): x * y for k, x in w[full, a].items()
                      for l, y in w[full ^ k, b].items() if x * y}
            assert dict(separated) == joints
            counts["disjoint exposure"] += 1

            remainder = {}
            for p in masks:
                hit = sum(x for k, x in connected.items() if k & p)
                bound = sum(x * deficit[b, k] for k, x in w[full, a].items()
                            if k & p)
                bound += sum(y * deficit[a, l] for l, y in w[full, b].items()
                             if l & p)
                bound += sum(x for (k, l), x in joints.items() if k & p and l & p)
                loss = interaction[full] - interaction[full ^ p]
                assert 0 <= loss <= hit <= bound
                counts["connected hit"] += 1
                remainder[p] = deficit[a, p] * deficit[b, p] + loss
                assert j[full ^ p] == (j[full] - deficit[a, p] - deficit[b, p]
                                      + remainder[p])
            for p in masks:
                assert all(0 <= remainder[t] <= remainder[p] for t in subsets(p))

            for c in roots:
                # Compute both orderings and both powers of the last row.
                three = sum(x * j[full ^ p] for p, x in w[full, c].items())
                marked = sum(x * j[full ^ p] for p, x in palm[full, c].items())
                assert three == sum(q * row[full ^ (k | l), c]
                                    for (k, l), q in joints.items())
                assert marked == sum(q * row[full ^ (k | l), c]**2
                                     for (k, l), q in joints.items())
                counts["triple exchanges"] += 1
                sa = sum(x * deficit[c, k]**2 for k, x in w[full, a].items())
                sb = sum(x * deficit[c, l]**2 for l, x in w[full, b].items())
                sab = sum(x * deficit[c, k | l]**2 for (k, l), x in joints.items())
                rw = sum(x * remainder[p] for p, x in w[full, c].items())
                rm = sum(x * remainder[p] for p, x in palm[full, c].items())
                assert rm + sa + sb == 2 * rw + sab
                counts["Palm remainder"] += 1
    return counts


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
    totals = Counter()
    for size, bonds in cases:
        totals.update(graph_tests(size, bonds))
    print("All exact finite checks passed.", dict(totals))
