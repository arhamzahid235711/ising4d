"""Exact sign, orientation and factor tests for the endpoint derivative.

Run python3 -B Ising4D/checks/endpoint_derivative.py.

Use the quotient x -> x_1 + 2 x_2 + 4 x_3 + 8 x_4 modulo 17 of Z^4.
The eight signed generators are distinct and multiplication by 2 permutes
them transitively. Each undirected bond occurs once in the positive shifts.
The denominator of every spin average is the full partition function,
including repeated labels. Only the finite group identities are tested.
In particular Euclidean polynomial moments do not descend to this quotient.
"""
from collections import Counter
from fractions import Fraction

N = 17
MASK = (1 << N) - 1
SHIFTS = (1, 2, 4, 8)
DIRECTIONS = tuple((s * e) % N for s in (1, -1) for e in SHIFTS)
EDGES = len(SHIFTS) * N
SITES = range(N)


def spin_product(*vertices):
    result = 0
    for vertex in vertices:
        result ^= 1 << vertex
    return result


def disagreement(mask):
    return sum((mask ^ (((mask << j) & MASK) | (mask >> (N - j)))).bit_count()
               for j in SHIFTS)


def walsh(values):
    """Return all unnormalised spin products by the binary Walsh transform."""
    for shift in SITES:
        stride = 1 << shift
        for base in range(0, len(values), 2 * stride):
            for j in range(base, base + stride):
                a = values[j]
                b = values[j + stride]
                values[j], values[j + stride] = a + b, a - b
    return values


def convolution(left, right):
    return [sum(left[x] * right[(v - x) % N] for x in SITES) for v in SITES]


def check(p, q):
    # e^beta = p/q. Multiplying weights by (pq)^EDGES clears denominators.
    # The second array inserts the spin energy in the original weights.
    table = [p**(2 * (EDGES - m)) * q**(2 * m) for m in range(EDGES + 1)]
    raw = [disagreement(mask) for mask in range(1 << N)]
    f = walsh([table[m] for m in raw])
    df = walsh([(EDGES - 2*m) * table[m] for m in raw])
    z = f[0]
    row = [f[spin_product(0, v)] for v in SITES]
    chi_num = sum(row)
    deriv = [df[spin_product(0, v)] * z - row[v] * df[0] for v in SITES]
    dchi_num = sum(deriv)
    assert z > 0 and dchi_num > 0
    assert all(row[v] == row[-v % N] for v in SITES)

    # The endpoint-pair representation of the disconnection mass is the
    # four-spin formula for J. It differs from the differentiated two-spin
    # formula above, which uses only one insertion of the total spin energy.
    separated = Counter()
    unrestricted = Counter()
    disconnection = {}
    two = convolution(row, row)
    three = convolution(two, row)
    for e in DIRECTIONS:
        joint = Counter()
        base = Counter()
        for x in SITES:
            for y in SITES:
                product = row[x] * f[spin_product(e, y)]
                twice_j = (product - row[e] * f[spin_product(x, y)]
                           - row[y] * f[spin_product(e, x)]
                           + z * f[spin_product(0, x, e, y)])
                assert not (twice_j % 2) and 0 <= twice_j <= 2 * product
                joint[(x - y) % N] += twice_j // 2
                base[(x - y) % N] += product
        assert sum(base.values()) == chi_num**2
        assert all(base[v] == two[(v + e) % N] for v in SITES)
        assert sum(row[v] * base[v] for v in SITES) == three[e]
        disconnection[e] = sum(joint.values())
        separated.update(joint)
        unrestricted.update(base)

    assert len(set(disconnection.values())) == 1
    # Sign at displacement v, not just the sum. Fold the eight directions.
    assert all(separated[v] == deriv[v] for v in SITES)
    assert dchi_num == 8 * disconnection[1]
    chi = Fraction(chi_num, z)
    dchi = Fraction(dchi_num, z**2)
    probability = Fraction(disconnection[1], chi_num**2)
    assert dchi == 8 * probability * chi**2
    mu = [Fraction(separated[v], dchi_num) for v in SITES]
    rho = [Fraction(unrestricted[v], 8 * chi_num**2) for v in SITES]
    nu = [mu[v] - rho[v] for v in SITES]
    assert sum(mu) == sum(rho) == 1 and sum(nu) == 0
    assert all(mu[v] == mu[-v % N] and rho[v] == rho[-v % N] for v in SITES)
    # Differentiate the spin bubble directly and compare both endpoint terms.
    dbeta = Fraction(2 * sum(row[v] * deriv[v] for v in SITES), z**3)
    main = 2 * chi * sum(Fraction(row[v], z) * rho[v] for v in SITES)
    correction = 2 * chi * sum(Fraction(row[v], z) * nu[v] for v in SITES)
    assert main == 2 * Fraction(sum(three[e] for e in DIRECTIONS), 8 * z**3) / chi
    assert dbeta * chi / dchi == main + correction
    # Detect accidental omission of the signed term away from beta=0.
    if p != q:
        assert correction != 0
    return Counter({"spin configurations": 1 << N, "ordered terminal pairs": 8*N*N,
                    "directional convolutions": 8, "displacement derivatives": N,
                    "susceptibility derivatives": 1, "bubble derivatives": 1})


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled.")
    assert set(DIRECTIONS) == {pow(2, i, N) for i in range(8)}
    totals = Counter()
    for numerator, denominator in ((1, 1), (8, 7), (3, 2)):
        totals.update(check(numerator, denominator))
    print("All exact quotient identities passed.", dict(totals))
