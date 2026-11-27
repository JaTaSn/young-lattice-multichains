# multichains.sage -- generating functions for multichains in Young's lattice.
#
# A multichain  nu <= mu <= lambda  (lambda of length at most k) is the same thing as a
# plane partition with at most 3 rows and at most k columns: row 0 is lambda, row 1 is mu,
# row 2 is nu.  Everything here is written for m rows, so m = 2 reproduces the pairs
# mu <= lambda of the EJC paper (sources/jts-forskning/) and m = 3 is the triple case.
#
# Variables: X[i][j] marks the entry in row i (0 = top = lambda), column j (0-based).
# For m = 3 they are printed x1..xk, y1..yk, z1..zk  (lambda, mu, nu), as in the paper's
# x for lambda and y for mu.
#
#   brute(m, k, N)        truncated multigraded GF, by enumeration (the check)
#   ideals(m, k)          the nonempty order ideals of [m] x [k] = the extremal rays
#   denominator(m, k)     prod over those of (1 - X^I)
#   stanley(m, k)         the exact GF  TG_k  of all plane partitions in an m x k box,
#                         from Stanley's fundamental lemma on P-partitions: one term per
#                         standard Young tableau of rectangular shape (k^m)
#   exact_k(m, k)         G_k = TG_k - TG_{k-1}: top row of length exactly k (the paper's Q_k)
#
# Load with  load("multichains.sage")  from this directory.

import itertools
import functools

NAMES = "xyzwuvst"


@functools.cache
def ring(m, k):
    names = [f"{NAMES[i]}{j+1}" for i in range(m) for j in range(k)]
    R = PolynomialRing(ZZ, names, order="degrevlex")
    g = R.gens()
    X = [[g[i * k + j] for j in range(k)] for i in range(m)]
    return R, X


def mono(X, shape):
    """Monomial of the order ideal with row lengths `shape` (a partition, top row first)."""
    return prod(X[i][j] for i in range(len(shape)) for j in range(shape[i]))


def sub_partitions(lam):
    """All mu <= lam (as tuples of the same length, padded with zeros)."""
    out = []

    def rec(prefix, i, cap):
        if i == len(lam):
            out.append(tuple(prefix))
            return
        for v in range(min(lam[i], cap), -1, -1):
            rec(prefix + [v], i + 1, v)

    rec([], 0, Infinity)
    return out


def brute(m, k, N, exact_top=False):
    """Multigraded GF of plane partitions with m rows, at most k columns and size <= N.

    exact_top=True keeps only those whose top row has length exactly k."""
    R, X = ring(m, k)
    total = R(0)

    def rows(prev, depth, budget):
        # yield lists of rows below `prev` (each a tuple of length k) with total size <= budget
        if depth == m:
            yield []
            return
        for r in sub_partitions(prev):
            s = sum(r)
            if s <= budget:
                for rest in rows(r, depth + 1, budget - s):
                    yield [r] + rest

    for n in range(N + 1):
        for lam in Partitions(n, max_length=k):
            top = tuple(list(lam) + [0] * (k - len(lam)))
            if exact_top and top[k - 1] == 0:
                continue
            for below in rows(top, 1, N - n):
                pp = [top] + below
                total += prod(X[i][j] ** pp[i][j] for i in range(m) for j in range(k))
    return total


def ideals(m, k):
    """Nonempty order ideals of [m] x [k], as row-length vectors k >= a_1 >= ... >= a_m >= 0."""
    out = []
    for a in itertools.product(range(k + 1), repeat=m):
        if all(a[i] >= a[i + 1] for i in range(m - 1)) and a[0] >= 1:
            out.append(a)
    return out


def denominator(m, k):
    R, X = ring(m, k)
    return prod(1 - mono(X, a) for a in ideals(m, k))


def syt_chains(m, k):
    """For each SYT of shape (k^m): the chain of ideals (row-length vectors) and descent set.

    Linear extension = fill the cells in the order 1..mk given by the tableau.  Natural
    labelling: row-major, omega(i, j) = i*k + j.  Position t is a descent iff the cell
    filled at time t+1 has smaller label than the one at time t, i.e. lies in an earlier row."""
    out = []
    for T in StandardTableaux([k] * m):
        where = {}
        for i, row in enumerate(T):
            for j, v in enumerate(row):
                where[v] = (i, j)
        shape = [0] * m
        chain, des = [], []
        for t in range(1, m * k + 1):
            i, j = where[t]
            shape[i] += 1
            chain.append(tuple(shape))
            if t < m * k and where[t + 1][0] < i:
                des.append(t - 1)  # 0-based index into chain
        out.append((chain, des))
    return out


@functools.cache
def stanley_numerator(m, k):
    """Numerator of TG_k over denominator(m, k), from Stanley's fundamental lemma."""
    R, X = ring(m, k)
    ids = ideals(m, k)
    fac = {a: 1 - mono(X, a) for a in ids}
    num = R(0)
    for chain, des in syt_chains(m, k):
        inchain = set(chain)
        term = prod(mono(X, chain[t]) for t in des)
        term *= prod(fac[a] for a in ids if a not in inchain)
        num += term
    return num


def stanley(m, k):
    """TG_k as an element of the fraction field (numerator over the full denominator)."""
    R, X = ring(m, k)
    return R.fraction_field()(stanley_numerator(m, k)) / denominator(m, k)


def stanley_terms(m, k):
    """TG_k as the unreduced sum over SYT (each term over its own chain of 1 - X^I)."""
    R, X = ring(m, k)
    F = R.fraction_field()
    tot = F(0)
    for chain, des in syt_chains(m, k):
        tot += F(prod(mono(X, chain[t]) for t in des)) / prod(1 - mono(X, a) for a in chain)
    return tot


def embed(f, m, k_from, k_to):
    """Map a polynomial/rational function in ring(m, k_from) into ring(m, k_to), same names."""
    R1, X1 = ring(m, k_from)
    R2, X2 = ring(m, k_to)
    F2 = R2.fraction_field()
    if k_from == 0:
        return F2(f)
    phi = R1.hom([X2[i][j] for i in range(m) for j in range(k_from)], R2)
    f = R1.fraction_field()(f)
    return F2(phi(f.numerator())) / F2(phi(f.denominator()))


def exact_k(m, k):
    """G_k: plane partitions whose top row has length exactly k (= the paper's Q_k for m=2)."""
    if k == 0:
        return 1
    return stanley(m, k) - embed(stanley(m, k - 1), m, k - 1, k) if k > 1 else stanley(m, 1) - 1


def truncate(f, d):
    """Keep the terms of total degree <= d of a polynomial."""
    return sum((c * mon for c, mon in zip(f.coefficients(), f.monomials()) if mon.degree() <= d),
               f.parent()(0))


def series(F, d):
    """Expand a rational function with denominator a product of (1 - monomial) factors up to
    total degree d (exact, by truncated geometric series)."""
    R = F.numerator().parent()
    num, den = F.numerator(), F.denominator()
    # factor the denominator; every factor must be +-(1 - monomial)
    inv = R(1)
    unit = 1
    for fac, e in den.factor():
        if fac.constant_coefficient() == -1:
            fac, sgn = -fac, -1
        else:
            sgn = 1
        unit *= sgn ** e
        mon = 1 - fac
        assert mon.is_monomial(), fac
        geo = sum(mon ** i for i in range(d // mon.degree() + 1))
        for _ in range(e):
            inv = truncate(inv * geo, d)
    unit *= den.factor().unit()
    return truncate(num * inv, d) * unit
