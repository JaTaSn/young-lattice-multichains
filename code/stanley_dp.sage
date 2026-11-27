# stanley_dp.sage -- Stanley's sum over SYT of shape (k^m), computed by dynamic programming over
# the lattice of order ideals instead of tableau by tableau.
#
# The numerator of TG_k over the full denominator D = prod_I (1 - u_I) is
#     sum_T  prod_{t in Des T} u_{I_t(T)}  *  prod_{I not in chain(T)} (1 - u_I).
# A chain picks exactly one ideal of each size t = 1..mk, so the product splits by size, and the
# sum over T becomes a transfer over sizes with state (ideal I_t, row of the cell added last):
#     V[I', i'] = prod_{|J| = |I'|, J != I'} (1 - u_J) * sum_{(I, i) -> I'} [i' < i] u_I * V[I, i].
# That is (number of ideals) x m polynomial products in all, against (#SYT) x (#ideals - mk) for
# the direct sum in multichains.sage (m = 3, k = 4: about 100 against 462 x 22).
#
# grading = "multi":   one variable per cell, the ring of multichains.sage
# grading = "simple":  x1..xk for the top row, one variable for each lower row (y, z, ..), i.e.
#                      Azam-Richmond's grading x^lambda y^|mu| z^|nu|
# Load after multichains.sage.

import functools


@functools.cache
def sring(m, k):
    """ZZ[x1..xk, y, z, ..]: the simply graded ring, and the list X as in ring(m, k)."""
    names = [f"x{j+1}" for j in range(k)] + [NAMES[i] for i in range(1, m)]
    R = PolynomialRing(ZZ, names, order="degrevlex")
    g = R.gens()
    X = [[g[j] for j in range(k)]] + [[g[k + i - 1]] * k for i in range(1, m)]
    return R, X


def _ring(m, k, grading):
    return ring(m, k) if grading == "multi" else sring(m, k)


@functools.cache
def stanley_numerator_dp(m, k, grading="multi"):
    R, X = _ring(m, k, grading)
    ids = ideals(m, k)
    u = {a: mono(X, a) for a in ids}
    by_size = {}
    for a in ids:
        by_size.setdefault(sum(a), []).append(a)
    first = (1,) + (0,) * (m - 1)
    V = {(first, 0): R(1)}
    for t in range(2, m * k + 1):
        incoming = {}
        for (I, i), val in V.items():
            for i2 in range(m):
                J = list(I); J[i2] += 1; J = tuple(J)
                if J[i2] > k or (i2 > 0 and J[i2] > J[i2 - 1]):
                    continue
                incoming[J, i2] = incoming.get((J, i2), R(0)) + (u[I] * val if i2 < i else val)
        V = {}
        for (J, i2), val in incoming.items():
            V[J, i2] = val * prod((1 - u[a] for a in by_size[t] if a != J), R(1))
    return sum(V.values())


def denominator_g(m, k, grading="multi"):
    R, X = _ring(m, k, grading)
    return prod(1 - mono(X, a) for a in ideals(m, k))


def exact_numerator_dp(m, k, grading="multi"):
    """Numerator of G_k = TG_k - TG_{k-1} (top row of length exactly k) over D_k."""
    R, X = _ring(m, k, grading)
    Nk = stanley_numerator_dp(m, k, grading)
    if k == 1:
        return Nk - denominator_g(m, 1, grading)
    R1, X1 = _ring(m, k - 1, grading)
    if grading == "multi":
        phi = R1.hom([X[i][j] for i in range(m) for j in range(k - 1)], R)
    else:
        phi = R1.hom([X[0][j] for j in range(k - 1)] + [X[i][0] for i in range(1, m)], R)
    extra = prod(1 - mono(X, a) for a in ideals(m, k) if a[0] == k)
    return Nk - phi(stanley_numerator_dp(m, k - 1, grading)) * extra
