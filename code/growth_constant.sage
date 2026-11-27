# growth_constant.sage -- the analogue of Azam-Richmond's Theorem 3 for multichains.
#
# C^(m)_{k,n} = sum over lambda of length k and size n of the number of multichains
#               lambda >= mu^(1) >= ... >= mu^(m-1)   (m = 2: #[0, lambda]; m = 3: triples),
# i.e. the coefficient of x^n in Q^(m)_k(x, .., x, 1, .., 1).  With c_{k,n} the number of
# partitions of n of length k,
#     A^(m)_{k,n} = C^(m)_{k,n} / c_{k,n}  ~  G^(m)_k * n^((m-1)k),
#     G^(m)_k = k! (k-1)! / (mk-1)! * B^(m)_k,   B^(m)_k = lim (1-x)^(mk) Q^(m)_k(x,..,x,1,..,1).
#
#   B_chains(m, k)    B from Stanley's formula: sum over SYT T of (k^m) of prod_t 1/a_t(T), a_t
#                     the length of the first row of the entries <= t; by transfer over ideals
#   B_intervals(m, k) the Azam-Richmond form: (1/k!) * sum over SYT T' of ((k)^(m-1)) (the lower
#                     rows) of sum over weakly increasing s_1 <= .. <= s_{(m-1)k} <= k with
#                     s_i >= a_i(T') of prod 1/s_i, a_i(T') = #(first-row entries of T' that are <= i)
#   B_limit(m, k)     B from the actual rational function (stanley_dp.sage), as a limit
#   G(m, k)           the growth constant
# Load after multichains.sage and stanley_dp.sage.

import functools


def B_chains(m, k):
    W = {(1,) + (0,) * (m - 1): QQ(1)}
    for t in range(2, m * k + 1):
        W2 = {}
        for I, w in W.items():
            for i in range(m):
                J = list(I); J[i] += 1; J = tuple(J)
                if J[i] > k or (i > 0 and J[i] > J[i - 1]):
                    continue
                W2[J] = W2.get(J, 0) + w / J[0]
        W = W2
    return W[(k,) * m]


def B_intervals(m, k):
    tot = QQ(0)
    n = (m - 1) * k
    for T in StandardTableaux([k] * (m - 1)):
        first = set(T[0])
        r, c = [], 0
        for i in range(1, n + 1):
            c += i in first
            r.append(c)
        # sum over s_1 <= ... <= s_n <= k, s_i >= a_i(T'), of prod 1/s_i: transfer on the last value
        V = {s: QQ(1) / s for s in range(r[0], k + 1)}
        for i in range(1, n):
            V = {s: sum(v for s0, v in V.items() if s0 <= s) / s for s in range(r[i], k + 1)}
        tot += sum(V.values())
    return tot / factorial(k)


def B_limit(m, k):
    """lim (1-x)^(mk) tilde-Q^(m)_k(x,..,x,1,..,1) from the simply graded numerator."""
    R, X = sring(m, k)
    S = PolynomialRing(QQ, "x"); x = S.gen()
    phi = R.hom([x] * k + [S(1)] * (m - 1), S)
    num = phi(stanley_numerator_dp(m, k, "simple"))
    # denominator: prod over ideals (a, ..) of (1 - x^a); (1 - x^a)/(1 - x) -> a at x = 1
    mult = {}
    for a in ideals(m, k):
        mult[a[0]] = mult.get(a[0], 0) + 1
    e = sum(mult.values()) - m * k             # the numerator must vanish to this order at 1
    q, rem = num.quo_rem((1 - x) ** e)
    assert rem == 0 and q(1) != 0, "pole order at x = 1 is not mk"
    return q(1) / prod(QQ(a) ** c for a, c in mult.items())


def G(m, k):
    return factorial(k) * factorial(k - 1) / factorial(m * k - 1) * B_chains(m, k)
