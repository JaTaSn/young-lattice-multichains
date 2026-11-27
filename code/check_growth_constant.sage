# check_growth_constant.sage -- run from code/:  sage check_growth_constant.sage
load("multichains.sage")
load("stanley_dp.sage")
load("growth_constant.sage")
import time

AR = [1, 1/8, 49/6480, 1597/5806080, 104797/15552000000, 30867157/258660864000000,
      8883026474947/5538476941949952000000]      # Azam-Richmond, Table 1
print("== m = 2: G_k against Azam-Richmond's Table 1")
print([G(2, k) == AR[k - 1] for k in range(1, 8)])

print("\n== the three forms of B agree (chains over ideals | Azam-Richmond-type sum over intervals | limit of the rational function)")
for m, kmax_int, kmax_lim in [(2, 6, 5), (3, 5, 4), (4, 3, 2)]:
    for k in range(1, 7):
        b = B_chains(m, k)
        bi = B_intervals(m, k) == b if k <= kmax_int else "not run"
        bl = B_limit(m, k) == b if k <= kmax_lim else "not run"
        print(f"m={m} k={k}: B = {b};  intervals: {bi};  limit: {bl}", flush=True)

print("\n== growth constants G^(m)_k:  A^(m)_{k,n} ~ G * n^((m-1)k)")
for m in (2, 3, 4):
    for k in range(1, 8):
        g = G(m, k)
        print(f"m={m} k={k}: G = {g}  ~ {float(g):.6e}")

print("\n== m = 3: convergence, exact coefficients of Q^(3)_k(x,..,x,1,1) against G n^(2k)")
for k in (1, 2, 3):
    R, X = sring(3, k)
    N = 4000
    P = PowerSeriesRing(QQ, "x", default_prec=N + 1); x = P.gen()
    S = PolynomialRing(QQ, "x")
    phi = R.hom([S.gen()] * k + [S(1)] * 2, S)
    num, den = phi(exact_numerator_dp(3, k, "simple")), phi(denominator_g(3, k, "simple"))
    g = gcd(num, den); num, den = num // g, den // g
    C = (P(num) / P(den)).list()
    c = (x ** k / prod(1 - x ** i for i in range(1, k + 1))).list()   # partitions of length exactly k
    g3 = G(3, k)
    for n in (100, 1000, 4000):
        print(f"k={k} n={n}: A/(G n^(2k)) = {float(C[n] / c[n] / (g3 * n ** (2 * k))):.5f}")

print("\n== k = 2, any m: is B^(m)_2 = binomial(2m, m) / 4^m ?")
print([B_chains(m, 2) == binomial(2 * m, m) / 4 ** m for m in range(1, 13)])
print("== k = 1, any m: G^(m)_1 = 1/(m-1)! ?", [G(m, 1) == 1 / factorial(m - 1) for m in range(1, 9)])
