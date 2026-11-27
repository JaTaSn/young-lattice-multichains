# example_growth_constant.sage -- the worked example of the paper (Section 4):
# m = 3 (triples nu <= mu <= lambda), k = 2.  Run from code/:  sage example_growth_constant.sage
load("multichains.sage")
load("stanley_dp.sage")
load("growth_constant.sage")
m, k = 3, 2

print("== (a) the tableaux T of shape (2,2,2): first-row lengths a_t, descents, weight")
tot = 0
for T in StandardTableaux([k] * m):
    pos = {v: i for i, row in enumerate(T) for v in row}
    a, c = [], 0
    for t in range(1, m * k + 1):
        c += pos[t] == 0
        a.append(c)
    des = [t for t in range(1, m * k) if pos[t + 1] < pos[t]]
    w = prod(QQ(1) / v for v in a)
    tot += w
    # the pair (T', s) of form (b)
    lower = [t for t in range(1, m * k + 1) if pos[t] > 0]
    rank = {t: i + 1 for i, t in enumerate(lower)}
    Tp = [[rank[v] for v in row] for row in T[1:]]
    s = [a[t - 1] for t in lower]
    print(f"T = {[list(r) for r in T]}  a = {a}  Des = {des}  x-exponent of numerator = {sum(a[t-1] for t in des)}  "
          f"weight = {w}   T' = {Tp}  s = {s}")
print("sum of weights B =", tot)

print("\n== (b) the tableaux T' of shape (2,2): r(T'), admissible s, weights")
totb = 0
for Tp in StandardTableaux([k] * (m - 1)):
    first = set(Tp[0]); n = (m - 1) * k
    r, c = [], 0
    for i in range(1, n + 1):
        c += i in first; r.append(c)
    line = []
    sub = 0
    for s in cartesian_product([range(1, k + 1)] * n):
        if all(s[i] <= s[i + 1] for i in range(n - 1)) and all(s[i] >= r[i] for i in range(n)):
            w = prod(QQ(1) / v for v in s); sub += w
            line.append(f"{tuple(int(v) for v in s)}: {w}")
    totb += sub
    print(f"T' = {[list(x) for x in Tp]}  r = {r}  s: {'; '.join(line)}   subtotal {sub}")
print(f"sum = {totb};  B = sum / k! = {totb / factorial(k)}")
print("G =", G(m, k))

print("\n== the generating function sum_n C_{2,n} x^n = Q^(3)_2(x, x, 1, 1)")
R, X = sring(m, k)
S = PolynomialRing(QQ, "x"); x = S.gen()
phi = R.hom([x] * k + [S(1)] * (m - 1), S)
F = phi(exact_numerator_dp(m, k, "simple")) / phi(denominator_g(m, k, "simple"))
print("reduced:", F.numerator().factor(), " / ", F.denominator().factor())
Ft = phi(stanley_numerator_dp(m, k, "simple")) / phi(denominator_g(m, k, "simple"))
print("tilde (length <= 2):", Ft.numerator().factor(), " / ", Ft.denominator().factor())

print("\n== A_{2,n}: exact")
N = 1000
P = PowerSeriesRing(QQ, "x", default_prec=N + 1)
C = (P(F.numerator()) / P(F.denominator())).list()
xx = P.gen()
c = (xx ** 2 / ((1 - xx) * (1 - xx ** 2))).list()
g = G(m, k)
for n in (2, 3, 4, 5, 6, 10, 20, 100, 1000):
    A = C[n] / c[n]
    print(f"n={n}: C = {C[n]}, c = {c[n]}, A = {A} ~ {float(A):.3f}, G n^4 = {float(g * n**4):.3f}, ratio = {float(A / (g * n**4)):.4f}")

print("\n== by hand, n = 4: the triples below each lambda of length 2")
def below(lam):
    return [mu for mu in Partitions(outer=list(lam))]
for lam in [(3, 1), (2, 2)]:
    cnt = sum(len(below(mu)) for mu in below(lam))
    print(lam, "sub-partitions mu:", [(list(mu), len(below(mu))) for mu in below(lam)], "pairs nu <= mu:", cnt)
