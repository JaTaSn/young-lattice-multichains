import sys
sys.path.insert(0, sys.argv[1])
from ref1 import syt, a_seq, Dset
from ref2 import C_brute
R.<x> = QQ[]
K = R.fraction_field()
def gf_tilde(m,k):
    if k==0: return K(1)
    return sum(x^sum(a_seq(w)[t-1] for t in Dset(w))/prod(1-x^a for a in a_seq(w)) for w in syt(m,k))
def gfC(m,k): return gf_tilde(m,k)-gf_tilde(m,k-1)
def cgf(k): return x^k/prod(1-x^i for i in range(1,k+1))

Ft = gf_tilde(3,2); Fc = gfC(3,2)
print("tilde:", Ft.numerator().factor(), "/", Ft.denominator().factor())
print("C    :", Fc.numerator().factor(), "/", Fc.denominator().factor())
claimT = (1+2*x+4*x^2+2*x^3+x^4)/((1-x)^6*(1+x)^5)
claimC = x^2*(6+8*x+x^2-6*x^3-2*x^4+2*x^5+x^6)/((1-x)^6*(1+x)^5)
print("claimed tilde ok:", Ft==claimT, " claimed C ok:", Fc==claimC)
P.<t> = PowerSeriesRing(QQ, default_prec=1002)
ser = claimC.numerator()(t)/claimC.denominator()(t)
co = ser.list()
print("brute vs series n<=20:", all(co[n]==C_brute(3,2,n) for n in range(21)))
for n in (10,100,1000):
    A = co[n]/(n//2)
    print(n, (A/(n^4/192)).n(digits=6))
# second-order behaviour: n*(ratio-1) for even and odd n
for n in (999,1000,1001):
    A = co[n]/(n//2); print("n*(ratio-1)",n, (n*(A/(n^4/192)-1)).n(digits=6))

# pole orders for general (m,k)
def pole_orders(f):
    return sorted([(str(p),e) for p,e in f.denominator().factor()])
for (m,k) in [(2,2),(3,2),(4,2),(2,3),(3,3),(4,3),(2,4),(3,4)]:
    print((m,k),"mk=",m*k,"denominator of C gf:",pole_orders(gfC(m,k)))
# n*(ratio-1) for k=3
from ref1 import B_a, G
for (m,k) in [(2,3),(3,3),(2,4),(3,4),(4,3)]:
    f = gfC(m,k); N=2003
    P.<t> = PowerSeriesRing(QQ, default_prec=N+1)
    cs = (f.numerator()(t)/f.denominator()(t)).list()
    g = cgf(k); cc = (g.numerator()(t)/g.denominator()(t)).list()
    Gc = QQ(str(G(m,k,B_a(m,k))))
    out=[]
    for n in (10,100,500,1000,2000,2001,2002,2003):
        A = cs[n]/cc[n]; r = A/(Gc*n^((m-1)*k))
        out.append((n, r.n(digits=6), (n*(r-1)).n(digits=6)))
    print((m,k), out)
