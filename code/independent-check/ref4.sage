import sys
sys.path.insert(0, sys.argv[1])
from ref1 import syt, a_seq, Dset
R.<x> = QQ[]
K = R.fraction_field()
def gf_tilde(m,k):
    if k==0: return K(1)
    return sum(x^sum(a_seq(w)[t-1] for t in Dset(w))/prod(1-x^a for a in a_seq(w)) for w in syt(m,k))
def top2(f, zeta_sign, N):
    """coefficients of (1 - x/zeta)^-N and ^-(N-1) in the partial fraction expansion at zeta=+-1"""
    z = zeta_sign
    g = f*(1-x/z)^N          # regular at z
    g = K(g)
    c0 = g(z)
    c1 = -z*derivative(g)(z)   # g = c0 + c1 (1-x/z) + ...
    return c0, c1
for m in (2,3,4,5):
    k=2; N=m*k
    f = gf_tilde(m,k)-gf_tilde(m,k-1)
    c0,c1 = top2(f,1,N)
    dm = [e for p,e in f.denominator().factor() if p==x+1][0]
    b0 = (f*(1+x)^(N-1))(-1)
    # C_n = c0*binom(n+N-1,N-1) + c1*binom(n+N-2,N-2) + (-1)^n b0 binom(n+N-2,N-2) + O(n^(N-3))
    # relative to c0 n^(N-1)/(N-1)!:  1 + [N(N-1)/2 + (N-1) c1/c0]/n + (-1)^n (N-1)(b0/c0)/n
    alpha = N*(N-1)/2 + (N-1)*c1/c0
    beta = (N-1)*b0/c0
    # c_{2,n} = n/2 - 1/4 + (-1)^n/4  => relative 1 - 1/(2n) + (-1)^n/(2n)
    print("m",m,"order at -1:",dm,"alpha",alpha,"beta",beta,"=> A ratio = 1 + (%s)/n + (%s)(-1)^n/n"%(alpha+1/2, beta-1/2))
