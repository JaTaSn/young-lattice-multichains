# Brute force multichain counts vs the generating function (eq-gf, eq-diff); example section.
import sys
sys.path.insert(0, sys.argv[1]) if len(sys.argv)>1 else None
from ref1 import *
from collections import Counter

def parts_exact(n,k):
    """partitions of n with exactly k parts"""
    out=[]
    def rec(rem,i,prev,cur):
        if i==k:
            if rem==0: out.append(tuple(cur))
            return
        for v in range(min(prev,rem-(k-i-1)),0,-1):
            cur.append(v); rec(rem-v,i+1,v,cur); cur.pop()
    rec(n,0,n,[]); return out

def below(lam):
    """all partitions mu (padded to len(lam)) contained in lam"""
    k=len(lam); out=[]
    def rec(i,prev,cur):
        if i==k: out.append(tuple(cur)); return
        for v in range(min(prev,lam[i])+1):
            cur.append(v); rec(i+1,v,cur); cur.pop()
    rec(0,lam[0],[]); return out

from functools import lru_cache
@lru_cache(None)
def nchains(lam,j):
    """number of multichains lam >= mu^1 >= ... >= mu^j (naive recursion from the definition)"""
    if j==0: return 1
    return sum(nchains(mu,j-1) for mu in below(lam))

def C_brute(m,k,n):
    return sum(nchains(l,m-1) for l in parts_exact(n,k))

def series_gf(m,k,N):
    """coefficients 0..N of sum_T x^{e(T)}/prod(1-x^{a_t}) from my own SYT enumeration"""
    if k==0: return [1]+[0]*N
    groups=Counter()
    for w in syt(m,k):
        a=a_seq(w); e=sum(a[t-1] for t in Dset(w))
        groups[(e,tuple(sorted(Counter(a).items())))]+=1
    tot=[0]*(N+1)
    for (e,mult),cnt in groups.items():
        s=[0]*(N+1)
        if e<=N: s[e]=cnt
        for a,mu in mult:
            for _ in range(mu):
                for i in range(a,N+1): s[i]+=s[i-a]
        for i in range(N+1): tot[i]+=s[i]
    return tot

def C_gf(m,k,N):
    A=series_gf(m,k,N); Bm=series_gf(m,k-1,N)
    return [x-y for x,y in zip(A,Bm)]

if __name__=="__main__":
    lim={(2,1):30,(2,2):24,(2,3):20,(2,4):18,(3,1):30,(3,2):20,(3,3):15,(3,4):13,(4,1):25,(4,2):16,(4,3):12,(4,4):10}
    for (m,k),N in sorted(lim.items()):
        g=C_gf(m,k,N)
        b=[C_brute(m,k,n) for n in range(N+1)]
        print(m,k,"n<=",N,"brute==gf:",g==b, b[:8])
    # example
    print("triples below (3,1):",nchains((3,1),2),"below (2,2):",nchains((2,2),2),"C^(3)_{2,4}:",C_brute(3,2,4))
    print("c_{2,n} == floor(n/2):",all(len(parts_exact(n,2))==n//2 for n in range(0,30)))
    print("table of tableaux (3 rows, 2 cols):")
    for w in syt(3,2):
        T=[[0,0] for _ in range(3)]
        for t,(i,j) in enumerate(w): T[i-1][j-1]=t+1
        a=a_seq(w)
        wt=F(1)
        for x in a: wt/=x
        # T' and s
        first=[t+1 for t,(i,j) in enumerate(w) if i==1]
        oth=[t+1 for t,(i,j) in enumerate(w) if i>1]
        rk={e:i+1 for i,e in enumerate(oth)}
        Tp=[[rk[x] for x in row] for row in T[1:]]
        s=[sum(1 for tau in first if tau<e) for e in oth]
        r=[sum(1 for x in Tp[0] if x<=i) for i in range(1,5)]
        print(T,"a",a,"D",Dset(w),"wt",wt,"T'",Tp,"s",s,"r(T')",r, "S(T')",S_of(r,2))
