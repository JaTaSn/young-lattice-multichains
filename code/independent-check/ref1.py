# Independent referee checks. Pure Python.
from fractions import Fraction as F
from math import factorial, comb
from itertools import product
from collections import defaultdict
import sys

def syt(m,k):
    """all SYT of m rows x k cols, as list w[0..mk-1] of cells (i,j) 1-based, in order of entry"""
    out=[]
    rows=[0]*m  # filled length of each row
    w=[]
    def rec():
        if len(w)==m*k: out.append(tuple(w)); return
        for i in range(m):
            if rows[i]<k and (i==0 or rows[i-1]>rows[i]):
                rows[i]+=1; w.append((i+1,rows[i])); rec(); w.pop(); rows[i]-=1
    rec(); return out

def a_seq(w):
    a=[];c=0
    for (i,j) in w:
        if i==1: c+=1
        a.append(c)
    return a
def Dset(w):
    return [t+1 for t in range(len(w)-1) if w[t+1][0]<w[t][0]]

def B_a(m,k):
    s=F(0)
    for w in syt(m,k):
        p=F(1)
        for a in a_seq(w): p/=a
        s+=p
    return s

def S_of(r,k):
    """weakly increasing sequences s with a_i(T')<=s_i<=k"""
    n=len(r); out=[]
    def rec(i,prev,cur):
        if i==n: out.append(tuple(cur)); return
        for v in range(max(prev,r[i]),k+1):
            cur.append(v); rec(i+1,v,cur); cur.pop()
    rec(0,1,[]); return out

def B_b(m,k):
    tot=F(0)
    if m==2:
        tabs=[tuple((1,j) for j in range(1,k+1))]
    else: tabs=syt(m-1,k)
    for w in tabs:
        r=a_seq(w)
        # weighted sum via DP rather than listing: f[i][v]
        dp={v:F(1,v) for v in range(r[0],k+1)}
        for i in range(1,len(r)):
            nd={}
            acc=F(0)
            for v in range(1,k+1):
                acc+=dp.get(v,0)
                if v>=r[i]: nd[v]=acc/v
            dp=nd
        tot+=sum(dp.values())
    return tot/factorial(k)

def G(m,k,B): return F(factorial(k)*factorial(k-1),factorial(m*k-1))*B

if __name__=="__main__":
    for m in (2,3,4):
        for k in (1,2,3,4):
            Ba=B_a(m,k); Bb=B_b(m,k)
            print(m,k,"nSYT",len(syt(m,k)),"B_a",Ba,"B_b",Bb,"equal",Ba==Bb,"G",G(m,k,Ba))
    print("closed form k=2:")
    for m in range(2,11):
        print(m,B_a(m,2)==F(comb(2*m,m),4**m), G(m,2,B_a(m,2))==F(2*comb(2*m,m),4**m*factorial(2*m-1)))
    print("G_1:",[G(m,1,B_a(m,1))==F(1,factorial(m-1)) for m in range(2,8)])
    # AR G_k from their definition (interval I_k)
    def Gar(k):
        tot=F(0)
        def rec(i,prev,p):
            nonlocal tot
            if i>k: tot+=p; return
            for v in range(k+1-i,min(prev,k)+1):
                rec(i+1,v,p/v)
        rec(1,k,F(1))
        return F(factorial(k-1),factorial(2*k-1))*tot
    print("AR G_k k=1..7:",[Gar(k) for k in range(1,8)])
    print("mine m=2 k=1..6:",[G(2,k,B_a(2,k)) for k in range(1,7)])
