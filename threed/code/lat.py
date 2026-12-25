"""Tori R^3/Lam with a Z2 twist w in Hom(L^2 Lam,Z2), up to the symmetries of the cube.
A presentation: time t, section Sig (2x2 HNF rows), shift x in Z^2/Sig, m=w(s1,s2), kap_j=w(u,s_j), u=(t,x)."""
import numpy as np, itertools
from functools import lru_cache
from fractions import Fraction as Fr
G=[]
for p in itertools.permutations(range(3)):
    for s in itertools.product((1,-1),repeat=3):
        if s[0]==1: G.append((p,s))
def hnf(M,W):
    """row HNF, upper triangular, positive diagonal, entries above pivots reduced. W antisymmetric mod 2, transformed along."""
    M=[list(r) for r in M]; W=[list(r) for r in W]; n=len(M)
    def add(i,j,q):   # row i += q row j
        M[i]=[a+q*b for a,b in zip(M[i],M[j])]
        if q%2:
            W[i]=[(a+b)%2 for a,b in zip(W[i],W[j])]
            for k in range(n): W[k][i]=(W[k][i]+W[k][j])%2
    def swap(i,j):
        M[i],M[j]=M[j],M[i]; W[i],W[j]=W[j],W[i]
        for k in range(n): W[k][i],W[k][j]=W[k][j],W[k][i]
    for c in range(n):
        while True:
            nz=[i for i in range(c,n) if M[i][c]!=0]; i0=min(nz,key=lambda i:abs(M[i][c])); swap(c,i0) if i0!=c else None
            if all(M[i][c]==0 for i in range(c+1,n)): break
            for i in range(c+1,n):
                if M[i][c]: add(i,c,-(M[i][c]//M[c][c]))
        if M[c][c]<0: M[c]=[-a for a in M[c]]
        for i in range(c):
            q=M[i][c]//M[c][c]
            if q: add(i,c,-q)
    return tuple(map(tuple,M)),(W[0][1],W[0][2],W[1][2])
def Wm(a,b,c): return ((0,a,b),(a,0,c),(b,c,0))
@lru_cache(None)
def canon(M,w):
    return min(hnf([[r[p[k]]*s[k] for k in range(3)] for r in M],Wm(*w)) for p,s in G)
def make(t,Sig,x,m,kap): return canon(((t,x[0],x[1]),(0,)+tuple(Sig[0]),(0,)+tuple(Sig[1])),(kap[0],kap[1],m))
@lru_cache(None)
def presentations(M):        # all (Sig, t) up to symmetry in which this lattice occurs
    o=set()
    for p,s in G:
        H,_=hnf([[r[p[k]]*s[k] for k in range(3)] for r in M],Wm(0,0,0)); o.add((sec(H[1][1:],H[2][1:]),H[0][0]))
    return o
@lru_cache(None)
def sec(a,b):                # canonical section under the square's symmetries
    r=[]
    for sw in(0,1):
        for s in(1,-1):
            A,B=[(v[0],s*v[1]) if not sw else (v[1],s*v[0]) for v in(a,b)]; r.append(hnf([A,B],((0,0),(0,0)))[0:1][0] if False else hnf2(A,B))
    return min(r)
def hnf2(A,B):
    A,B=list(A),list(B)
    while B[0]:
        q=A[0]//B[0]; A,B=B,[A[0]-q*B[0],A[1]-q*B[1]]
    if A[0]<0: A=[-A[0],-A[1]]
    B[1]=abs(B[1]); return ((A[0],A[1]%B[1]),(0,B[1]))
def shifts(Sig): (a,b),(_,d)=Sig; return [(i,j) for i in range(a) for j in range(d)]
def coords(Sig,x): (a,b),(_,d)=Sig; c1=Fr(x[0],a); return c1,(Fr(x[1])-c1*b)/d
def vol(M): return M[0][0]*M[1][1]*M[2][2]
if __name__=="__main__":
    S=set()
    for a,b,d in itertools.product((1,2,4),range(4),(1,2,4)):
        if b<d and (4*b//a if a else 0)*1>=0:
            # contains 4Z^2 ?
            if (4//a*b)%d==0: S.add(sec((a,b),(0,d)))
    print("sections containing 4Z^2:",len(S),sorted(S,key=lambda q:q[0][0]*q[1][1]))
    L={}
    for Sg in S:
        for t in(1,2,4):
            for x in shifts(Sg): L.setdefault(make(t,Sg,x,0,(0,0))[0],set()).add((Sg,t))
    by={}
    for M in L: by[vol(M)]=by.get(vol(M),0)+1
    print("lattices",len(L),"by volume",dict(sorted(by.items())))
