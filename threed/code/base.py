"""Read ist output -> dict class (M,w) -> value for the Z2 gauge theory (all twists), and lnZ of the plain Ising model. Checks consistency between presentations."""
import numpy as np, itertools
from lat import *
def ising(J):
    I={}
    for q in open(f'data/{J}.txt'):
        q=q.split(); a,b,d,t,x0,x1,nu,n1,n2=map(int,q[:9]); I[(a//2,b//2,d//2),t//2,(x0//2,x1//2),(nu,n1,n2)]=float(q[9])
    return I
def load(J,gauge=True):
    I=ising(J); keys={(k[0],k[1],k[2]) for k in I}; out={}; worst=0
    for (a,b,d),t,x in keys:
        Sg=((a,b),(0,d))
        l=np.array([I[(a,b,d),t,x,n] for n in itertools.product((0,1),repeat=3)]); 
        for k1,k2,m in (itertools.product((0,1),repeat=3) if gauge else [(0,0,0)]):
            # <n,w> = n_u w(s1,s2)+n_1 w(s2,u)+n_2 w(u,s1)
            if gauge: sg=np.array([(-1)**(n[0]*m+n[1]*k2+n[2]*k1) for n in itertools.product((0,1),repeat=3)]); z=.5*np.sum(sg*np.exp(l-l[0]))*np.exp(l[0])
            else: z=np.exp(l[0])
            c=make(t,Sg,x,m,(k1,k2))
            if c in out: worst=max(worst,abs(z-out[c])/out[(c[0],(0,0,0))] if (c[0],(0,0,0)) in out else 0)
            else: out[c]=z
    return out,worst
if __name__=="__main__":
    import sys
    o,w=load(sys.argv[1]); print(len({k[0] for k in o}),"lattices",len(o),"classes; worst relative mismatch between presentations",w)
