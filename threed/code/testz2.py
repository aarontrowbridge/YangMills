import sys; from eng import *; from base import load
J=sys.argv[1]; g=sys.argv[2]=='gauge'; b,w=load(J,g); E=Eng(g); E.load(b); z=lambda t,k:b[make(t,S22,(0,0),0,k)]; f=np.log(b[E.keys[E.B]])/8; K2=list(itertools.product((0,1),repeat=2)) if g else [(0,0)]
N=lambda t,e:sum((-1)**(e[0]*k[0]+e[1]*k[1])*z(t,k) for k in K2)/len(K2)*np.exp(-4*t*f); v0=np.sqrt(N(2,(0,0))); q=N(1,(0,1))/v0 if g else 0; oth=N(1,(0,0))/v0-1
D0=E.D(); r=run(E,verbose=int(sys.argv[3]) if len(sys.argv)>3 else 0)
print(f"J={J} {'gauge' if g else 'ising'}: flux {q:.3f} others {oth:.3f} D={D0:.3f} -> {'PASS' if r[0] else 'no'} after {r[1]} levels (D {r[2]:.3f})",flush=True)
