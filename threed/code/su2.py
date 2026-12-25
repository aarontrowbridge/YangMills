"""SU(2) on tilted tori: integrate the simulated plaquettes to ln Z[class], report weights, run the combined test.  usage: su2.py s files..."""
import sys; from eng import *; from scipy.interpolate import CubicSpline
s=int(sys.argv[1]); d={}
for f in sys.argv[2:]:
    for q in open(f):
        q=q.split()
        if len(q)!=12: continue
        t,x0,x1,a,b,dd=[int(v)//s for v in q[:6]]; k=canon(((t,x0,x1),(0,a,b),(0,0,dd)),tuple(map(int,q[6:9]))); d.setdefault(k,{}).setdefault(float(q[9]),[]).append((float(q[10]),float(q[11])))
from base import load as zl
cls=set(zl('0.338659',True)[0]); miss=[k for k in cls if k not in d]; bs=sorted(set.intersection(*[set(v) for v in d.values()])); 
if miss: sys.exit(f"missing {len(miss)} classes")
print("common beta",bs)
T={}
for k in cls:
    y=[];e=[]
    for b in bs: v=d[k][b]; w=[1/q[1]**2 for q in v]; y.append(sum(q[0]*u for q,u in zip(v,w))/sum(w)); e.append(sum(w)**-.5)
    B=np.r_[0,bs]; I=CubicSpline(B,np.r_[0,y]).antiderivative()(B); W=np.array([CubicSpline(B,np.eye(len(B))[j]).antiderivative()(B) for j in range(1,len(B))]); T[k]=(I,np.sqrt((W**2).T@np.array(e)**2))
K2=list(itertools.product((0,1),repeat=2)); E=Eng(True); rng=np.random.default_rng(1); bmin=float(__import__('os').environ.get('BMIN',2.))
for n,b in enumerate(np.r_[0,bs]):
    if b<bmin: continue
    L={k:T[k][0][n] for k in cls}; er={k:T[k][1][n] for k in cls}; kB=make(2,S22,(0,0),0,(0,0)); f=L[kB]/8; Z={k:np.exp(L[k]-f*vol(k[0])) for k in cls}
    N=lambda t,e:sum((-1)**(e[0]*k[0]+e[1]*k[1])*Z[make(t,S22,(0,0),0,k)] for k in K2)/4
    v=np.sqrt(N(2,(0,0))); kA=make(1,S22,(0,0),0,(0,0)); D=2*L[kA]-L[kB]; out=[]
    for w in(1.,2.,3.,4.):
        E.load(Z,{k:w*er[k] for k in cls})
        try: r=run(E); out.append(f"{w:.0f}sigma:{'PASS' if r[0] else 'no'}")
        except Infeasible: out.append(f"{w:.0f}sigma:inconsistent")
    print(f"beta={b:.2f} side g^2 S={8*s/b:.2f} | time S/2: flux {N(1,(0,1))/v:.3f} diag {N(1,(1,1))/v:.3f} others {N(1,(0,0))/v-1:+.3f} | D={D:.3f}({np.hypot(2*er[kA],er[kB]):.3f}) max err {max(er.values()):.4f} | "+" ".join(out),flush=True)
