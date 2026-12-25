"""Box test T4: all tilted tori between 4Z^3-type sections at once, flux sectors and momentum sectors together. Interval propagation, every interval contains the truth.
state: Z[class]=[lo,hi], Lam[Sig]=[lo,hi] largest eigenvalue per unit time (sector m=0, trivial character)."""
import numpy as np, itertools, sys, time
from lat import *
import highspy
SECS=sorted({sec((a,b),(0,d)) for a,b,d in itertools.product((1,2,4),range(4),(1,2,4)) if b<d and (4//a*b)%d==0},key=lambda q:q[0][0]*q[1][1])
S22=((2,0),(0,2)); S44=((4,0),(0,4)); INF=1e4
class Sys:                      # one (Sig,m): for each t the classes and the matrix N=A z
    def __init__(s,Sig,m,tw,cid):
        s.Sig,s.m=Sig,m; X=shifts(Sig); Kp=list(itertools.product((0,1),repeat=2)) if tw else [(0,0)]; g=[(x,k) for x in X for k in Kp]; n=len(g)
        (a,b),(_,d)=Sig; F=[]; seen={}
        P=set()                 # characters of Z^2/Sig given by p in Z^2: phase 2 pi (p+m e~/2).x~
        for p in itertools.product(range(a*d*2),repeat=2):
            v=tuple(sum(c*q for c,q in zip(coords(Sig,x),p))%1 for x in((1,0),(0,1)))
            if v not in seen: seen[v]=p
            if len(seen)==a*d: break
        chars=[]
        for e in(itertools.product((0,1),repeat=2) if tw else [(0,0)]):
            for p in seen.values():
                r=[]
                for x,k in g:
                    c=coords(Sig,x); ph=float((p[0]+Fr(m*e[1],2))*c[0]+(p[1]+Fr(m*e[0],2))*c[1]); r.append((-1)**(e[0]*k[0]+e[1]*k[1])*np.exp(-2j*np.pi*ph))
                chars.append((e,p,np.array(r)/n))
        s.t={}
        for t in(1,2,4):
            cl=[cid(make(t,Sig,x,m,k)) for x,k in g]; u=sorted(set(cl)); A=np.zeros((len(chars),len(u)),complex)
            for j,c in enumerate(cl): A[:,u.index(c)]+=[ch[2][j] for ch in chars]
            assert abs(A.imag).max()<1e-12,(Sig,m,t); s.t[t]=(np.array(u),A.real)
        # sectors that are identical for all t
        full=np.hstack([s.t[t][1] for t in(1,2,4)]); _,ix=np.unique(np.round(full,9),axis=0,return_index=True); ix=sorted(ix); s.vac=None
        s.ch=[chars[i][:2] for i in ix]; s.t={t:(u,A[ix]) for t,(u,A) in s.t.items()}
        if m==0: s.vac=[i for i,c in enumerate(s.ch) if c[0]==(0,0) and all(q%1==0 for q in c[1]) and np.allclose(s.t[1][1][i],np.abs(s.t[1][1][i]))][0]
        s.N={t:[np.zeros(len(ix)),np.full(len(ix),INF)] for t in(1,2,4)}
def rP(P): return (P-np.sqrt(max(2*P-1,0)))/(1-P) if P<1 else 0.
class LPs:                      # exact range of all rows of B z under lo<=B z<=hi, z free (bounds on z are rows too)
    def __init__(s): s.n=0
    def run(s,A,zlo,zhi,Nlo,Nhi,eps=1e-10):
        n=A.shape[1]; h=highspy.Highs(); h.setOptionValue('output_flag',False); h.setOptionValue('primal_feasibility_tolerance',1e-10); h.setOptionValue('threads',1); h.setOptionValue('presolve','off')
        for j in range(n): h.addVar(float(zlo[j]-eps),float(zhi[j]+eps))
        for i in range(len(A)):
            j=np.nonzero(A[i])[0]; h.addRow(float(Nlo[i]-eps),float(Nhi[i]+eps),len(j),j.astype(np.int32),A[i][j])
        ol=[zlo.copy(),zhi.copy(),Nlo.copy(),Nhi.copy()]
        for r in range(n+len(A)):
            c=np.eye(n)[r] if r<n else A[r-n]
            lo,hi=(zlo[r],zhi[r]) if r<n else (Nlo[r-n],Nhi[r-n])
            if hi-lo<1e-9: continue
            h.changeColsCost(n,np.arange(n,dtype=np.int32),c.astype(float))
            for q,sn in enumerate((highspy.ObjSense.kMinimize,highspy.ObjSense.kMaximize)):
                h.changeObjectiveSense(sn); h.run(); st=h.getModelStatus(); s.n+=1
                if st==highspy.HighsModelStatus.kInfeasible: return None
                if st==highspy.HighsModelStatus.kOptimal:
                    v=h.getInfo().objective_function_value
                    k=(0 if r<n else 2)+q; i=r if r<n else r-n
                    ol[k][i]=max(ol[k][i],v-eps) if q==0 else min(ol[k][i],v+eps)
        return ol
class Infeasible(Exception): pass
class Eng:
    def __init__(s,tw=True):
        s.ids={}; s.tw=tw; s.sys=[Sys(Sg,m,tw,s.cid) for Sg in SECS for m in((0,1) if tw else (0,))]; s.n=len(s.ids); s.keys=list(s.ids); s.vol=np.array([vol(k[0]) for k in s.keys]); s.lp=LPs()
        s.double=[(i,s.ids[c]) for i,k in enumerate(s.keys) for c in [canon(tuple(tuple(2*a for a in r) for r in k[0]),k[1])] if c in s.ids]     # class i at the next scale = class j here
        s.A=s.ids[make(1,S22,(0,0),0,(0,0))]; s.B=s.ids[make(2,S22,(0,0),0,(0,0))]
    def cid(s,c): return s.ids.setdefault(c,len(s.ids))
    def load(s,base,er=0.):     # base: class->value ; er relative half width
        s.Z=[np.zeros(s.n),np.full(s.n,INF)]; s.L={Sg:[0.,INF] for Sg in SECS}; f=np.log(base[s.keys[s.B]])/8
        for k,v in base.items():
            if k in s.ids: i=s.ids[k]; w=v*np.exp(-f*s.vol[i]); e=(er[k] if isinstance(er,dict) else er)+1e-9; s.Z[0][i],s.Z[1][i]=w*np.exp(-e),w*np.exp(e)
        s.resetN()
    def resetN(s):
        for y in s.sys:
            for t in(1,2,4): y.N[t]=[np.zeros(len(y.ch)),np.full(len(y.ch),INF)]
    def times(s,y,Z=None,L=None):         # nonlinear relations between times
        N=y.N; Lam=(L or s.L)[y.Sig]
        for _ in range(3):
            for t in(1,2):
                N[2*t][1]=np.minimum(N[2*t][1],N[t][1]**2); N[t][0]=np.maximum(N[t][0],np.sqrt(N[2*t][0]))
            N[4][0]=np.maximum(N[4][0],N[2][0]**3/np.maximum(N[1][1],1e-300)**2); N[2][1]=np.minimum(N[2][1],(N[1][1]**2*N[4][1])**(1/3)); N[1][0]=np.maximum(N[1][0],np.sqrt(N[2][0]**3/np.maximum(N[4][1],1e-300)))
            for i in range(len(y.ch)):
                top=0
                for t in(1,2):
                    if N[2*t][0][i]>0:
                        P=min(N[2*t][0][i]/N[t][1][i]**2,1.)
                        if P>.5: top=max(top,(N[2*t][0][i]/(1+rP(P)**2))**(1/(2*t)))
                for t in(1,2,4): N[t][0][i]=max(N[t][0][i],top**t)
                if i==y.vac: Lam[0]=max(Lam[0],top)
            b=Lam[1]
            if y.vac is not None:
                v=y.vac; b=min([b]+[N[t][1][v]**(1/t) for t in(1,2,4)]); Lam[1]=b; a=Lam[0]
                if a>b+1e-9: raise Infeasible
                e=max(N[1][1][v]-a,0); 
                for t in(1,2,4): N[t][0][v]=max(N[t][0][v],a**t); N[t][1][v]=min(N[t][1][v],b**t+e**t); e=min(e,max(N[t][1][v]-a**t,0)**(1/t))
            if y.m==1 and y.Sig[0][1]!=0: continue   # tilted section with flux: top eigenvalue <= Lam not proved, not used
            for t in(1,2):       # no eigenvalue exceeds Lam (m=1: shown for rectangular sections only)
                N[2*t][1]=np.minimum(N[2*t][1],b**t*N[t][1]); N[t][0]=np.maximum(N[t][0],N[2*t][0]/b**t)
    def sweep(s,systems=None,Z=None,L=None):
        Z=Z or s.Z; ch=0
        for y in systems or s.sys:
            s.times(y,Z,L)
            for t in(1,2,4):
                u,A=y.t[t]; zl,zh=Z[0][u],Z[1][u]; nl,nh=y.N[t]
                sig=(zl.tobytes(),zh.tobytes(),nl.tobytes(),nh.tobytes())
                if getattr(y,'sig',{}).get(t)==sig: continue
                o=s.lp.run(A,zl,zh,nl,nh)
                if o is None: raise Infeasible
                ch=max(ch,np.max((zh-o[1])/np.maximum(zh,1e-3)),np.max(np.minimum((o[0]-zl)/np.maximum(np.minimum(zh,1),1e-3),1)))
                Z[0][u],Z[1][u]=o[0],np.maximum(o[1],o[0]); y.N[t]=[np.maximum(o[2],0),np.maximum(o[3],0)]
                y.__dict__.setdefault('sig',{})[t]=(Z[0][u].tobytes(),Z[1][u].tobytes(),y.N[t][0].tobytes(),y.N[t][1].tobytes())
        return ch
    def solve(s,it=40,tol=1e-4,verbose=False):
        for q in range(it):
            c=s.sweep(); D=s.D2()
            if verbose: print(f"      sweep {q}: change {c:.1e} D(next) {D:.4f} lps {s.lp.n}",flush=True)
            if c<tol: break
    def scan(s,Sg,cells=12):      # cut the interval of Lam[Sg] into cells, refine each locally, take the union
        ys=[y for y in s.sys if y.Sig==Sg]; a0,b0=s.L[Sg]
        if not(a0>0) or b0-a0<1e-7: return 0
        keep=[{t:[q.copy() for q in y.N[t]] for t in(1,2,4)} for y in ys]; lo=np.full(s.n,INF*1.); hi=np.zeros(s.n); hN=None; La=[INF,0]
        for a,b in zip(*(lambda e:(e[:-1],e[1:]))(np.linspace(a0,b0,cells+1))):
            Z=[s.Z[0].copy(),s.Z[1].copy()]; L={Sg:[a,b]}
            for y,k in zip(ys,keep): y.N={t:[q.copy() for q in k[t]] for t in k}; y.sig={}
            try:
                for _ in range(3):
                    if s.sweep(ys,Z,L)<1e-3: break
            except Infeasible: continue
            lo=np.minimum(lo,Z[0]); hi=np.maximum(hi,Z[1]); La=[min(La[0],L[Sg][0]),max(La[1],L[Sg][1])]
            cur=[{t:[q.copy() for q in y.N[t]] for t in y.N} for y in ys]
            hN=cur if hN is None else [{t:[np.minimum(p[t][0],q[t][0]),np.maximum(p[t][1],q[t][1])] for t in p} for p,q in zip(hN,cur)]
        if hN is None: raise Infeasible
        ch=np.max((s.Z[1]-hi)/np.maximum(s.Z[1],1e-3)); s.Z=[np.maximum(s.Z[0],lo),np.minimum(s.Z[1],hi)]; s.L[Sg]=La
        for y,h in zip(ys,hN): y.N=h; y.sig={}
        return ch
    def deep(s,rounds=4,cells=12,tol=1e-3,verbose=False):
        for r in range(rounds):
            c=max(s.scan(Sg,cells) for Sg in SECS); s.solve(8)
            if verbose: print(f"      scan round {r}: change {c:.1e} D(next) {s.D2():.4f}",flush=True)
            if c<tol: break
    def D(s): return 2*np.log(s.Z[1][s.A])-np.log(max(s.Z[0][s.B],1e-300))
    def D2(s):
        d=dict(s.double); return 2*np.log(s.Z[1][d[s.A]])-np.log(max(s.Z[0][d[s.B]],1e-300))
    def next(s,cells=100):
        top=[y for y in s.sys if y.Sig==S44]; a0,b0=s.L[S44]; lo=np.full(s.n,INF*1.); hi=np.zeros(s.n); nl={}; cnt=0; keep=[({t:[q.copy() for q in y.N[t]] for t in(1,2,4)}) for y in top]
        if a0<=0: return False
        ed=np.linspace(a0,b0,cells+1)
        for a,b in zip(ed[:-1],ed[1:]):
            Z=[s.Z[0].copy(),s.Z[1].copy()]; L={S44:[a,b]}
            for y,k in zip(top,keep): y.N={t:[q.copy() for q in k[t]] for t in k}; y.sig={}
            try:
                for _ in range(3): 
                    if s.sweep(top,Z,L)<1e-3: break
            except Infeasible: continue
            cnt+=1; e=s.vol/16.; lo=np.minimum(lo,Z[0]/b**e); hi=np.maximum(hi,Z[1]/a**e)
        if not cnt: raise Infeasible
        Zn=[np.zeros(s.n),np.full(s.n,INF)]
        for i,j in s.double: Zn[0][i],Zn[1][i]=lo[j],hi[j]
        s.Z=Zn; s.L={Sg:[0.,INF] for Sg in SECS}; s.L[S22]=[1.,1.]; s.resetN()
        for y in s.sys: y.sig={}
        return cnt
def run(E,ok=.111,maxit=8,verbose=False,cells=100):
    for k in range(maxit):
        D=E.D(); 
        if verbose: print(f"   level {k}: D<={D:.4f}",flush=True)
        if D<ok: return True,k,D
        if D>4 or not np.isfinite(D): return False,k,D
        t0=time.time(); E.solve(verbose=verbose>2); E.deep(verbose=verbose>1); c=E.next(cells)
        if verbose: print(f"      {time.time()-t0:.0f} s, cells kept {c}",flush=True)
        if not c: return False,k+1,np.inf
    return False,k,D
