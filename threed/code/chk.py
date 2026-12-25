"""check signs of tilt.c: Z2 gauge theory brute force on 8 sites (24 links) through the dual with spins on the torus: Z2 gauge partition function with signs, against sum over n of dual Ising"""
import numpy as np, subprocess, itertools, sys
sys.path.insert(0,'.')
def geom(L,w):
    o=subprocess.run(['./tilt']+[str(L[0][0]),str(L[0][1]),str(L[0][2]),str(L[1][1]),str(L[1][2]),str(L[2][2])]+[str(a) for a in w]+['1','1','1','g'],capture_output=True,text=True).stdout.split('\n')
    return np.array([list(map(int,q.split())) for q in o if q])
def zgauge(L,w,beta):      # sum over closed surfaces is hard; brute force over 2^24 links in chunks
    g=geom(L,w); V=len(g); up=g[:,:3]; sg=g[:,3:]; n=3*V; low=16
    tot=0.; idx=np.arange(1<<low,dtype=np.uint32); bits=[(1-2*((idx>>k)&1).astype(np.int8)) for k in range(low)]
    pl=[]
    for x in range(V):
        for i in range(3):
            j,l=(i+1)%3,(i+2)%3; pl.append((sg[x,i],[3*x+j,3*up[x,j]+l,3*up[x,l]+j,3*x+l]))
    base=[]; 
    for s,e in pl:
        a=np.ones(1<<low,np.int8)
        for k in e:
            if k<low: a=a*bits[k]
        base.append(a*s)
    base=np.array(base); hi=[[k-low for k in e if k>=low] for s,e in pl]
    # gauge fix: fix links of a spanning tree to +1 among high links to save time: just loop over 2^8
    for h in range(1<<(n-low)):
        sn=np.array([np.prod([1-2*((h>>k)&1) for k in e]) if e else 1 for e in hi],np.int8); E=(base*sn[:,None]).sum(0); tot+=np.bincount(E+3*V,minlength=6*V+1)@np.exp(beta*(np.arange(6*V+1)-3*V))
    return tot
def zising(L,n,J):         # spins on the 8 sites with antiperiodicity n along the basis vectors
    g=geom(L,(0,0,0)); V=len(g); M=np.array(L); s=np.arange(1<<V); E=np.zeros(1<<V)
    def red(r):
        r=list(r); nn=[]
        for a in range(3):
            q=r[a]//M[a][a]; nn.append(q); r=[r[b]-q*M[a][b] for b in range(3)]
        return (r[0]*M[1][1]+r[1])*M[2][2]+r[2],nn
    for x in range(V):
        y=[x//(M[1][1]*M[2][2]),(x//M[2][2])%M[1][1],x%M[2][2]]
        for i in range(3):
            r=list(y); r[i]+=1; k,nn=red(r); sn=(-1)**(np.dot(nn,n)%2); E+=sn*(1-2*((s>>x)&1))*(1-2*((s>>k)&1))
    return np.exp(J*E).sum()
beta=.45; J=.5*np.arcsinh(1/np.sinh(2*beta))
for L in ([[2,0,1],[0,2,0],[0,0,2]],[[2,1,1],[0,2,0],[0,0,2]],[[1,1,1],[0,2,2],[0,0,4]],[[2,0,0],[0,2,0],[0,0,2]]):
    r=[]
    for w in itertools.product((0,1),repeat=3):
        # <n,w>: n0 w12 + n1 w20 + n2 w01 ; w given as (w01,w02,w12)
        zi=sum((-1)**(n[0]*w[2]+n[1]*w[1]+n[2]*w[0])*zising(L,n,J) for n in itertools.product((0,1),repeat=3)); r.append(zgauge(L,w,beta)/zi)
    r=np.array(r); print(L,"ratio constant to",np.ptp(r)/r.mean(),"value",r.mean(),flush=True)
