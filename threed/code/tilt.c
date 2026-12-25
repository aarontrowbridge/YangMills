/* TILTED version: torus Z^3/Lam, Lam rows (t,x0,x1),(0,a,b),(0,0,d), twist w=(w01,w02,w12) in Hom(L^2 Lam,Z2), signs from a central extension of Lam.
   usage: tilt t x0 x1 a b d w01 w02 w12 beta sweeps seed ; output: the same first 10 arguments, mean, error.  Old text: n1 x n2 x n3 torus with centre twist k=(k1,k2,k3): the plaquettes in the plane normal to i at one position of that plane carry the sign (-1)^{k_i}.
   heat bath + 2 overrelaxation. usage: tw n1 n2 n3 k1 k2 k3 beta sweeps seed ; prints <sum_p s_p 1/2 tr U_p> and error (50 bins) */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#include <stdint.h>
static uint64_t s[4]; static inline uint64_t rl(uint64_t x,int k){return (x<<k)|(x>>(64-k));}
static inline double R(){uint64_t r=rl(s[1]*5,7)*9,t=s[1]<<17;s[2]^=s[0];s[3]^=s[1];s[1]^=s[2];s[0]^=s[3];s[2]^=t;s[3]=rl(s[3],45);return ((r>>11)+0.5)*0x1p-53;}
typedef struct{double a[4];}q;
static inline q mul(q x,q y){q z;z.a[0]=x.a[0]*y.a[0]-x.a[1]*y.a[1]-x.a[2]*y.a[2]-x.a[3]*y.a[3];z.a[1]=x.a[0]*y.a[1]+x.a[1]*y.a[0]+x.a[2]*y.a[3]-x.a[3]*y.a[2];z.a[2]=x.a[0]*y.a[2]-x.a[1]*y.a[3]+x.a[2]*y.a[0]+x.a[3]*y.a[1];z.a[3]=x.a[0]*y.a[3]+x.a[1]*y.a[2]-x.a[2]*y.a[1]+x.a[3]*y.a[0];return z;}
static inline q dg(q x){x.a[1]=-x.a[1];x.a[2]=-x.a[2];x.a[3]=-x.a[3];return x;}
int L[3],V,*up,*dn; q*U; signed char*sg; /* sg[3*x+i]: sign of plaquette at x normal to i */
static q staple(int x,int m){q S={{0,0,0,0}};int xm=up[3*x+m];for(int n=0;n<3;n++)if(n!=m){int xn=up[3*x+n],xd=dn[3*x+n],xmd=dn[3*xm+n],i=3-m-n;double p=sg[3*x+i],r=sg[3*xd+i];
 q a=mul(mul(U[3*xm+n],dg(U[3*xn+m])),dg(U[3*x+n])),b=mul(mul(dg(U[3*xmd+n]),dg(U[3*xd+m])),U[3*xd+n]);for(int j=0;j<4;j++)S.a[j]+=p*a.a[j]+r*b.a[j];}return S;}
static int M[3][3],w01,w02,w12;
static int fl(int a,int b){return a>=0?a/b:-((-a+b-1)/b);}
static int red(const int*r,int*n){int y[3]={r[0],r[1],r[2]};n[0]=fl(y[0],M[0][0]);for(int j=0;j<3;j++)y[j]-=n[0]*M[0][j];n[1]=fl(y[1],M[1][1]);for(int j=1;j<3;j++)y[j]-=n[1]*M[1][j];n[2]=fl(y[2],M[2][2]);y[2]-=n[2]*M[2][2];return (y[0]*M[1][1]+y[1])*M[2][2]+y[2];}
static int Bf(const int*n,const int*k){return (w01*n[0]*k[1]+w02*n[0]*k[2]+w12*n[1]*k[2])&1;}
int main(int c,char**v){M[0][0]=atoi(v[1]);M[0][1]=atoi(v[2]);M[0][2]=atoi(v[3]);M[1][1]=atoi(v[4]);M[1][2]=atoi(v[5]);M[2][2]=atoi(v[6]);w01=atoi(v[7]);w02=atoi(v[8]);w12=atoi(v[9]);
 double beta=atof(v[10]);long ns=atol(v[11]);uint64_t sd=atol(v[12]);for(int i=0;i<4;i++){sd+=0x9e3779b97f4a7c15ULL;uint64_t z=sd;z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;z=(z^(z>>27))*0x94d049bb133111ebULL;s[i]=z^(z>>31);}
 V=M[0][0]*M[1][1]*M[2][2];up=malloc(12*V);dn=malloc(12*V);U=malloc(3*V*sizeof(q));sg=malloc(3*V);int*gn=malloc(9*V*sizeof(int));
 for(int x=0;x<V;x++){int y[3]={x/(M[1][1]*M[2][2]),(x/M[2][2])%M[1][1],x%M[2][2]},n[3];for(int i=0;i<3;i++){int r[3]={y[0],y[1],y[2]};r[i]++;up[3*x+i]=red(r,&gn[9*x+3*i]);r[i]-=2;dn[3*x+i]=red(r,n);}}
 for(int x=0;x<V;x++)for(int i=0;i<3;i++){int j=(i+1)%3,l=(i+2)%3;sg[3*x+i]=(Bf(&gn[9*x+3*j],&gn[9*up[3*x+j]+3*l])^Bf(&gn[9*x+3*l],&gn[9*up[3*x+l]+3*j]))?-1:1;}
 if(c>13){for(int x=0;x<V;x++)printf("%d %d %d %d %d %d\n",up[3*x],up[3*x+1],up[3*x+2],sg[3*x],sg[3*x+1],sg[3*x+2]);return 0;}
 for(int i=0;i<3*V;i++){q o;double n=0;for(int j=0;j<4;j++){o.a[j]=2*R()-1;n+=o.a[j]*o.a[j];}n=1/sqrt(n);for(int j=0;j<4;j++)o.a[j]*=n;U[i]=o;}
 long th=ns/20+500;double B[50]={0};long per=ns/50;
 for(long it=0;it<th+per*50;it++){for(int m=0;m<3;m++)for(int x=0;x<V;x++){q S=staple(x,m);double r=sqrt(S.a[0]*S.a[0]+S.a[1]*S.a[1]+S.a[2]*S.a[2]+S.a[3]*S.a[3])+1e-300;q W=dg(S);if(r<1e-12){q one={{1,0,0,0}};W=one;}else for(int i=0;i<4;i++)W.a[i]/=r;double a=beta*r,x0,ww;
   if(a<1.5){double e=exp(-2*a);if(a<1e-9){do{x0=2*R()-1;ww=R();}while(ww*ww>1-x0*x0);}else do{x0=1+log(e+(1-e)*R())/a;ww=R();}while(ww*ww>1-x0*x0);}else{double d;do{double c1=cos(2*M_PI*R());d=-(log(R())+c1*c1*log(R()))/a;double u=R();if(u*u<=1-d/2)break;}while(1);x0=1-d;}
   double rr=sqrt(fmax(0,1-x0*x0)),ct=2*R()-1,ph=2*M_PI*R(),sn=sqrt(1-ct*ct);q h={{x0,rr*sn*cos(ph),rr*sn*sin(ph),rr*ct}};q X=mul(h,W);double n=0;for(int i=0;i<4;i++)n+=X.a[i]*X.a[i];n=1/sqrt(n);for(int i=0;i<4;i++)X.a[i]*=n;U[3*x+m]=X;}
  double act=0;for(int o=0;o<2;o++)for(int m=0;m<3;m++)for(int x=0;x<V;x++){q S=staple(x,m);double r=sqrt(S.a[0]*S.a[0]+S.a[1]*S.a[1]+S.a[2]*S.a[2]+S.a[3]*S.a[3])+1e-300;q W=dg(S);if(r<1e-12){q one={{1,0,0,0}};W=one;}else for(int i=0;i<4;i++)W.a[i]/=r;q X=mul(mul(W,dg(U[3*x+m])),W);double n=0;for(int i=0;i<4;i++)n+=X.a[i]*X.a[i];n=1/sqrt(n);for(int i=0;i<4;i++)X.a[i]*=n;U[3*x+m]=X;}
  if(it>=th){for(int x=0;x<V;x++)for(int m=0;m<3;m++){q S=staple(x,m),u=U[3*x+m];act+=u.a[0]*S.a[0]-u.a[1]*S.a[1]-u.a[2]*S.a[2]-u.a[3]*S.a[3];}B[(it-th)/per]+=act/4/per;}}
 double m=0,e=0;for(int i=0;i<50;i++)m+=B[i]/50;for(int i=0;i<50;i++)e+=(B[i]-m)*(B[i]-m);printf("%s %s %s %s %s %s %s %s %s %.4f %.7f %.2e\n",v[1],v[2],v[3],v[4],v[5],v[6],v[7],v[8],v[9],beta,m,sqrt(e/50/49));return 0;}
