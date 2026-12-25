/* 3D Ising on tori with tilted sections and shifts, antiperiodicities n. usage: ist J. Sections in spins; output: a b d t x0 x1 nu n1 n2 lnZ (x in spins, even only) */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
static int a,b,d,n; static int n1,n2;
/* reduce (i,j) -> index, sign */
static int red(int i,int j,int*sg){int q=(i>=0)?i/a:-((-i+a-1)/a); i-=q*a; j-=q*b; int p=(j>=0)?j/d:-((-j+d-1)/d); j-=p*d; *sg=((q&1)&&n1)^((p&1)&&n2); return i*d+j;}
int main(int ac,char**v){double J=atof(v[1]);int secs[4][3]={{2,0,2},{2,0,4},{2,2,4},{4,0,4}};int ns=ac>2?atoi(v[2]):4;
 for(int q=0;q<ns;q++){a=secs[q][0];b=secs[q][1];d=secs[q][2];n=a*d;long S=1L<<n;double*V=malloc(8*S),*x=malloc(8*S),*T2=malloc(8*S),pw[17];for(int i=0;i<17;i++)pw[i]=exp(-2*J*i);
  int nsh=(a/2)*(d/2);long**P=malloc(sizeof(long*)*nsh);for(int h=0;h<nsh;h++)P[h]=malloc(8*S);
  for(n1=0;n1<2;n1++)for(n2=0;n2<2;n2++){
   for(long s=0;s<S;s++){int e=0;for(int i=0;i<a;i++)for(int j=0;j<d;j++){int p=(s>>(i*d+j))&1,g,k;k=red(i+1,j,&g);e+=(p==(((s>>k)&1)^g))?1:-1;k=red(i,j+1,&g);e+=(p==(((s>>k)&1)^g))?1:-1;}V[s]=exp(J*e/2.0-J*n);}
   for(int h=0;h<nsh;h++){int x0=2*(h/(d/2)),x1=2*(h%(d/2));int from[16],sg[16];for(int i=0;i<a;i++)for(int j=0;j<d;j++)from[i*d+j]=red(i-x0,j-x1,&sg[i*d+j]);
     for(long s=0;s<S;s++){long t=0;for(int i=0;i<n;i++)t|=(((s>>from[i])&1L)^sg[i])<<i;P[h][s]=t;}}  /* P[s](y)=s(y-x) */
   double z2[8][2]={{0}},z4[8][2]={{0}};long f=S-1;
   /* Tr T^t U = sum_{s} T^t(s, P s).  T^2(s,Ps)=sum_t T(s,t)T(t,Ps) and T(t,Ps)=T(P^-1 t,s): use sum_t x_s(t) x_s(P^-1 t) = sum_t x_s(P t) x_s(t) */
   for(long s=0;s<S/2;s++){for(long t=0;t<S;t++)x[t]=V[s]*pw[__builtin_popcountl(s^t)]*V[t];
    for(int h=0;h<nsh;h++){double A=0,B=0;long*p=P[h];for(long t=0;t<S;t++){A+=x[t]*x[p[t]];B+=x[t]*x[f^p[t]];}z2[h][0]+=2*A;z2[h][1]+=2*B;}
    for(long t=0;t<S;t++)T2[t]=x[t]*V[t];double em=pw[1];
    for(int k=0;k<n;k++){long Bk=1L<<k;for(long u=0;u<S;u+=2*Bk)for(long t=u;t<u+Bk;t++){double p=T2[t],r=T2[t|Bk];T2[t]=p+em*r;T2[t|Bk]=r+em*p;}}
    for(long t=0;t<S;t++)T2[t]*=V[t];
    for(int h=0;h<nsh;h++){double A=0,B=0;long*p=P[h];for(long t=0;t<S;t++){A+=T2[t]*T2[p[t]];B+=T2[t]*T2[f^p[t]];}z4[h][0]+=2*A;z4[h][1]+=2*B;}}
   for(int h=0;h<nsh;h++)for(int nu=0;nu<2;nu++){int x0=2*(h/(d/2)),x1=2*(h%(d/2));printf("%d %d %d 2 %d %d %d %d %d %.14f\n",a,b,d,x0,x1,nu,n1,n2,log(z2[h][nu]));printf("%d %d %d 4 %d %d %d %d %d %.14f\n",a,b,d,x0,x1,nu,n1,n2,log(z4[h][nu]));}fflush(stdout);}
  for(int h=0;h<nsh;h++)free(P[h]);free(P);free(V);free(x);free(T2);}
 return 0;}
