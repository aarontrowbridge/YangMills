import sys; from lat import *; from base import load
s=int(sys.argv[1]); bs=[float(x) for x in sys.argv[2].split(',')]; sw=float(sys.argv[3]); b,_=load('0.338659',True); o=[]
for i,(M,w) in enumerate(sorted(b,key=lambda k:(-vol(k[0]),k))):
    for be in bs: o.append((be>2.6,vol(M),f"{M[0][0]*s} {M[0][1]*s} {M[0][2]*s} {M[1][1]*s} {M[1][2]*s} {M[2][2]*s} {w[0]} {w[1]} {w[2]} {be} {int(sw*vol(M)/8)} {1000*i+int(be*100)+77}"))
for q in sorted(o,key=lambda q:-q[1]): print(q[2])
