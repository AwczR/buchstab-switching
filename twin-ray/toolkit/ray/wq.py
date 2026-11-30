import sys, json, math, numpy as np
sys.path.insert(0,'/home/claude/indep'); sys.path.insert(0,'/home/claude/indep/ray')
import ray_check as RC, switched as S, harm as HM
a=245.; th=.46
r=RC.certify(a,th,zf=0.096,yf=0.31,tlo=0.48,Lam=1.0)
Q=RC.QBINS
h=a/1512; Z=int(0.096*1512); Y=int(0.31*1512); zl,yl=Z*h,Y*h
ks,Zs=S.zs_of(th,a,h); zsl=Zs*h
RV=HM.ratio_hi(zl,zsl); zz=math.exp(zl)
corr=math.exp(a/zl/(zz-2))*(zz-1)/(zz-2)
Tps=RC.FFUN['F'](ks*h/zsl)-1
fac=RV*corr*(1+Tps)
w=a/6000
# cumulative one-medium mass from u0 upward (coefficient 1)
edges=[q[0] for q in Q][::12]+[yl]
cum=[]
for u in edges:
    m1,m0=S.sharp_mass(a,a,u,yl,S.DELTA,w)
    cum.append(2*m1*fac)
out=[]
for i in range(len(edges)-1):
    U=sum(q[2]+q[3] for q in Q if edges[i]<=q[0]<edges[i+1])   # full-weight q-sieve cost (main+err)
    T1=cum[i]-cum[i+1]
    out.append((round(edges[i]/a,4),round(U,5),round(T1,5)))
print(json.dumps(dict(net=r['net'],fac=fac,bins=out)))
