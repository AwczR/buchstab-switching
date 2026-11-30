"""Non-rigorous estimate: how much the ray gains if the label masses F, f are replaced by the
exact discrete DP masses 1+T+, 1-T- (all primes exact) at the same level."""
import sys, os, math
sys.path.insert(0,'/home/claude/indep'); sys.path.insert(0,'/home/claude/indep/ray')
import numpy as np
import primes as PR
Plow0=PR.Plow
import switched as S
S.ETA=1/128
import ray_check as RC, raynet, rosser as RS
a=float(sys.argv[1]); th=float(sys.argv[2]); yf=float(sys.argv[3]); mode=sys.argv[4]
S.switched=raynet._orig; PR.Plow=Plow0
r0=RC.certify(a,th,zf=0.096,yf=yf,tlo=0.485,Lam=1.0025)
if 'H' in mode:
    h=a/RC.K0; Z=int(math.floor(0.096*RC.K0)); zl=Z*h
    K=int(0.62*a/h)
    items=RS.build_items(h,Z,sigmas=(0.0,))
    g=RS.Gaps(K)
    for it in items: g.add(it)
    Fo,fo=RC.FFUN['F'],RC.FFUN['f']
    def Fd(s):
        k=int(math.floor(s*zl/h))
        return min(float(Fo(s)), 1+g.Tp[min(k,K)]) if k<=K else float(Fo(s))
    def fd(s):
        k=int(math.floor(s*zl/h))
        return max(float(fo(s)), 1-g.Tm[min(k,K)]) if k<=K else float(fo(s))
    r=RC.certify(a,th,zf=0.096,yf=yf,tlo=0.485,Lam=1.0025,F=Fd,f=fd)
else: r=r0
for k in ('net','lower_main','half_main','main_sw','err_tot','rem'):
    print(k, round(float(r0[k]),5), round(float(r[k]),5))
