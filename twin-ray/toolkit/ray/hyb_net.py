"""Estimate (non-rigorous floats) of the ray net with hybrid masses (exact primes <= P1, labels above)."""
import sys, os, math
sys.path.insert(0,'/home/claude/indep'); sys.path.insert(0,'/home/claude/indep/ray')
import primes as PR
Plow0=PR.Plow
import switched as S
S.ETA=1/128
import ray_check as RC, raynet, hybrid as HY
S.switched=raynet._orig; PR.Plow=Plow0
a=float(sys.argv[1]); th=float(sys.argv[2]); yf=float(sys.argv[3]); P1=float(sys.argv[4]); ZF=float(sys.argv[5]) if len(sys.argv)>5 else 0.096
K=int(0.62*RC.K0)
go,Z,h,_=HY.hyb_gaps(a,ZF,P1,K)
ks,Zs=S.zs_of(th,a,h)
gs,_,_,_=HY.hyb_gaps(a,Zs/RC.K0,P1,ks+2)
st={'sw':False}
_zs=S.zs_of
def zs_hook(*x):
    st['sw']=True; return _zs(*x)
S.zs_of=zs_hook
Fo,fo=RC.FFUN['F'],RC.FFUN['f']
def Fd(s):
    if st['sw']:
        k=int(math.floor(s*Zs+1e-9)); return min(float(Fo(s)),1+gs.Tp[min(k,len(gs.Tp)-1)])
    k=int(math.floor(s*Z+1e-9))
    return min(float(Fo(s)),1+go.Tp[k]) if k<=K else float(Fo(s))
def fd(s):
    k=int(math.floor(s*Z+1e-9))
    return max(float(fo(s)),1-go.Tm[k]) if k<=K else float(fo(s))
r=RC.certify(a,th,zf=ZF,yf=yf,tlo=0.485,Lam=1.0025,F=Fd,f=fd)
print(a,th,yf,P1,'net',round(float(r['net']),5),'half',round(float(r['half_main']),5),'sw',round(float(r['main_sw']),5),'lower',round(float(r['lower_main']),5),'err',round(float(r['err_tot']),5),flush=True)
