"""Ray segment [L1, Lam L1] with hybrid masses (rigorous masses; f2 and J as in ray_check's patched mode)."""
import sys, os, math, json
sys.path.insert(0,'/home/claude/indep'); sys.path.insert(0,'/home/claude/indep/ray')
import primes as PR
Plow0=PR.Plow
import switched as S
S.ETA=1/128
import ray_check as RC, raynet, hybmass as HB
if os.environ.get('F2','1')=='1': PR.Plow=Plow0
if os.environ.get('SWJ','0')!='0': S.switched=raynet._orig
a=float(sys.argv[1]); th=float(sys.argv[2]); yf=float(sys.argv[3]); P1=float(sys.argv[4]); zf=float(sys.argv[5]); Lam=float(sys.argv[6])
K0=int(os.environ.get('HK0','3024')); tlo=float(os.environ.get('TLO','0.485'))
K=int(0.62*K0)
F,f,info=HB.mass_fns(a,Lam,zf,P1,K,K0,RC.FFUN['F'],RC.FFUN['f'])
h=a/RC.K0; ks,Zs=S.zs_of(th,a,h)
Fs,_,_=HB.mass_fns(a,Lam,(Zs+0.5)/RC.K0,P1,int((ks+2)*K0/RC.K0),K0,RC.FFUN['F'],RC.FFUN['f'])
r=RC.certify(a,th,zf=zf,yf=yf,tlo=tlo,Lam=Lam,F=F,f=f,Fs=Fs)
print(json.dumps(dict(L1=a,Lam=Lam,th=th,yf=yf,zf=zf,P1=P1,net=float(r['net']),half=float(r['half_main']),sw=float(r['main_sw']),
  lower=float(r['lower_main']),err=float(r['err_tot']),rem=float(r['rem']),margin=float(r['min_margin']),nbad=len(r['bad']))),flush=True)
