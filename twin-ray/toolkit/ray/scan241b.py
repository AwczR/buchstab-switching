import sys, json, itertools, os
sys.path.insert(0,'/home/claude/indep'); sys.path.insert(0,'/home/claude/indep/ray')
import switched as S
import ray_check as RC
from multiprocessing import Pool
a=float(sys.argv[1])
def run(p):
    eta,yf,tlo,th=p
    S.ETA=eta
    try:
        r=RC.certify(a,th,zf=0.096,yf=yf,tlo=tlo,Lam=1.0025)
        return dict(eta=eta,yf=yf,tlo=tlo,th=th,net=float(r['net']),mm=float(r['min_margin']),err=r['err_tot'],rem=r['rem'])
    except Exception as e:
        return dict(eta=eta,yf=yf,tlo=tlo,th=th,net=-1,e=str(e)[:80])
grid=list(itertools.product([1/32,1/64,1/128],[0.32,0.33],[0.485,0.49,0.495],[0.4525,0.455,0.4575]))
with Pool(3) as pool:
    for r in pool.imap_unordered(run,grid): print(json.dumps(r),flush=True)
