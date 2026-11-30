import sys, json, itertools, os
sys.path.insert(0,'/home/claude/indep'); sys.path.insert(0,'/home/claude/indep/ray')
import switched as S
S.ETA=float(os.environ.get('ETA',1/64))
import ray_check as RC
from multiprocessing import Pool
a=float(sys.argv[1])
def run(p):
    yf,tlo,zf,th=p
    try:
        r=RC.certify(a,th,zf=zf,yf=yf,tlo=tlo,Lam=1.0025)
        return dict(yf=yf,tlo=tlo,zf=zf,th=th,net=float(r['net']),mm=float(r['min_margin']),lo=r['lower_main'],half=r['half_main'],sw=r['main_sw'],err=r['err_tot'])
    except Exception as e:
        return dict(yf=yf,tlo=tlo,zf=zf,th=th,net=-1,e=str(e)[:80])
grid=list(itertools.product([0.30,0.31,0.32],[0.47,0.475,0.48,0.485],[0.09,0.096,0.102],[0.45,0.455]))
with Pool(3) as pool:
    for r in pool.imap_unordered(run,grid): print(json.dumps(r),flush=True)
