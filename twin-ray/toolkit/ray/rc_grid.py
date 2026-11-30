import sys, json, itertools
sys.path.insert(0,'/home/claude/indep/ray')
import ray_check as RC
from multiprocessing import Pool
a=float(sys.argv[1])
def run(p):
    th,tlo,zf,yf=p
    try:
        r=RC.certify(a,th,zf=zf,yf=yf,tlo=tlo)
        return dict(th=th,tlo=tlo,zf=zf,yf=yf,net=r['net'],mm=r['min_margin'])
    except Exception as e:
        return dict(th=th,tlo=tlo,zf=zf,yf=yf,err=str(e)[:80])
P=list(itertools.product([.455,.46,.465],[.47,.48,.49],[.09,.096,.102],[.31,.33,.35]))
with Pool(4) as pool:
    for r in pool.imap_unordered(run,P): print(json.dumps(r),flush=True)
