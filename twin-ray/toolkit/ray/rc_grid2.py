import sys, json, itertools
sys.path.insert(0,'/home/claude/indep/ray')
import ray_check as RC
from multiprocessing import Pool
def run(p):
    a,th,yf=p
    try:
        r=RC.certify(a,th,zf=0.096,yf=yf,tlo=0.48)
        return dict(a=a,th=th,yf=yf,net=r['net'],mm=r['min_margin'])
    except Exception as e:
        return dict(a=a,th=th,yf=yf,err=str(e)[:80])
P=list(itertools.product([322.,327.],[.46],[.31,.32]))
with Pool(4) as pool:
    for r in pool.imap_unordered(run,P): print(json.dumps(r),flush=True)
