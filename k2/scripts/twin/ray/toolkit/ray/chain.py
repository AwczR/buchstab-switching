import sys, json
sys.path.insert(0,'/home/claude/indep/ray')
import ray_check as RC
from multiprocessing import Pool
yf=float(sys.argv[2]); th=0.46
def run(p):
    a,Lam=p
    try:
        r=RC.certify(a,th,zf=0.096,yf=yf,tlo=0.48,Lam=Lam)
        return (a,Lam,r['net'],r['min_margin'])
    except Exception as e:
        return (a,Lam,-1,str(e)[:60])
s=float(sys.argv[1]); end=322.0
cands=[1.10,1.06,1.04,1.03,1.02,1.01,1.005,1.0025]
segs=[]
with Pool(2) as pool:
    while s<end:
        R=pool.map(run,[(s,c) for c in cands])
        ok=[r for r in R if r[2]>0 and isinstance(r[3],float) and r[3]>=0]
        if not ok: print(json.dumps({'stuck_at':s,'R':R})); break
        best=max(ok,key=lambda r:r[1]); segs.append(best); print(json.dumps(best),flush=True)
        s=round(s*best[1],6)
print(json.dumps({'segments':segs,'reached':s}))
