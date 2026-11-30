import sys, json, itertools
sys.path.insert(0,'/home/claude/indep'); sys.path.insert(0,'/home/claude/indep/ray')
import switched as S
S.ETA=1/64
import ray_check as RC
from multiprocessing import Pool
yf=float(sys.argv[2]); end=float(sys.argv[3]) if len(sys.argv)>3 else 322.0
def run(p):
    a,Lam,th=p
    try:
        r=RC.certify(a,th,zf=0.096,yf=yf,tlo=0.48,Lam=Lam)
        return (a,Lam,th,float(r['net']),float(r['min_margin']))
    except Exception as e:
        return (a,Lam,th,-1,str(e)[:60])
s=float(sys.argv[1])
lams=[1.06,1.04,1.03,1.02,1.01,1.005,1.0025]; ths=[0.44,0.445,0.45,0.455,0.46]
segs=[]
with Pool(3) as pool:
    while s<end:
        R=pool.map(run,[(s,l,t) for l in lams for t in ths])
        ok=[r for r in R if r[3]>0 and isinstance(r[4],float) and r[4]>=0]
        if not ok: print(json.dumps({'stuck_at':s,'best':max(R,key=lambda r:r[3])})); break
        best=max(ok,key=lambda r:(r[1],r[3])); segs.append(best); print(json.dumps(best),flush=True)
        s=round(s*best[1],6)
print(json.dumps({'segments':segs,'reached':s}))
