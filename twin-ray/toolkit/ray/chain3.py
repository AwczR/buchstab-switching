import sys, json, os
sys.path.insert(0,'/home/claude/indep'); sys.path.insert(0,'/home/claude/indep/ray')
import switched as S
S.ETA=float(os.environ.get('ETA',1/128))
import ray_check as RC
from multiprocessing import Pool
yf=float(sys.argv[2]); end=float(sys.argv[3]); tlo=float(os.environ.get('TLO',0.485))
def run(p):
    a,Lam,th=p
    try:
        r=RC.certify(a,th,zf=0.096,yf=yf,tlo=tlo,Lam=Lam)
        return (a,Lam,th,float(r['net']),float(r['min_margin']))
    except Exception as e:
        return (a,Lam,th,-1,str(e)[:60])
s=float(sys.argv[1])
lams=[1.02,1.01,1.005,1.0025,1.00125]; ths=[0.4525,0.455,0.4575]
segs=[]
with Pool(3) as pool:
    while s<end:
        R=pool.map(run,[(s,l,t) for l in lams for t in ths])
        ok=[r for r in R if r[3]>0 and isinstance(r[4],float) and r[4]>=0]
        if not ok: print(json.dumps({'stuck_at':s,'best':max(R,key=lambda r:r[3])}),flush=True); break
        best=max(ok,key=lambda r:(r[1],r[3])); segs.append(best); print(json.dumps(best),flush=True)
        s=round(s*best[1],6)
print(json.dumps({'segments':segs,'reached':s}))
