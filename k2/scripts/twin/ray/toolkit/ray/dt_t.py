import sys,json; sys.path.insert(0,'/home/claude/indep'); sys.path.insert(0,'.')
import switched as S
S.DELTA=float(sys.argv[1]); S.ETA=float(sys.argv[3])
S._MASS_CACHE.clear()
import ray_check as RC
th=float(sys.argv[2])
r=RC.certify(245.,th,zf=0.096,yf=0.31,tlo=0.48,Lam=1.0)
print(json.dumps(dict(d=sys.argv[1],th=th,eta=sys.argv[3],net=round(float(r['net']),6),msw=round(float(r['main_sw']),5),rem=round(float(r['rem']),6))))
