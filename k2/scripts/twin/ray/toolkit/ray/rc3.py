import sys, json
sys.path.insert(0,'/home/claude/indep/ray')
import ray_check as RC
a=float(sys.argv[1]); Lam=float(sys.argv[2]); yf=float(sys.argv[3]); th=float(sys.argv[4])
r=RC.certify(a,th,zf=0.096,yf=yf,tlo=0.48,Lam=Lam)
print(json.dumps({k:r[k] for k in ('L1','net','half_main','main_sw','err_tot','rem','min_margin')}|{'Lam':Lam,'yf':yf}))
