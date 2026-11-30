import sys
sys.path.insert(0,'/home/claude/indep'); sys.path.insert(0,'/home/claude/indep/ray')
import switched as S
S.ETA=1/128
import ray_check as RC
a=float(sys.argv[1]); th=float(sys.argv[2]); yf=float(sys.argv[3]) if len(sys.argv)>3 else 0.32
r=RC.certify(a,th,zf=0.096,yf=yf,tlo=0.485,Lam=1.0025,verbose=True)
print({k:(round(v,6) if isinstance(v,float) else v) for k,v in r.items() if k!='bad'})
