import sys,json; sys.path.insert(0,'/home/claude/indep'); sys.path.insert(0,'.')
import switched as S
S.ETA=float(sys.argv[1])
import ray_check as RC
r=RC.certify(245.,0.46,zf=0.096,yf=0.31,tlo=0.48,Lam=1.0)
print(sys.argv[1],{k:round(float(r[k]),6) for k in ('net','main_sw','err_tot','rem')})
