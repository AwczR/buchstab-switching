import sys, os
sys.path.insert(0,'/home/claude/indep'); sys.path.insert(0,'/home/claude/indep/ray')
import primes as PR
orig=PR.Plow
import switched as S
S.ETA=1/128
import ray_check as RC
a=float(sys.argv[1]); th=float(sys.argv[2])
r0=RC.certify(a,th,zf=0.096,yf=0.32,tlo=0.485,Lam=1.0025)
PR.Plow=orig
r1=RC.certify(a,th,zf=0.096,yf=0.32,tlo=0.485,Lam=1.0025)
print(a, th, 'noF2', round(r0['net'],6), 'withF2', round(r1['net'],6), 'sw', round(r0['main_sw'],5), round(r1['main_sw'],5))
