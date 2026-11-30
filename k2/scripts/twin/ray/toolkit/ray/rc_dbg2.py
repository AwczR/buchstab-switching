import sys, os
sys.path.insert(0,'/home/claude/indep'); sys.path.insert(0,'/home/claude/indep/ray')
import primes as PR
Plow0=PR.Plow
import switched as S
S.ETA=1/128
import ray_check as RC, raynet
a=float(sys.argv[1]); th=float(sys.argv[2]); yf=float(sys.argv[3])
mode=sys.argv[4]
if 'J' in mode: S.switched=raynet._orig
if 'F' in mode: PR.Plow=Plow0
r=RC.certify(a,th,zf=0.096,yf=yf,tlo=0.485,Lam=1.0025)
print(mode, a, th, yf, 'net', round(float(r['net']),5), 'sw', round(float(r['main_sw']),5), 'rem', round(r['rem'],5), 'half', round(float(r['half_main']),5))
