import sys, os, math
sys.path.insert(0,'/home/claude/indep'); sys.path.insert(0,'/home/claude/indep/ray')
import switched as S
import ray_check as RC, fftab
a=220.0; th=0.4525; h=a/1512
ks,Zs=S.zs_of(th,a,h); print('ray ks*h',ks*h,'zs',Zs*h,'Tps',fftab.F_hi(ks*h/(Zs*h))-1, 's',ks*h/(Zs*h))
ks2,Zs2=S.zs_of(0.45,220,0.125); print('cell-like ks*h',ks2*0.125,'zs',Zs2*0.125, 'F-1', fftab.F_hi(ks2/Zs2)-1)
print('cell: ks 792*0.125=',792*0.125,'logzs',32.875,'Tps',0.17135)
