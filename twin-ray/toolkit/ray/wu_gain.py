import sys, math, json
sys.path.insert(0,'/home/claude/indep'); sys.path.insert(0,'/home/claude/indep/ray')
import ray_check as RC
a=float(sys.argv[1])
r=RC.certify(a,0.46,zf=0.096,yf=0.31,tlo=0.48,Lam=1.0)
H={2.2:.0223939,2.3:.0217196,2.4:.0202876,2.5:.0181433,2.6:.0158644,2.7:.0129923,2.8:.0100686,2.9:.0078162,3.0:.0072943,3.1:.0061642,3.2:.0052233,3.3:.0044073,3.4:.0036995,3.5:.0030860,3.6:.0025551,3.7:.0020972,3.8:.0017038,3.9:.0013680,4.0:.0010835,4.1:.0008451,4.2:.0006482,4.3:.0004882,4.4:.0003602,4.5:.0002592,4.6:.0001803,4.7:.0001187,4.8:.0000702,4.9:.0000313}
def Hlo(s):
    ks=[k for k in H if k>=s]
    return H[min(ks)] if ks else 0.0
F=RC.FFUN['F']; EG2=2*math.exp(0.5772156649)
h=a/1512; zl=int(0.096*1512)*h
gain=0; rows=[]
for (u0,u1,m_,e_,lDq,Hq) in RC.QBINS:
    sq=lDq/zl; sw=u0/zl          # Wu: S(A_q; q^{1/s}) with s = log q / log z  (needs q <= sqrt(Q))
    if u1 > 0.25*a or sw < 2.2: continue
    wu=F(sw)-EG2*Hlo(sw)/sw
    g=Hq*max(0.0, F(sq)-wu)
    gain+=0.5*g; rows.append((round(u0/a,3),round(sq,2),round(sw,2),round(F(sq),4),round(wu,4)))
print(json.dumps(dict(net=r['net'],gain=gain,rows=rows[::4])))
