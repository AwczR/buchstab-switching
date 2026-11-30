"""Where does the DP gain over F come from? Split each prime p <= P into n pseudo-primes with
density 1-(1-g)^{1/n} (same V), making them 'continuous'; compare 1+T+ at fixed s."""
import sys, math
sys.path.insert(0,'/home/claude/indep'); sys.path.insert(0,'/home/claude/indep/ray')
import rosser as RS, fftab, primes as PR
a=220.0; h=a/1512; Z=int(0.096*1512); zl=Z*h; K=int(0.62*a/h)
P,G=PR.table()
items=RS.build_items(h,Z,sigmas=())
def run(Psplit,n):
    g=RS.Gaps(K)
    for it in items:
        if it.g_e[0]=='single' and math.exp(it.j*h) <= Psplit*1.2 and n>1:
            gg=it.g_e[1]; q=1-(1-gg)**(1.0/n)
            for _ in range(n):
                g.add(RS.Item(it.j,('single',q),1-q,{}))
        else: g.add(it)
    return g
for Ps,n in ((0,1),(10,16),(100,16),(3000,16),(30000,8)):
    g=run(Ps,n)
    out=[]
    for s in (2.0,2.5,3.0):
        k=int(s*zl/h); out.append(f"s{s}:{1+g.Tp[k]:.4f}/{1-g.Tm[k]:.4f}")
    print(Ps,n,' '.join(out),flush=True)
print('F/f',' '.join(f"{float(fftab.F_hi(s)):.4f}/{float(fftab.f_lo(s)):.4f}" for s in (2.0,2.5,3.0)))
