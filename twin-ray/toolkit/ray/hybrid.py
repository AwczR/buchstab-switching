"""Hybrid Rosser mass (prototype, floats): odd primes p <= P1 exact with grid costs fixed at L1,
primes in (P1, z] replaced by random labels t in (t0, 1] with V-density dt/t, label cost t*Z grid units.
Returns Gaps with T+, T- relative to V(z)."""
import sys, math
sys.path.insert(0,'/home/claude/indep'); sys.path.insert(0,'/home/claude/indep/ray')
import numpy as np, rosser as RS, primes as PR, harm as HM

def hyb_gaps(a, zf, P1, K, K0=1512, sub=1):
    h = a / K0; Z = int(math.floor(zf * K0)); zl = Z * h
    P, G = PR.table()
    g = RS.Gaps(K)
    small = P[P <= P1]
    for p in small:
        j = int(math.ceil(math.log(p) / h - 1e-12)); gg = 1.0 / (p - 1)
        g.add(RS.Item(j, ('single', gg), 1 - gg, {}))
    # t0 = prod_{P1 < p <= z} (1 - g)
    lvz = math.log(HM.vlo(zl)); lvs = float(np.sum(np.log1p(-G[P <= P1])))
    t0 = math.exp(lvz - lvs)
    # continuum items: cost bins of width 1/sub grid units, cost rounded up
    for jj in range(1, Z * sub + 1):
        lo, hi = (jj - 1) / (Z * sub), jj / (Z * sub)
        lo = max(lo, t0)
        if hi <= lo: continue
        m = math.log(hi / lo); j = int(math.ceil(jj / sub))
        g.add(RS.Item(j, ('group', m, 0.0), math.exp(-m), {}))
    return g, Z, h, t0

if __name__ == '__main__':
    import fftab
    a = float(sys.argv[1])
    K = int(0.62 * a / (a / 1512))
    for P1 in (2, 30, 100, 1000):
        g, Z, h, t0 = hyb_gaps(a, 0.096, P1, K)
        out = []
        for s in (2.0, 2.5, 3.0):
            k = int(s * Z); out.append(f"s{s}:{1+g.Tp[k]:.4f}/{1-g.Tm[k]:.4f}")
        print(P1, f"t0={t0:.4f}", ' '.join(out), flush=True)
    print('F/f', ' '.join(f"{float(fftab.F_hi(s)):.4f}/{float(fftab.f_lo(s)):.4f}" for s in (2.0, 2.5, 3.0)))
