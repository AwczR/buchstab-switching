"""Hybrid Rosser masses, rigorous (outward-rounded floats), valid for every L in [L1, Lam*L1].

Weight: odd primes p <= P1 carry deterministic grid costs j(p) = least j with p <= e^{j h1},
h1 = L1/K0 (so j(p) h(L) >= log p for every L >= L1, h(L) = L/K0); primes in (P1, z(L)] carry
Shen-Li labels t in (t0(L), 1] (V-coordinate, density dt/t), cost ceil(t Z) grid units.
In grid units the weight does not depend on L; only t0(L) = prod_{P1<p<=z(L)} (1-g) moves, and
t0(ΛL1) <= t0(L) <= t0(L1).  The continuum below t0(L1) enters as groups whose masses are upper
bounds over the whole range (the gap recurrence is monotone in a group's mass bound and in 1/P).
Returns arrays 1+T+ (upper) and 1-T- (lower bound) on capacities k = 0..K (grid units)."""
import sys, math
sys.path.insert(0, '/home/claude/indep')
import numpy as np
import rosser as RS, primes as PR, harm as HM
from ival import I, _up, _dn


def t0_bounds(P1, zl1, zl2):
    """t0 upper bound at log z = zl1 and lower bound at log z = zl2 (zl1 <= zl2)."""
    u = math.log(P1)
    Hlo = float(HM.harm(u, zl1, which=2).lo[0])
    Hhi = float(HM.harm(u, zl2, which=2).hi[0])
    P, G = PR.table()
    gmax = float(G[np.searchsorted(P, P1, 'right')])
    t0_hi = _up(math.exp(-Hlo), 1e-12)                       # prod(1-g) <= exp(-sum g)
    t0_lo = _dn(math.exp(-_up(Hhi / _dn(1.0 - gmax))), 1e-12)  # -log(1-g) <= g/(1-g)
    return t0_lo, t0_hi


def hyb_masses(L1, Lam, zf, P1, K, K0=1512):
    h1 = L1 / K0
    assert K0 % 1512 == 0
    Z = int(math.floor(zf * 1512)) * (K0 // 1512)   # same log z as ray_check (grid L/1512)
    zl1, zl2 = Z * h1, Z * h1 * Lam
    P, G = PR.table()
    g = RS.Gaps(K)
    n1 = int(np.searchsorted(P, P1, 'right'))
    jj = np.arange(int(math.log(P1) / h1) + 3, dtype=float)
    Blo = I(jj * h1, jj * h1).exp().lo
    for i in range(n1):
        p = float(P[i]); j = int(np.searchsorted(Blo, p, side='left'))
        gg = _up(1.0 / (p - 1.0)); g.add(RS.Item(j, ('single', gg), _dn(1.0 - gg), {}))
    t0_lo, t0_hi = t0_bounds(P1, zl1, zl2)
    for jc in range(1, Z + 1):
        lo, hi = (jc - 1) / Z, jc / Z
        lo = max(lo, t0_lo)
        if hi <= lo:
            continue
        m = _up(math.log(hi / lo), 1e-12)
        Plo = _dn(math.exp(-m), 1e-12)
        g.add(RS.Item(jc, ('group', m, 0.0), Plo, {}))
    up_ = _up(1.0 + g.Tp); lo_ = _dn(1.0 - g.Tm)
    return up_, lo_, Z, dict(t0_lo=t0_lo, t0_hi=t0_hi, h1=h1)


def mass_fns(L1, Lam, zf, P1, K, K0=1512, base_F=None, base_f=None):
    """F(s), f(s) callables for ray_check.certify: s = level/log z, capacity k = floor(s Z)."""
    up_, lo_, Z, info = hyb_masses(L1, Lam, zf, P1, K, K0)
    def F(s):
        k = int(math.floor(s * Z * (1 - 1e-12)))
        v = up_[k] if 0 <= k <= K else math.inf
        return min(v, float(base_F(s))) if base_F else v
    def f(s):
        k = int(math.floor(s * Z * (1 - 1e-12)))
        v = lo_[k] if 0 <= k <= K else -math.inf
        return max(v, float(base_f(s))) if base_f else v
    return F, f, info


if __name__ == '__main__':
    import fftab
    L1 = float(sys.argv[1]); Lam = float(sys.argv[2]); P1 = float(sys.argv[3])
    K0 = int(sys.argv[4]) if len(sys.argv) > 4 else 1512
    up_, lo_, Z, info = hyb_masses(L1, Lam, 0.096, P1, int(0.62 * K0), K0)
    print(info)
    for s in (2.0, 2.5, 3.0):
        k = int(s * Z)
        print(s, round(up_[k], 5), round(lo_[k], 5), 'F/f', round(float(fftab.F_hi(s)), 5), round(float(fftab.f_lo(s)), 5))
