"""Experiment (non-rigorous sampling of the sup): uniform T+ bound over L in [L0, L1] with h = L/K0.
small stage: odd primes <= e^{j0*h1} in absolute cost units hf; large stage: scaled bins j > j0
with bin mass sup over h in [h0,h1]; junction T_init(k) = max_{t in [k h0, k h1]} T_small(t)."""
import sys, math, numpy as np
sys.path.insert(0, '/home/claude/indep')
import rosser as RS, primes as PR
from ival import _up, _dn

def run(L0, L1, K0=1512, theta=0.48, hf=0.125, j0=None, nsamp=3000):
    h0, h1 = L0 / K0, L1 / K0
    if j0 is None:
        j0 = int(math.floor(18.0 / h1))
    ks = int(math.floor(theta * K0)); Zs = (ks - 1) // 3
    usmall = j0 * h1
    # --- small stage, absolute grid
    Kf = int(math.ceil(ks * h1 / hf)) + 2
    Zf = int(math.floor(usmall / hf))
    items = RS.build_items(hf, Zf, sigmas=())
    g = RS.Gaps(Kf)
    for it in items:
        g.add(it)
    # suffix-free max over windows [k h0, k h1]
    Tp_s, Tm_s = g.Tp, g.Tm
    k = np.arange(ks + 1)
    lo = np.floor(k * h0 / hf).astype(int); hi = np.minimum(np.ceil(k * h1 / hf).astype(int), Kf)
    Tp0 = np.array([Tp_s[a:b + 1].max() for a, b in zip(lo, hi)])
    Tm0 = np.array([Tm_s[a:b + 1].max() for a, b in zip(lo, hi)])
    # --- large stage
    P, G = PR.table(); lp = np.log(P); cg = np.concatenate(([0], np.cumsum(G)))
    hs = np.geomspace(h0, h1, nsamp)
    G2 = RS.Gaps(ks); G2.Tp, G2.Tm = Tp0.copy(), Tm0.copy()
    for j in range(j0 + 1, Zs + 1):
        lo_u, hi_u = (j - 1) * hs, j * hs
        if hi_u[-1] <= 20.0:
            m = (cg[np.searchsorted(lp, hi_u, 'right')] - cg[np.searchsorted(lp, lo_u, 'right')]).max()
            gmax = float(G[np.searchsorted(lp, lo_u[0], 'right')])
        else:
            ex = np.where(lo_u < 20, cg[np.searchsorted(lp, np.minimum(hi_u, 20), 'right')] - cg[np.searchsorted(lp, lo_u, 'right')], 0.0)
            ua = np.maximum(lo_u, 20.0); va = np.maximum(hi_u, 20.0)
            an = np.where(va > ua, np.log(va / ua) + 2 * np.array([PR.rho(x) for x in np.maximum(ua, 20.0)]) + np.exp(-ua), 0.0)
            m = float((ex + an).max()); gmax = float(G[np.searchsorted(lp, lo_u[0], 'right')]) if lo_u[0] < 20 else math.exp(-20)
        m = _up(m * 1.000001)
        Plo = math.exp(-m / (1 - gmax)) * (1 - 1e-12)
        G2.add(RS.Item(j, ('group', m, gmax), Plo, {}))
    return dict(L0=L0, L1=L1, j0=j0, ks=ks, Tp_ks=float(G2.Tp[ks]))

if __name__ == '__main__':
    print(run(float(sys.argv[1]), float(sys.argv[2])))
