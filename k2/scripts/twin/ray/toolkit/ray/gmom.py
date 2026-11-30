"""Label majorant for support moments (uniform in N).
For any label-Rosser weight at level D (tests on labels tau_p in [J(p), J(p)/(1-g(p))]),
  sum_{d in supp} d^{-s} <= e^{(1-s) infl} * G_s(lD, X),
  G_s = int over ordered labels c0 <= tau_r < ... < tau_1 <= X passing the support tests at capacity lD
        of prod dtau_i/tau_i * e^{(1-s) sum tau_i},
using d^{-s} <= d^{1-s} prod g(p_i), log d <= (sum tau + A)/(1-eta), disjoint label intervals.
G is evaluated by a DP over bins of width hg in tau with exact masses log(j/(j-1)), floor costs
(superset of the tests) and the top value of e^{(1-s) tau} in each bin."""
import sys, math, numpy as np
sys.path.insert(0, '/home/claude/indep')
import rosser as RS
C0 = 0.7410   # lower bound of J(3) (all labels >= J(3))
A_INF, ETA = 0.51, 0.0005

def G_moments(lD, X, sig, hg=0.05):
    K = int(math.ceil(lD / hg)) + 1
    mom = RS.Moments(K, sig, hg)
    j0 = int(math.floor(C0 / hg)) + 1
    j1 = int(math.ceil(X / hg))
    for j in range(j0, j1 + 1):
        lo = max((j - 1) * hg, C0); hi = min(j * hg, X)
        if hi <= lo: continue
        m = math.log(hi / lo) * (1 + 1e-12)
        w = {s: ('group', m * math.exp((1 - s) * hg)) for s in sig}
        mom.add(RS.Item(j - 1, ('group', m, 0.0), 1.0, w), hg)
    out = {}
    for s in sig:
        Cu = mom.C[s][0][K] * math.exp((1 - s) * K * hg)
        Cl = mom.C[s][1][K] * math.exp((1 - s) * K * hg)
        infl = (1 - s) * (A_INF + ETA * lD) / (1 - ETA)
        out[s] = (math.log(Cu) + infl, math.log(Cl) + infl)
    return out, mom

if __name__ == '__main__':
    import time; t = time.time()
    o, _ = G_moments(0.46 * 260, 0.16 * 260, (0.0, 0.5, 1.0))
    print(o, time.time() - t)

def H_moments(lD, X, sig, hg=0.025, P1=None, Lam=1.0):
    if P1 is None: P1 = float(__import__("os").environ.get("P1", "1e5"))
    """Hybrid: odd primes p <= P1 exact (weight p^{-s}, cost floor(J(p)/hg)); labels above J(P1) virtual."""
    import primes as PR
    P, G = PR.table()
    lg = np.log1p(-G); suf = np.cumsum(lg[::-1])[::-1]
    J = 20.0 * np.exp(suf) * (1 - 3e-4)           # J(p) lower bound for x >= e^20 (labels in [J, J/(1-g)])
    K = int(math.ceil(lD / hg)) + 1
    mom = RS.Moments(K, sig, hg)
    n1 = int(np.searchsorted(P, P1, 'right'))
    for i in range(n1):
        p = float(P[i]); jj = int(math.floor(J[i] / (Lam * hg)))
        w = {s: ('single', p ** (-s) * math.exp(-(1 - s) * jj * hg) * (1 + 1e-12)) for s in sig}
        mom.add(RS.Item(jj, ('single', float(G[i])), 1.0, w), hg)
    c1 = float(J[n1]) if n1 < len(J) else 20.0       # labels of primes > P1 are >= J(next prime)
    c1 = c1 / Lam     # range lemma: scaled family for lam in [1, Lam] has small costs >= J/Lam, labels >= c1/Lam
    j0 = int(math.floor(c1 / hg)) + 1; j1 = int(math.ceil(X / hg))
    for j in range(j0, j1 + 1):
        lo = max((j - 1) * hg, c1); hi = min(j * hg, X)
        if hi <= lo: continue
        m = math.log(hi / lo) * (1 + 1e-12)
        w = {s: ('group', m * math.exp((1 - s) * hg)) for s in sig}
        mom.add(RS.Item(j - 1, ('group', m, 0.0), 1.0, w), hg)
    def logS(s, par, ell):
        """log upper bound of sum_{d in supp at level ell} d^{-s}"""
        k = min(int(math.ceil(ell / hg)), K)
        assert ell <= lD + 1e-9
        infl = (1 - s) * (A_INF + ETA * ell) / (1 - ETA)
        return math.log(mom.C[s][par][k]) + (1 - s) * k * hg + infl
    if getattr(H_moments, 'raw', False):
        return logS
    return {s: (logS(s, 0, lD), logS(s, 1, lD)) for s in sig}

def G_raw(lD, X, sig, hg=0.025):
    """Pure label majorant (all odd primes as labels from C0), returned as logS(s, par, ell).
    Exactly scale covariant: G(lam*l, lam*X) <= e^{(1-s)(lam-1)l} * lam^{e^{(1-s)C0}} * G(l, X)."""
    _, mom = G_moments(lD, X, sig, hg)
    K = mom.K
    def logS(s, par, ell):
        k = min(int(math.ceil(ell / hg)), K)
        assert ell <= lD + 1e-9
        infl = (1 - s) * (A_INF + ETA * ell) / (1 - ETA)
        return math.log(mom.C[s][par][k]) + (1 - s) * k * hg + infl
    return logS
