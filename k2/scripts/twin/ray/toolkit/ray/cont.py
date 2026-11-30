"""Ray estimate at a single L: Shen-Li label weights (masses exactly F, f) + our data.
Support of every label weight at level D: squarefree d, P+(d) < x, log d <= LD' = (log D + 0.51)*1.0005.
Counted by a superset DP with floor costs. Non-rigorous float prototype (to locate L0)."""
import sys, math, json, numpy as np
sys.path.insert(0, '/home/claude/indep'); sys.path.insert(0, '/home/claude/indep/ray')
import rosser as RS, harm as HM, switched as S, primes as PR
from ff import F, f
from ival import I

K0 = 1512
KM = int(__import__('os').environ.get('KM', '1512'))
INFL = lambda lD: (lD + 0.51) * 1.0005

def smooth_sums(h, Zc, K, sig):
    """log of sum_{d sqfree, P+(d)<=e^{Zc h}, floorcost(d)<=k} d^{-s}, k=0..K, for s in sig."""
    items = RS.build_items(h, Zc, sigmas=sig)
    out = {}
    for s in sig:
        C = np.zeros(K + 1); C[:] = 1.0
        for it in items:
            c = it.j - 1
            spec = it.w_e[s]
            if spec[0] == 'single':
                w = spec[1] * math.exp((1 - s) * it.j * h)
                es = [1.0, w]
            else:
                m = spec[1] * math.exp((1 - s) * it.j * h)
                es = [1.0]; r = 1
                while True:
                    nxt = es[-1] * m / r
                    if nxt < 1e-18 * max(es) or r * max(c, 1) > K + 1:
                        break
                    es.append(nxt); r += 1
                if c == 0:
                    C = C * math.exp(m); continue
            if c == 0:
                C = C * (1 + w); continue
            new = C.copy()
            for r in range(1, len(es)):
                if r * c > K: break
                new[r * c:] += es[r] * C[:K + 1 - r * c]
            C = new
        out[s] = np.log(C)
    return out

def floor_items(h, Zc, sig):
    """items with costs rounded down (j-1): Rosser support with these costs contains the label support."""
    out = []
    for it in RS.build_items(h, Zc, sigmas=sig):
        w = {}
        for s_ in sig:
            spec = it.w_e[s_]; fac = math.exp((1 - s_) * h)
            w[s_] = (spec[0], spec[1] * fac)
        out.append(RS.Item(it.j - 1, it.g_e, it.Plo, w))
    return out

def rosser_moments(h, Zc, K, sig):
    mom = RS.Moments(K, sig, h)
    for it in floor_items(h, Zc, sig):
        mom.add(it, h)
    return mom

def net_at(a, theta, zf=0.096, yf=0.33, tlo=0.48):
    h = a / K0; b = a
    Z = int(math.floor(zf * K0)); Y = int(math.floor(yf * K0))
    zl, yl = Z * h, Y * h
    v = HM.vlo(zl)
    pref = 2 * math.exp(-a / 2) / v         # progression error per modulus, units X V
    b800 = b / 800
    # ---- ordinary lower: level D = N^tlo
    lD = tlo * a; Kc = int(INFL(lD) / h)
    hm = a / KM
    import gmom
    gmom.H_moments.raw = True
    LS = gmom.H_moments(0.6 * a, zl, (0.0,))
    cnt = math.exp(LS(0.0, 1, lD))
    lower = f(lD / zl) - pref * cnt * (max(6.254, 0.5375 * INFL(lD)) + b800)
    # ---- upper for q in (z, y], level D_q = N^{0.6}/q (modulus d q <= N^0.6 after inflation)
    edges = np.arange(Z, Y + 1) * h
    Hq = HM.harm(edges[:-1], edges[1:], which=2).hi
    lnq = HM.log_count_hi(edges[:-1], edges[1:])
    half = 0.0
    # cache smooth sums up to max capacity
    lDmax = 0.6 * a - edges[1]
    Kmax = int(INFL(lDmax) / h) + 1
    for i in range(len(Hq)):
        u1 = edges[i + 1]
        best = None
        for kq in range(1, int((0.6 * a - u1) / hm)):
            lDq = kq * hm / 1.0005 - 0.51        # label level; moduli d*q <= e^{kq hm + u1}
            if lDq <= zl: continue
            err = math.exp(lnq[i] + LS(0.0, 0, lDq)) * pref * (max(6.254, 0.5375 * (kq * hm + u1)) + b800)
            val = Hq[i] * F(lDq / zl) + err
            if best is None or val < best: best = val
        half += best
    half *= 0.5
    zz = math.exp(zl)
    sq = b / (2 * v * (zz - 1)); end = 8 * b * math.exp(-a / 2) / v
    budget = lower - half - sq - end
    # ---- switched: level e^{ks h}, sieve to z_s = level^{1/3}
    ks, Zs = S.zs_of(theta, a, h)
    lDs = ks * h; zsl = Zs * h
    Ks = int(INFL(lDs) / h)
    sg = (0.0, 0.5, 1.0)
    LSs = gmom.H_moments(lDs, zsl, sg)
    Tps = F(lDs / zsl) - 1.0
    # switched() uses log(Chat) + (1-s) ks h as log sum_{d} d^{-s}; M-hat via log d <= INFL(lDs)
    Csnap = {s_: (math.exp(LSs(s_, 0, lDs) - (1 - s_) * ks * h),
                  math.exp(LSs(s_, 0, lDs) - (1 - s_) * ks * h) * INFL(lDs) / h) for s_ in sg}
    pcs = sorted(set(round((zl + (yl - zl) * fr) / h) * h for fr in (0.15, 0.3, 0.45, 0.6, 0.75, 0.9)))
    sw = S.switched(a, b, h, Z, Y, theta, pieces=pcs, w=max(0.025, a / 6000), snap=(Tps, Csnap))
    net = budget - sw['main'] - sw['rem'] - sw['endpoint']
    return dict(a=a, th=theta, lower=lower, half=half, budget=budget, Tps=Tps, main=float(sw['main']),
                rem=float(sw['rem']), net=net, cnt_lo=cnt)

if __name__ == '__main__':
    a = float(sys.argv[1])
    for th in [float(x) for x in sys.argv[2:]] or [0.44, 0.46, 0.48]:
        print(json.dumps(net_at(a, th)), flush=True)
