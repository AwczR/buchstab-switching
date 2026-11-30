"""Ray certificate: net(L) >= net(L1) for every L >= L1, all parameters fixed fractions of L.

Mode: pure label majorant G (scale-covariant lemma, design doc section 8), W_* with J=0, the
subtracted term f2 of sharp_mass dropped. Main terms are nonincreasing in L (design doc section 8b);
every error term is written as E(L1) * g(lam), lam = L/L1, with
    g(lam) <= exp(-a (lam-1)) * lam^k,
and the check a >= k gives g <= 1 on lam >= 1 (log g concave, derivative -a + k/lam <= 0).
Each term records (value at L1, a, k).
"""
import sys, math, json
import numpy as np
sys.path.insert(0, '/home/claude/indep'); sys.path.insert(0, '/home/claude/indep/ray')
import raynet  # noqa: F401  (patches: Plow -> 0, switched J=0)
import switched as S, primes as PR, harm as HM, explicit as EX, gmom
from ival import I, _up, _dn
from ff import F as Ff, f as ff_
import fftab

C0 = gmom.C0
ETA_L = gmom.ETA
ETAP = 1.0 / (1.0 - ETA_L)                  # label inflation of the level: (1+eta/(1-eta))
K0 = 1512; KM = 1512

# ---- window constants: replace m0 by the monotone upper bound log(U/A) + eta/U + eta/A
_wc = EX.window_consts
def window_consts_ub(A, U, eta):
    m0, tv, K2, A0, U0 = _wc(A, U, eta)
    m0u = math.log(U / A) + eta / U + eta / A
    m0u = _up(m0u * (1 + 1e-12))
    assert m0u >= m0 - 1e-12
    return m0u, tv, K2, A0, U0
EX.window_consts = window_consts_ub

QBINS = []
FFUN = {'F': fftab.F_hi, 'f': fftab.f_lo}      # rigorous tables (fftab.py)

def lnq_ray(u0, u1):
    """log count bound e^{v}(1 + e^{-v/2} v^2/25)/u, which scales as e^{(lam-1)u1}/lam."""
    return u1 + math.log1p(math.exp(-u1 / 2) * u1 * u1 / 25.0) - math.log(u0) + 1e-12


def certify(a, theta, zf=0.096, yf=0.33, tlo=0.48, F=None, f=None, verbose=False, Lam=None, Fs=None):
    """Lam=None: G majorant, valid for all L >= a.  Lam>1: hybrid H with small-prime costs J/Lam
    (range lemma), valid for a <= L <= Lam*a; no Phi factor in the growth."""
    F = F or FFUN['F']; f = f or FFUN['f']
    terms = []          # (name, value, a_rate, k)
    def add(name, val, rate, k):
        terms.append(dict(name=name, val=float(val), a=float(rate * a), k=float(k)))
    h = a / K0
    Z = int(math.floor(zf * K0)); Y = int(math.floor(yf * K0))
    zl, yl = Z * h, Y * h
    assert zl >= 20.0
    v = HM.vlo(zl)
    pref = 2 * math.exp(-a / 2) / v
    b800 = a / 800
    INFL = lambda l: (l + 0.51) * 1.0005
    gmom.H_moments.raw = True
    if Lam is None:
        MOM = lambda lD_, X_, sg_: gmom.G_raw(lD_, X_, sg_)
        PHI = lambda s_: math.exp((1 - s_) * C0)
    else:
        def MOM(lD_, X_, sg_):
            gmom.H_moments.raw = True
            return gmom.H_moments(lD_, X_, sg_, Lam=Lam)
        PHI = lambda s_: 0.0
    LS = MOM(0.6 * a, zl, (0.0,))
    phi0 = PHI(0.0)                     # lam^{e^{(1-s)C0}} at s=0
    # ---- ordinary lower
    lD = tlo * a
    cnt = math.exp(LS(0.0, 1, lD))
    e_lo = pref * cnt * (max(6.254, 0.5375 * INFL(lD)) + b800)
    lower_main = f(lD / zl)
    add('lower_err', e_lo, 0.5 - tlo * ETAP, 1 + phi0 + 1)
    # ---- upper q-bins
    hm = a / KM
    edges = np.arange(Z, Y + 1) * h
    Hq = HM.harm(edges[:-1], edges[1:], which=2).hi
    half_main = 0.0; half_err = 0.0; qrec = []
    for i in range(len(Hq)):
        u0, u1 = edges[i], edges[i + 1]
        lq = float(HM.log_count_hi(u0, u1)[0])   # (theta(e^v)-theta(e^u))/u bound: scales <= e^{(lam-1)v}
        best = None
        for kq in range(1, int((0.6 * a - u1) / hm)):
            lDq = kq * hm / 1.0005 - 0.51
            if lDq <= zl: continue
            err = math.exp(lq + LS(0.0, 0, lDq)) * pref * (max(6.254, 0.5375 * (kq * hm + u1)) + b800)
            val = Hq[i] * F(lDq / zl) + err
            if best is None or val < best[0]:
                best = (val, Hq[i] * F(lDq / zl), err, lDq)
        _, m_, e_, lDq = best
        half_main += m_; half_err += e_
        QBINS.append((u0, u1, m_, e_, lDq, Hq[i]))
        rate = 0.5 - u1 / a - (lDq / a) * ETAP
        # factors: 1/v -> lam, (max+L/800) -> lam, G -> lam^{phi0}, count -> e^{(lam-1)u1} * lam/lam
        # (1 - e^{-lam w}) <= lam (1 - e^{-w}) for the bin-width factor, 1/u -> 1/lam
        qrec.append((e_, rate))
    # aggregate q errors by the worst rate (sum of terms each decaying at least that fast)
    rmin = min(r for _, r in qrec)
    add('qbin_err(sum)', 0.5 * half_err, rmin, 1 + 1 + phi0)
    half_main *= 0.5
    zz = math.exp(zl)
    sq = a / (2 * v * (zz - 1)); end = 8 * a * math.exp(-a / 2) / v   # nonincreasing
    # ---- switched
    ks, Zs = S.zs_of(theta, a, h)
    lDs = ks * h; zsl = Zs * h
    sg = (0.0, 0.5, 1.0)
    LSs = MOM(lDs, zsl, sg)
    Tps = (Fs or F)(lDs / zsl) - 1.0
    pcs = sorted(set(round((zl + (yl - zl) * fr) / h) * h for fr in (0.15, 0.3, 0.45, 0.6, 0.75, 0.9)))
    w = max(0.025, a / 6000)
    assert w == a / 6000
    # main via switched(); the remainder recomputed with tracking below
    Csnap = {s_: (math.exp(LSs(s_, 0, lDs) - (1 - s_) * ks * h),
                  math.exp(LSs(s_, 0, lDs) - (1 - s_) * ks * h) * INFL(lDs) / h) for s_ in sg}
    sw = S.switched(a, a, h, Z, Y, theta, pieces=pcs, w=w, snap=(Tps, Csnap), J=int(__import__('os').environ.get('SWJ','0')))
    main_sw = sw['main']
    # remainder with per-term rates (mirrors switched.switched)
    Bl = a + S.DELTA; ETA = S.ETA
    fams = []
    p_edges = [zl] + list(pcs) + [yl]
    for i in range(len(p_edges) - 1):
        u0, u1 = p_edges[i], p_edges[i + 1]
        Hq_ = float(HM.harm(u0, u1).hi[0]); lC = (Bl - u0) / 2.0
        Hr = float(HM.harm(yl, lC).hi[0])
        fams.append(dict(coef=0.25, H1=Hq_, Q1l=u1, H2=Hr, Q2l=lC, A=yl, U=lC))
        fams.append(dict(coef=0.5, H1=Hq_, Q1l=u1, H2=Hr, Q2l=lC, A=lC, U=Bl - u0 - yl))
    lDD = (Bl - yl) / 2.0
    if Bl > 3 * yl:
        HD = float(HM.harm(yl, lDD).hi[0])
        fams.append(dict(coef=1.0 / 6 * (1 + 1e-15), H1=HD, Q1l=lDD, H2=HD, Q2l=lDD, A=yl, U=lDD))
        if Bl - 2 * yl > lDD:
            fams.append(dict(coef=0.5, H1=HD, Q1l=lDD, H2=HD, Q2l=lDD, A=lDD, U=Bl - 2 * yl))
    J0, J1 = EX.mellin_J(S.DELTA, 1.0)
    logpre = math.log(2.0 * a / v) - a / 2 + 1e-12
    rem = 0.0
    for fi, fm in enumerate(fams):
        As, Bs = EX.best_zero_sum(fm['A'], fm['U'], ETA, ks * h / 2)
        T0 = _up(As * J1 + Bs * J0); T1 = _up(As * J0)
        lsq = 0.5 * math.log(fm['H1'] * fm['H2'])
        Q1, Q2 = fm['Q1l'], fm['Q2l']
        coefs = {0.0: (0.0, 0.0),
                 0.5: (float(np.logaddexp(Q1 / 2, Q2 / 2)) + 1e-12 - 0.5 * math.log(2), max(Q1, Q2) / 2),
                 1.0: ((Q1 + Q2) / 2 - math.log(2), (Q1 + Q2) / 2)}
        for s in sg:
            lC = LSs(s, 0, lDs)
            lM = lC + math.log(INFL(lDs))
            cval, cgrow = coefs[s]
            base_rate = 0.5 - (1 - s) * (lDs / a) * ETAP - cgrow / a
            phis = PHI(s)
            for name, lv, kx in (('T0C', math.log(T0) + lC, 0), ('T1M', math.log(T1) + lM, 1)):
                val = fm['coef'] * math.exp(lv + cval + logpre + lsq) * (1 + 1e-9)
                rem += val
                add(f'rem f{fi} s{s} {name}', val, base_rate, 2 + phis + kx)
    assert __import__('os').environ.get('SWJ','0')!='0' or abs(rem - sw['rem']) <= 1e-6 * max(rem, 1e-30) + 1e-15, (rem, sw['rem'])
    endpoint = sw['endpoint']   # 2L e^{zsl-L}/v, nonincreasing
    # 1/v(L) <= lam/v(L1) * exp(2 rho(zl) + sum_{p>e^zl} g^2): absorb by a 1e-6 relative widening
    err_tot = sum(t['val'] for t in terms) * (1 + 1e-6)
    net = lower_main - half_main - sq - end - main_sw - endpoint - err_tot
    bad = [t for t in terms if t['a'] < t['k']]
    out = dict(L1=a, theta=theta, net=net, lower_main=lower_main, half_main=half_main, main_sw=main_sw,
               sq=sq, end=end, endpoint=endpoint, err_tot=err_tot, rem=rem, nterms=len(terms),
               min_margin=min(t['a'] - t['k'] for t in terms), bad=bad[:5])
    if verbose:
        for t in sorted(terms, key=lambda t: -t['val'])[:12]:
            print(t)
    return out


if __name__ == '__main__':
    a = float(sys.argv[1]); th = float(sys.argv[2])
    print(json.dumps(certify(a, th, verbose=True), default=float))
