"""Float model of the Lean `swHi` (SegmentReal.lean) for the per-segment combination.

  python3 swhi.py NN [NN ...]        # run from k2/ChenRay/Switched/Real

Reads the segment data from the Lean sources (OrdCert/OC, Packed/SegW, Mom/W, SegMass/S, Real/R) and
evaluates swHi(L) on a grid of L in [L1, Λ L1], for the envelope parameters (r, ℓ, nb) of explicit.py
(r ∈ {1/2,1,2,3}, ℓ ∈ {1/2,1,2,4}, nb = 4096), chosen per window by the smallest winE."""
import sys, re, math, json
import mpmath
from fractions import Fraction as Fr

ROOT = '../../'
F = 2 ** 64


def rd(p): return open(ROOT + p).read()


def qdef(src, name):
    m = re.search(r'^def ' + name + r' : ℚ := (\d+) / (\d+)', src, re.M)
    return Fr(int(m.group(1)), int(m.group(2)))


def fld(src, name):
    m = re.search(r'^\s+' + name + r' := ([^\n]+)', src, re.M)
    return m.group(1).strip()


def ratlit(s):
    s = s.strip()
    if '/' in s:
        a, b = s.split('/')
        return Fr(int(a), int(b))
    return Fr(int(s))


def ofchunks(txt):
    xs = [int(h, 16) for h in re.findall(r'0x[0-9a-f]+', txt)]
    v = 0
    for a in reversed(xs):
        v = a + 2 ** 8192 * v
    return v


def ylit(path, name):
    src = rd(path)
    i = src.index(f'def {name} : ℕ × ℕ :=')
    j = src.index('\n\n', i)
    body = src[i:j]
    parts = body.split('ofChunks')[1:]
    if parts:
        return ofchunks(parts[0]), ofchunks(parts[1])
    nums = re.findall(r'(\d+)', body.split(':=', 1)[1])
    return int(nums[0]), int(nums[1])


def yfin(mod_path, sub):
    src = rd(mod_path)
    y = re.search(r'^def Yfin : ℕ × ℕ := (Y\d+)', src, re.M).group(1)
    import glob
    for p in sorted(glob.glob(ROOT + sub + '/*.lean')):
        if f'def {y} : ℕ × ℕ :=' in open(p).read():
            return ylit(p[len(ROOT):], y)
    raise ValueError(y)


def slot(W, x, k): return (x >> (W * k)) % (2 ** W)


def oc_t0(oc):
    """The ordinary certificate's `t0` (a literal, or a `def t0` of a packed data namespace)."""
    t = fld(oc, 't0')
    if re.fullmatch(r'[\d /]+', t):
        return ratlit(t)
    ns, name = t.rsplit('.', 1)
    import glob
    for p in glob.glob(ROOT + 'Ray/Packed/*.lean'):
        src = open(p).read()
        if f'namespace {ns}\n' in src and re.search(r'^def ' + name + r' : ℚ', src, re.M):
            return qdef(src, name)
    raise ValueError(t)


def seg(nn):
    oc = rd(f'Ray/OrdCert/OC{nn}.lean')
    S = dict(L1=ratlit(fld(oc, 'L1')), Lam=ratlit(fld(oc, 'Λ')), Z=int(fld(oc, 'Z')), Yc=int(fld(oc, 'Yc')),
             vs=ratlit(fld(oc, 'vs')), ordLo=qdef(oc, 'ordLo'))
    pk = rd(f'Ray/Packed/RealSegW{nn}.lean')
    S['t0'] = oc_t0(oc)
    S['v'] = S['t0'] * S['vs']
    Zw = int(re.search(r'^def Z : ℕ := (\d+)', pk, re.M).group(1)); zl = qdef(pk, 'zl')
    try:
        R = rd(f'Switched/Real/R{nn}.lean')
        K = int(re.search(r'^def K : ℤ := (\d+)', R, re.M).group(1))
    except FileNotFoundError:   # no fixed-level R file: the capacity as gen_real_sw.py
        nv = lambda p: int(re.search(r'^def n : ℕ := (\d+)', rd(p), re.M).group(1))
        K = min([nv(f'Ray/Packed/SegW{nn}/C0.lean')] + [nv(f'Ray/Mom/W{nn}{s}/I.lean') for s in ('s0', 'sh', 's1')]) - 1
    Yp = yfin(f'Ray/Packed/SegW{nn}.lean', f'Ray/Packed/SegW{nn}')
    Tg = Fr(slot(96, Yp[0], K), 2 ** 40)
    Ms = {}
    for s in ('s0', 'sh', 's1'):
        ms = rd(f'Ray/Mom/W{nn}{s}.lean')
        W = int(re.search(r'slot (\d+) \(if ε', ms).group(1))
        al = qdef(ms, 'alpha')
        Ym = yfin(f'Ray/Mom/W{nn}{s}.lean', f'Ray/Mom/W{nn}{s}')
        Ms[s] = mpmath.exp(mpmath.mpf(float(al)) * K) * slot(W, Ym[0], K) / 2 ** 40
    sm = rd(f'Switched/SegMass/S{nn}.lean')
    m = re.search(r'def d : SegData := ⟨(\d+), (\d+), (\d+), (\d+),\s*\[([\d, ]+)\], (\d+)⟩', sm)
    d = dict(L0=int(m.group(1)), L1=int(m.group(2)), hg=int(m.group(3)), y=int(m.group(4)),
             es=[int(x) for x in m.group(5).split(',')], MN=int(m.group(6)))
    aw = zl / (Zw * (1 - Fr(1, 2000)))
    return dict(S=S, Zw=Zw, zl=zl, K=K, Tg=Tg, M0=Ms['s0'], MH=Ms['sh'], M1=Ms['s1'], INFL=float(aw) * K, d=d)


# ---- the Lean functions (floats) ----
def edgeU(e, L): return math.ceil(e / F * L * 100000)
def bUof(L): return math.ceil(L * 100000) + 1


def famWindows(pairs, yU, bU):
    med = []
    for lU, rU in pairs:
        med += [(4, lU, rU, yU, (bU - lU) // 2, yU, (bU - lU) // 2),
                (2, lU, rU, yU, (bU - lU) // 2, (bU - lU) // 2, bU - lU - yU)]
    if 3 * yU + 1 <= bU:
        med += [(6, yU, (bU - yU) // 2, yU, (bU - yU) // 2, yU, (bU - yU) // 2),
                (2, yU, (bU - yU) // 2, yU, (bU - yU) // 2, (bU - yU) // 2, bU - 2 * yU)]
    return med


def segWins(y, es, L):
    us = [edgeU(e, L) for e in es]
    return famWindows(list(zip(us, us[1:])), edgeU(y, L), bUof(L))


def harmErrHi(u, v):
    return 199 / 5000 * ((3 * u + 6) * math.exp(-u / 2) - (v + 6) * math.exp(-v / 2)) + 6 / (u * math.exp(u))


def harmErrLo(u, v):
    return harmErrHi(u, v) + 0.148 * (math.exp(-u / 2) - math.exp(-v / 2)) + 2 * (10 + v / 3) * math.exp(-u)


def winHErr(u, v):
    return min(harmErrHi(u, v), min(3 / 25 * u * math.exp(-u / 2) + 3 / 25 * v * math.exp(-v / 2),
                                    1 / 25 * (u * math.exp(-u / 2) + v * math.exp(-v / 2) + (v - u) * (u + 1) * math.exp(-u / 2))))


def winH(u, v): return math.log(v / u) + winHErr(u, v) if u <= v else 0.0


def RVexpr(lz, ls, b):
    return math.exp(-(math.log(ls / lz) - harmErrLo(lz, ls))) * math.exp((b / lz) * (math.exp(-lz) / (1 - 2 * math.exp(-lz))))


def cfac(al, x): return (al ** 2 + x ** 2) / (2 * al)


def windowIntegral(a, b, wl, wh):
    return math.log(b / a) + ((b + wh) / wh) * math.log((b + wh) / b) - ((a - wl) / wl) * math.log(a / (a - wl))


def winK2(a, b, w):
    return ((1 / (a - w) + 1 / a) / w + (1 / b + 1 / (b + w)) / w) + \
        ((a - w) * (1 / (a - w) ** 2 - 1 / a ** 2) / w + (1 / a ** 2 - 1 / b ** 2) + (b + w) * (1 / b ** 2 - 1 / (b + w) ** 2) / w)


def TFE(a, b, wl, wh, xi):
    zero = windowIntegral(a, b, wl, wh)
    if xi <= 0: return zero
    lo = a - wl; hi = b + wh
    first = (2 / a) / xi
    jumps = (1 / lo + 1 / a) / wl + (1 / b + 1 / hi) / wh
    var = lo * (1 / lo ** 2 - 1 / a ** 2) / wl + (1 / a ** 2 - 1 / b ** 2) + hi * (1 / b ** 2 - 1 / hi ** 2) / wh
    second = (jumps + var) / xi ** 2
    pieces = (min(1 / a, (2 / (wl * lo)) / xi) + min(1 / b, (2 * hi / (wh * b ** 2)) / xi) +
              min(1 / a - 1 / b, (2 / a ** 2) / xi)) / xi
    return min(min(zero, min(first, second)), pieces)


def envAB(a, b, w, al, r, l, nb):
    c1 = 2 * cfac(al, l / 2)
    sA = sB = 0.0
    for n in range(nb):
        t = TFE(a, b, w, w, r + n * l)
        sA += c1 * t
        sB += c1 * t * math.log(1 + (r + (n + 0.5) * l) / 4)
    X = r + (nb - 1) * l
    k2 = winK2(a, b, w)
    A = windowIntegral(a, b, w, w) * cfac(al, r) + sA + (c1 / l) * k2 / X
    B = sB + (c1 / l) * k2 * ((math.log(X) + 1) / X + (1 + l / 2) / (2 * X ** 2))
    return A, B


def sqH(u, v):
    return math.log(v / u) + min(3 / 25 * u * math.exp(-u / 2) + 3 / 25 * v * math.exp(-v / 2),
                                 1 / 25 * (u * math.exp(-u / 2) + v * math.exp(-v / 2) + (v - u) * (u + 1) * math.exp(-u / 2)))


def ppTail(lo):
    s = 0.0
    for k in range(3, 101):
        X = max(2.0, math.exp(lo / k))
        s += (1 / k) * (X ** (-k / 2) + X ** (1 - k / 2) / (k / 2 - 1))
    return s + 4 / 2 ** 50


def envExt(a, b, w, bCell):
    return windowIntegral(a, b, w, w) * (math.exp(-(a - w) / 2) / (1 - math.exp(-2 * (a - w)))) + \
        bCell * (math.exp(-(a - w) / 2) / (a - w)) + 0.5 * sqH((a - w) / 2, (b + w) / 2) + ppTail(a - w)


G07 = 7321177324987859630 / 10 ** 18
km0 = 5 / 3 + math.log(2000)
km1 = (2 / 3) * math.log(5) + (math.log(2000) ** 2 / 2 + 4 * (1 - 1 / 2000)) + math.log(2000) + 1 + 2 / 2000
SCALE = math.exp(3 / 2000)

_envcache = {}


def env(sLoU, sHiU, bCell, r, l, nb):
    key = (sLoU, sHiU, r, l, nb)
    if key not in _envcache:
        _envcache[key] = envAB(sLoU / 1e5, sHiU / 1e5, 0.01, 0.7, r, l, nb)
    A, B = _envcache[key]
    a, b = sLoU / 1e5, sHiU / 1e5
    sE = max(0.0, A)
    cE = max(0.0, A * G07 + B + envExt(a, b, 0.01, bCell))
    return cE, sE


def winE(HQ, qHi, HR, rHi, cE, sE, fE, M0, MH, M1, INFL):
    q0 = mpmath.sqrt(HQ); qh = mpmath.sqrt(HQ * qHi / 2); r0 = mpmath.sqrt(HR); rh = mpmath.sqrt(HR * rHi / 2)
    mass = q0 * r0 * M0 + (qh * r0 + q0 * rh) * MH + qh * rh * M1
    return ((km0 * cE + km1 * fE) * mass + (km0 * sE) * (INFL * mass)) * SCALE / mpmath.pi


GRID = [(r, l) for r in (0.5, 1.0, 2.0, 3.0) for l in (0.5, 1.0, 2.0, 4.0)]


def swHi(D, L, nb=4096, params=None):
    S = D['S']; d = D['d']
    a = float(S['L1']); b = float(S['Lam'] * S['L1']); v = float(S['v'])
    Zc = math.ceil(math.exp(S['Z'] * L / 4536)) - 1
    lz = math.log(Zc); ls = D['Zw'] * a / 4536
    T1 = (2 * b / v) * math.exp(ls - a)
    E = math.exp(edgeU(d['es'][0], L) / 1e5)
    T2 = (1 + float(D['Tg'])) * ((E - 1) / (E - 2)) * RVexpr(lz, ls, b) * (d['MN'] / F ** 3)
    tot = 0.0; ch = []
    for i, w in enumerate(segWins(d['y'], d['es'], L)):
        fd, qL, qH, rL, rH, sL, sH = w
        HQ = winH(qL / 1e5, qH / 1e5); HR = winH(rL / 1e5, rH / 1e5)
        best = None
        for (r, l) in ([params[i]] if params else GRID):
            cE, sE = env(sL, sH, b, r, l, nb)
            val = winE(HQ, math.exp(qH / 1e5), HR, math.exp(rH / 1e5), cE, sE, sE, D['M0'], D['MH'], D['M1'], D['INFL'])
            if best is None or val < best[0]: best = (val, (r, l))
        tot += best[0] / fd; ch.append(best[1])
    T3 = (2 * a * math.exp(-a / 2) / v) * tot
    return dict(T1=T1, T2=T2, T3=T3, swHi=T1 + T2 + T3, params=ch)


if __name__ == '__main__':
    nb = 4096
    for nn in sys.argv[1:]:
        D = seg(nn)
        S = D['S']
        a = float(S['L1']); b = float(S['Lam'] * S['L1'])
        r0 = swHi(D, a, nb)
        rows = [r0] + [swHi(D, a + (b - a) * t, nb, r0['params']) for t in (0.25, 0.5, 0.75, 1.0)]
        mx = max(rows, key=lambda r: r['swHi'])
        print(json.dumps(dict(seg=nn, ordLo=float(S['ordLo']), T1=mx['T1'], T2=mx['T2'], T3a=r0['T3'], T3max=mx['T3'],
                              swHi_max=mx['swHi'], net=float(S['ordLo']) - mx['swHi'],
                              Tg=float(D['Tg']), K=D['K'])), flush=True)


# ---- the box majorant over a piece L ∈ [a', b'] (what the Lean certificate bounds) ----
def cdivU(e, L): return math.ceil(e / F * L * 100000)


def win_boxes(d, a, b):
    """For each window, the intervals of its 6 U-fields over L ∈ [a, b]."""
    es = d['es']
    eu = [(cdivU(e, a), cdivU(e, b)) for e in es]
    yU = (cdivU(d['y'], a), cdivU(d['y'], b))
    bU = (math.ceil(a * 1e5) + 1, math.ceil(b * 1e5) + 1)
    assert 3 * yU[1] + 1 <= bU[0]
    hb = lambda l: ((bU[0] - l[1]) // 2, (bU[1] - l[0]) // 2)
    out = []
    for (l, r) in zip(eu, eu[1:]):
        h = hb(l)
        out.append((4, l, r, yU, h, yU, h))
        out.append((2, l, r, yU, h, h, (bU[0] - l[1] - yU[1], bU[1] - l[0] - yU[0])))
    hD = ((bU[0] - yU[1]) // 2, (bU[1] - yU[0]) // 2)
    out.append((6, yU, hD, yU, hD, yU, hD))
    out.append((2, yU, hD, yU, hD, hD, (bU[0] - 2 * yU[1], bU[1] - 2 * yU[0])))
    return out


def winH_box(uI, vI):
    uL = uI[0] / 1e5; vH = vI[1] / 1e5
    return math.log(vH / uL) + 6 / 25 * uL * math.exp(-uL / 2)


def env_box(AI, BI, bCell, r, l, nb, w=0.01, al=0.7):
    AL = AI[0] / 1e5; BL = BI[0] / 1e5; BH = BI[1] / 1e5
    W0 = math.log((BH + w) / (AL - w))
    K2 = (1 / (AL - w) + 1 / AL) / w + (1 / BL + 1 / (BL + w)) / w + 2 / ((AL - w) * AL) + 1 / AL ** 2 + 2 / BL ** 2
    c1 = 2 * cfac(al, l / 2)
    sA = sB = 0.0
    for n in range(nb):
        xi = r + n * l
        m = min(W0, 2 / (AL * xi), K2 / xi ** 2)
        sA += c1 * m; sB += c1 * m * math.log(1 + (r + (n + 0.5) * l) / 4)
    X = r + (nb - 1) * l
    A = W0 * cfac(al, r) + sA + (c1 / l) * K2 / X
    B = sB + (c1 / l) * K2 * ((math.log(X) + 1) / X + (1 + l / 2) / (2 * X ** 2))
    lo = AL - w
    ext = W0 * math.exp(-lo / 2) / (1 - math.exp(-2 * lo)) + bCell * math.exp(-lo / 2) / lo + \
        0.5 * (math.log(((BH + w) / 2) / (lo / 2)) + 6 / 25 * (lo / 2) * math.exp(-lo / 4)) + ppTail(lo)
    return max(0.0, A * G07 + B + ext), max(0.0, A)


def swHi_box(D, a, b, nbf=lambda l: math.ceil(256 / l), params=None):
    S = D['S']; d = D['d']; v = float(S['v'])
    Zo = S['Z']; Zw = D['Zw']; bS = float(S['Lam'] * S['L1'])
    lsU = Zw * b / 4536 - 1e-3
    T1 = (2 * b / v) * mpmath.exp(lsU - a)
    lzL = Zo * a / 4536 - 1e-6
    hErr = 199 / 5000 * (3 * lzL + 6) * mpmath.exp(-lzL / 2) + 6 * mpmath.exp(-lzL) / lzL + 0.148 * mpmath.exp(-lzL / 2) + \
        2 * (10 + lsU / 3) * mpmath.exp(-lzL)
    RV = (Zo * a / (Zw * a - 4.536)) * mpmath.exp(hErr) * mpmath.exp((b / lzL) * mpmath.exp(-lzL) / (1 - 2 * mpmath.exp(-lzL)))
    El = mpmath.exp(cdivU(d['es'][0], a) / 1e5)
    T2 = (1 + float(D['Tg'])) * (1 + 1 / (El - 2)) * RV * (d['MN'] / F ** 3)
    tot = 0.0; ch = []
    for i, (fd, qI, qH, rI, rH, sI, sH) in enumerate(win_boxes(d, a, b)):
        HQ = winH_box(qI, qH); HR = winH_box(rI, rH)
        best = None
        for (r, l) in ([params[i]] if params else GRID):
            cE, sE = env_box(sI, sH, b, r, l, nbf(l))
            val = winE(HQ, mpmath.exp(qH[1] / 1e5), HR, mpmath.exp(rH[1] / 1e5), cE, sE, sE, D['M0'], D['MH'], D['M1'], D['INFL'])
            if best is None or val < best[0]: best = (val, (r, l))
        tot += best[0] / fd; ch.append(best[1])
    T3 = (2 * a * mpmath.exp(-a / 2) / v) * tot
    return dict(T1=T1, T2=T2, T3=T3, swHi=T1 + T2 + T3, params=ch)
