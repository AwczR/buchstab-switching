"""Scale-covariant ordinary certificate of a ray segment: writes ChenRay/Ray/OrdCert/OC<NN>.lean
(the `OrdCertS` form, `ChenRay/Errors/SegmentS.lean`).

    python3 gen_ordcert_s.py NN [--data K2DIR] [--out OUTDIR] [--chain JSONL] [--base B] [--dry]

As `gen_ordcert.py`, but the moments are bounded at the `N`-relative scaling `α_N = log N / c0`,
`c0 = 4536 (1 - 1/2000)`: two σ = 0 moment DPs, at the bottom (`S<NN>b0`, `α = L1/c0`) and the top
(`S<NN>s0`, `α = Λ L1/c0`) of the segment, give `Mom ≤ e^{α_N K} (slot_b + slot_t)/2^40`
(`segM_interp`), and `e^{α_N K} ≤ e^{ρ log N}` with `ρ = m/3024 ≥ K/c0`. The GRH remainders are
then `e^{-(1/2 - ρ) L}`-small and are evaluated at `L1` through `u = e^{-L1/3024}`:
`Elo = 2 Mlo/v · u^{1512 - mlo} (max(3127/500, 43/80 ρ L1) + L1/800)` and, per q-bin,
`Ebin = 2 Sbin Mp/v · u^{n} (max(3127/500, 43/80 ρ L1) + (43/80 (j+1)/1512 + 1/800) L1)` with
`n = 1512 - 2(j+1) - m`, chosen nondecreasing along the bins (a cursor walk in the kernel check).
Without this, `α = Λ L1/c0` costs a factor `Λ` in the exponent, fatal for `Λ ≥ 1.09`.
"""
import os, sys, json, math, argparse
from fractions import Fraction as Q
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_ordcert as G
from gen_ordcert import slot, ceil_q, rd_up, rd_dn, tay, ln_up, xp, fl, ODDP, q

C0 = Q(4536 * 1999, 2000)


def m_of(K):
    """least m with K/c0 <= m/3024, i.e. 4000 K <= 5997 m"""
    return -((-4000 * K) // 5997)


def build(k2, nn, row):
    m = G.mass(k2, nn); o = G.mom(k2, nn, 's0'); ob = G.mom(k2, nn, 'b0')
    if o is None or ob is None: raise SystemExit(f'no σ=0 moment data (s0 and b0) for segment {nn}')
    for x in (o, ob):
        assert x['t0'] == m['t0'] and x['zl'] == m['zl'] and x['Z'] == m['Z'], 'mass/moment mismatch'
        assert [p for _, p in x['js']] == ODDP
    L1 = Q(repr(row['L1'])); Lam = Q(repr(row['Lam']))
    assert ob['alpha'] == L1 / C0 and o['alpha'] == Lam * L1 / C0
    Z = m['Z']; assert Z % 3 == 0; jlo = Z // 3
    Yc = int(math.floor(row['yf'] * 1512 + 1e-9))
    zl, t0 = m['zl'], m['t0']
    assert Z * Lam * L1 / 4536 <= zl and 20 <= Z * L1 / 4536 and L1 >= Q(4283, 100)
    prod = Q(1)
    for p in ODDP: prod *= Q(p - 2, p - 1)
    vs = rd_dn(prod, 64)
    vQ = t0 * vs
    aLo = rd_dn(L1 / C0, 40)
    E = rd_dn(tay(aLo, 30), 64)
    for j, p in o['js']:
        assert p <= E ** j, ('slack', j, p)
        assert Q(j - 1) <= 2 * t0 * Z and j <= Z + 1
    nM, nO = m['n'], min(o['n'], ob['n'])
    lv = math.log(float(vQ)); L = float(L1); lu = L / 3024
    def Tlo(K): return slot(96, m['Y'][1], K) / 2 ** 40
    def Tup(K): return slot(96, m['Y'][0], K) / 2 ** 40
    def Mq(eps, K):   # (slot_b + slot_t) / 2^40, exact
        i = 0 if eps else 1
        return Q(slot(ob['W'], ob['Y'][i], K) + slot(o['W'], o['Y'][i], K), 2 ** 40)
    def lMq(eps, K):
        v = Mq(eps, K); return -1e300 if v == 0 else math.log(v.numerator) - math.log(v.denominator)
    Kmax = min(nM, nO) - 1
    # lower capacity
    best = None
    for K in range(Z + 1, Kmax + 1):
        mm = m_of(K)
        if (1512 - mm) * L < 3024: break
        rho = mm / 3024
        e = 2 * xp(lMq(False, K) - lv - (1512 - mm) * lu) * (max(6.254, 43 / 80 * rho * L) + L / 800)
        val = 1 - Tlo(K) - e
        if best is None or val > best[0]: best = (val, K)
    Klo = best[1]; mlo = m_of(Klo)
    def sb(j):
        A = j * L / 1512; B = (j + 1) * L / 1512
        return math.log((j + 1) / j) + (A * math.exp(-A / 2) + B * math.exp(-B / 2) + L / 1512 * (A + 1) * math.exp(-A / 2)) / 25
    def bin_val(j, K, n):
        s = sb(j); hb = s / (1 - math.exp(-j * L / 1512)); mb = 1512 - 2 * (j + 1) - n
        e = 2 * s * xp(lMq(True, K) - lv - n * lu) * (max(6.254, 43 / 80 * mb / 3024 * L) + (43 / 80 * (j + 1) / 1512 + 1 / 800) * L)
        return hb * (1 + Tup(K)) + e
    def best_bin(j, nmin=0):
        bb = None
        for K in range(Z + 1, Kmax + 1):
            n = 1512 - 2 * (j + 1) - m_of(K)
            if n * L < 3024 or n < nmin: break
            v = bin_val(j, K, n)
            if bb is None or v < bb[0]: bb = (v, K, n)
        return bb
    # per-bin optimum, then nondecreasing n (lower n on the earlier bins: m grows, K fixed)
    raw = [(j,) + best_bin(j)[1:] for j in range(jlo, Yc)]
    ns = [r[2] for r in raw]
    for i in range(len(ns) - 2, -1, -1): ns[i] = min(ns[i], ns[i + 1])
    binK = [(j, K, n) for (j, K, _), n in zip(raw, ns)]
    for i in range(1, len(binK)): assert binK[i][2] >= binK[i - 1][2]
    Tm = Q(slot(96, m['Y'][1], Klo), 2 ** 40); Mlo = Mq(False, Klo)
    bins = [dict(j=j, K=K, R=Q(1512 - 2 * (j + 1) - n, 3024), Tp=Q(slot(96, m['Y'][0], K), 2 ** 40),
                 Mp=Mq(True, K), n=n) for j, K, n in binK]
    for b in bins: assert 4000 * b['K'] <= 5997 * 3024 * b['R'] and b['n'] * L1 >= 3024
    # u = exp(-L1/3024) <= ub; powers
    x = L1 / 3024
    ub = Q(ceil_q(Q(2 ** 64) / tay(x, 16)), 2 ** 64)
    assert 1 / ub <= tay(x, 16)
    pwE = [(1, 0)]; pw = [Q(1)]
    for _ in range(1512):
        t = ub * pw[-1]
        e = 80 + max(0, -math.floor(math.log2(t.numerator) - math.log2(t.denominator)))
        nn_ = ceil_q(t * 2 ** e)
        pwE.append((nn_, e)); pw.append(Q(nn_, 2 ** e))
    P = lambda k: pw[k] if k < len(pw) else Q(0)
    def sbin_up(j):
        return ln_up(j) + Q(1, 25) * ((j * L1 / 1512) * P(j) + ((j + 1) * L1 / 1512) * P(j + 1) +
                                      (L1 / 1512) * ((j * L1 / 1512) + 1) * P(j))
    hT = []; eT = []
    for b in bins:
        j = b['j']
        assert j >= 1 and P(2 * j) < 1 and Q(j + 1, j) <= tay(ln_up(j), 6) and 3 * (j + 1) <= 1512
        su = sbin_up(j)
        hT.append(rd_up(su / (1 - P(2 * j)) * (1 + b['Tp'])))
        eT.append(rd_up(2 * su * b['Mp'] / vQ * (P(b['n']) *
                  (max(Q(3127, 500), Q(43, 80) * b['R'] * L1) + (Q(43, 80) * (Q(j + 1) / 1512) + Q(1, 800)) * L1))))
    Rlo = Q(mlo, 3024)
    assert 4000 * Klo <= 5997 * mlo and (1512 - mlo) * L1 >= 3024
    elo = 2 * Mlo / vQ * (P(1512 - mlo) * (max(Q(3127, 500), Q(43, 80) * Rlo * L1) + Q(1, 800) * L1))
    assert P(2 * jlo) < Q(1, 2)
    sq = L1 / (2 * vQ * (1 / P(2 * jlo) - 2))
    end = 6 * L1 / vQ * P(1512)
    net = (1 - Tm) - Q(1, 2) * sum(hT) - sq - end - (elo + Q(1, 2) * sum(eT))
    ordLo = rd_dn(net, 40)
    info = dict(seg=nn, L1=row['L1'], Lam=row['Lam'], Klo=Klo, ordLo=fl(ordLo),
                lowerMain=fl(1 - Tm), halfMain=fl(sum(hT) / 2), errOrd=fl(elo + sum(eT) / 2),
                sqT=fl(sq), endT=fl(end),
                py_lower=row['lower'], py_half=row['half'], py_err=row['err'], py_rem=row['rem'],
                py_ord=row['lower'] - row['half'] - (row['err'] - row['rem']), py_net=row['net'])
    return dict(L1=L1, Lam=Lam, Z=Z, jlo=jlo, Yc=Yc, vs=vs, Klo=Klo, Rlo=Rlo, Tm=Tm, Mlo=Mlo,
                bins=bins, ub=ub, pwE=pwE, ordLo=ordLo, aLo=aLo, E=E, m=m, o=o, ob=ob, info=info)


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('seg', nargs='+')
    ap.add_argument('--data', default=G.K2DEF)
    ap.add_argument('--out', default=os.path.join(G.K2DEF, 'ChenRay/Ray/OrdCert'))
    ap.add_argument('--chain', default='/mnt/project-files/ray-analysis/code/dponly_chain_357_up.jsonl')
    ap.add_argument('--base', type=int, default=34)
    ap.add_argument('--dry', action='store_true')
    a = ap.parse_args()
    rows = [json.loads(l) for l in open(a.chain)]
    os.makedirs(a.out, exist_ok=True)
    for s in a.seg:
        nn = '%02d' % int(s)
        c = build(a.data, nn, rows[int(s) - a.base])
        if not a.dry:
            import gen_ordcert_s_lean as GL
            open(os.path.join(a.out, f'OC{nn}.lean'), 'w').write(GL.lean(nn, c))
        print(json.dumps(c['info']), flush=True)
