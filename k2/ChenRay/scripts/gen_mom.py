"""Scaled support-moment DP data for a ChenRay segment (Lean semantics: Rosser/PackedMS,
realisation: Rosser/RealiseMom). All bounds are exact rationals, rounded outward.

Items (applied in this order): odd primes p <= P1 ascending, single deterministic items of cost
j(p) (least j with p <= e^{j h1}, h1 = L1/K0), weight u = p^{-sigma}; then label cells
c = a+1..Z (cost c), each a group of scaled weight sum <= m_c = log1p_up(hi/lo - 1),
hi = c/Z, lo = max((c-1)/Z, t0), and unscaled weight sum <= m_c r^c.
Scaling: alpha = (1-sigma) Lam L1 / (K0 (1-eta)); q >= e^{-alpha} (1/q <= Taylor_8(alpha)),
r >= e^{alpha} (r (1-alpha/64)^64 >= 1).
Singles: c_u >= p^{-sigma} (c_u^2 p^{2 sigma} >= 1), scaled bound c_u q^j.
Optional ALAM (default Lam): the scaling uses alpha = (1-sigma) ALAM L1 / (K0 (1-eta)) while t0 (the cells)
stays that of the whole segment [L1, Lam L1]; ALAM = 1 gives the bottom-end DP used by the
scale-covariant ordinary certificate (`OrdCertS`).
There is no log-bin width here: costs are in units h1 = L1/K0 fixed by the Lean mass/label structure,
and the slot count n = K + 1 does not grow with L1 (the Python moment DP's hg has no counterpart).
Usage: gen_mom.py L1 Lam zf k2sigma K out.json [ALAM]   (k2sigma = 2 sigma in {0,1,2})"""
import sys, math, json
from fractions import Fraction as Fr
sys.path.insert(0, '/home/claude/indep'); sys.path.insert(0, '/mnt/project-files/ray-analysis/code')
import primes as PR, hybmass as HB
S = 40
K0 = 4536; P1 = 3000; ETA = Fr(1, 2000)
DEN = 10 ** 15


def up(x):
    """rational >= x (Fraction), denominator DEN"""
    return Fr(-((-x.numerator * DEN) // x.denominator), DEN)


def thr(eps, r, j):
    if r == 0: return 0
    if eps: return (2 * ((r - 1) // 2) + 3) * j + 1
    return 0 if r == 1 else (2 * (r // 2) + 2) * j + 1


def nmin(j, n):
    N = 2
    while thr(True, N, j) < n or thr(False, N, j) < n: N += 1
    return N


def cdiv(a, b): return -(-a // b)


def tay(x, N):
    s = Fr(0); t = Fr(1)
    for k in range(N):
        s += t; t = t * x / (k + 1)
    return s


def log1p_up(x): return x - x * x / 2 + x ** 3 / 3


def isqrt_up_inv(p):
    """rational c >= p^{-1/2}"""
    c = up(Fr(1) / Fr(math.isqrt(p * 10 ** 30), 10 ** 15))
    while c * c * p < 1: c += Fr(1, DEN)
    return c


def main():
    L1 = Fr(sys.argv[1]); Lam = Fr(sys.argv[2]); zf = float(sys.argv[3]); k2s = int(sys.argv[4]); K = int(sys.argv[5])
    sig = Fr(k2s, 2)
    n = K + 1
    alam = Fr(sys.argv[7]) if len(sys.argv) > 7 else Lam
    alpha = (1 - sig) * alam * L1 / (K0 * (1 - ETA))
    h1 = float(L1) / K0
    Z = int(math.floor(zf * 1512)) * (K0 // 1512)
    q = up(1 / tay(alpha, 8)) if alpha > 0 else Fr(1)
    assert 1 <= q * tay(alpha, 8)
    r = up(1 / (1 - alpha / 64) ** 64) if alpha > 0 else Fr(1)
    assert 1 <= r * (1 - alpha / 64) ** 64
    P, G = PR.table()
    steps = []
    import numpy as np
    from ival import I
    n1 = int(np.searchsorted(P, P1, 'right'))
    jj = np.arange(int(math.log(P1) / h1) + 3, dtype=float)
    Blo = I(jj * h1, jj * h1).exp().lo
    for i in range(n1):
        p = int(P[i]); j = int(np.searchsorted(Blo, p, side='left'))
        cu = Fr(1) if k2s == 0 else (Fr(1, p) if k2s == 2 else isqrt_up_inv(p))
        assert cu * cu * p ** k2s >= 1
        mt = up(cu * q ** j)
        N = nmin(j, n)
        E = [2 ** S, cdiv(2 ** S * mt.numerator, mt.denominator)]
        IP = cdiv(2 ** S * cu.numerator, cu.denominator)
        steps.append(dict(kind='single', p=p, j=j, N=N, E=E, IP=IP, mt=[mt.numerator, mt.denominator], c=[cu.numerator, cu.denominator]))
    t0 = Fr(HB.t0_bounds(float(P1), Z * h1, Z * h1 * float(Lam))[0])
    for c in range(1, Z + 1):
        hi = Fr(c, Z); lo = max(Fr(c - 1, Z), t0)
        if hi <= lo: continue
        m = up(log1p_up(hi / lo - 1))
        cu = up(m * r ** c)
        N = nmin(c, n)
        E = []; e = Fr(1)
        for k in range(N):
            E.append(cdiv(2 ** S * e.numerator, e.denominator)); e = e * m / (k + 1)
        while E and E[-1] == 0: E.pop()
        IP = cdiv(2 ** S * cu.numerator, cu.denominator)
        steps.append(dict(kind='cell', c=c, j=c, N=N, E=E, IP=IP, mt=[m.numerator, m.denominator], cu=[cu.numerator, cu.denominator]))
    y = [2 ** S]
    for k in range(1, n): y.append(cdiv(y[-1] * q.numerator, q.denominator))
    Yt, Yf = y[:], y[:]
    for st in steps:
        j, N, E, IP = st['j'], st['N'], st['E'], st['IP']
        Eg = lambda k: E[k] if k < len(E) else 0
        nt, nf = [0] * n, [0] * n
        for eps, out in ((True, nt), (False, nf)):
            for k in range(n):
                if (not eps) and k < j and N >= 2:
                    num = Eg(0) * Yf[k] + IP * Yt[0]
                else:
                    num = 0
                    for rr in range(N):
                        if thr(eps, rr, j) > k: break
                        src = Yt if (rr % 2 == 0) == eps else Yf
                        num += Eg(rr) * src[k - rr * j]
                out[k] = cdiv(num, 2 ** S)
        Yt, Yf = nt, nf
    bits = max(max(Yt), max(Yf)).bit_length()
    af = float(alpha)
    lt = math.log(Yt[K] / 2 ** S) + af * K
    lf = math.log(Yf[K] / 2 ** S) + af * K
    out = dict(L1=str(L1), Lam=str(Lam), alam=str(alam), zf=zf, sigma=str(sig), k2s=k2s, K=K, s=S, Z=Z,
               alpha=[alpha.numerator, alpha.denominator], q=[q.numerator, q.denominator],
               r=[r.numerator, r.denominator], t0=[t0.numerator, t0.denominator],
               a=min(s['c'] for s in steps if s['kind'] == 'cell') - 1, nS=n1,
               steps=steps, maxbits=bits, logMt=lt, logMf=lf)
    json.dump(out, open(sys.argv[6], 'w'))
    print(f"steps={len(steps)} maxbits={bits} logM(true,K)={lt:.4f} logM(false,K)={lf:.4f}")


main()
