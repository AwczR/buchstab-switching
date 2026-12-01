"""Scaled support-moment DP data for a ChenRay segment (Lean semantics: Rosser/PackedMS).

Items (applied in this order): odd primes p <= P1 ascending, each a single deterministic item of
cost j(p) = least j with p <= e^{j h1}, h1 = L1/K0, weight u = p^{-sigma}; then label cells
c = 1..Z (cost c), a group of total scaled weight <= m_c = log(hi/lo), hi = c/Z,
lo = max((c-1)/Z, t0_lo), unscaled weight <= e^{alpha c} m_c.
Scaling: T~(k) = e^{-alpha k} T(k), alpha = (1-sigma) Lam L1 / (K0 (1-eta)).
Coefficients at scale 2^s: E_0 = 2^s, single E_1 >= 2^s u e^{-alpha j}, group E_r >= 2^s m^r/r!,
clamp IP >= 2^s * (unscaled weight). Initial table y0(0) = 2^s, y0(k+1) = ceil(y0(k) qn/qd),
qn/qd >= e^{-alpha}. Rationals are rounded outward with Fraction.
Usage: gen_mom.py L1 Lam zf sigma K out.json"""
import sys, math, json
from fractions import Fraction as Fr
sys.path.insert(0, '/home/claude/indep'); sys.path.insert(0, '/mnt/project-files/ray-analysis/code')
import primes as PR, hybmass as HB
S = 40
K0 = 4536; P1 = 3000; ETA = Fr(1, 2000)

def up_frac(x, den=10**12):
    """rational >= x (float x, outward)"""
    return Fr(math.ceil(x * den * (1 + 1e-12)) + 1, den)

def thr(eps, r, j):
    if r == 0: return 0
    if eps: return (2 * ((r - 1) // 2) + 3) * j + 1
    return 0 if r == 1 else (2 * (r // 2) + 2) * j + 1

def nmin(j, n):
    N = 2
    while thr(True, N, j) < n or thr(False, N, j) < n: N += 1
    return N

def ceil_div(a, b): return -(-a // b)

def main():
    L1 = Fr(sys.argv[1]); Lam = Fr(sys.argv[2]); zf = float(sys.argv[3]); sig = Fr(sys.argv[4]); K = int(sys.argv[5])
    n = K + 1
    alpha = (1 - sig) * Lam * L1 / (K0 * (1 - ETA))
    af = float(alpha)
    h1 = float(L1) / K0
    Z = int(math.floor(zf * 1512)) * (K0 // 1512)
    P, G = PR.table()
    steps = []
    # small primes
    import numpy as np
    n1 = int(np.searchsorted(P, P1, 'right'))
    for i in range(n1):
        p = int(P[i]); j = int(math.ceil(math.log(p) / h1 - 1e-9))
        while math.exp(j * h1) < p: j += 1
        u = up_frac(p ** (-float(sig)))
        ut = up_frac(float(u) * math.exp(-af * j))
        N = nmin(j, n)
        E = [2 ** S, ceil_div(2 ** S * ut.numerator, ut.denominator)] + [0] * (N - 2)
        IP = ceil_div(2 ** S * u.numerator, u.denominator)
        steps.append(dict(kind='single', p=p, j=j, N=N, E=E, IP=IP, mt=[ut.numerator, ut.denominator], c=[u.numerator, u.denominator]))
    t0_lo, t0_hi = HB.t0_bounds(float(P1), Z * h1, Z * h1 * float(Lam))
    for c in range(1, Z + 1):
        lo = max((c - 1) / Z, t0_lo); hi = c / Z
        if hi <= lo: continue
        m = up_frac(math.log(hi / lo))
        cu = up_frac(float(m) * math.exp(af * c))
        N = nmin(c, n)
        E = []; e = Fr(1)
        for r in range(N):
            E.append(ceil_div(2 ** S * e.numerator, e.denominator)); e = e * m / (r + 1)
        IP = ceil_div(2 ** S * cu.numerator, cu.denominator)
        steps.append(dict(kind='cell', c=c, j=c, N=N, E=E, IP=IP, mt=[m.numerator, m.denominator], cu=[cu.numerator, cu.denominator]))
    q = up_frac(math.exp(-af))
    y = [2 ** S]
    for k in range(1, n): y.append(ceil_div(y[-1] * q.numerator, q.denominator))
    Yt, Yf = y[:], y[:]
    for st in steps:
        j, N, E, IP = st['j'], st['N'], st['E'], st['IP']
        nt, nf = [0] * n, [0] * n
        for eps, out in ((True, nt), (False, nf)):
            for k in range(n):
                if (not eps) and k < j and N >= 2:
                    num = E[0] * Yf[k] + IP * Yt[0]
                else:
                    num = 0
                    for r in range(N):
                        if thr(eps, r, j) > k: break
                        src = Yt if (r % 2 == 0) == eps else Yf
                        num += E[r] * src[k - r * j]
                out[k] = ceil_div(num, 2 ** S)
        Yt, Yf = nt, nf
    bits = max(max(Yt), max(Yf)).bit_length()
    lt = math.log(Yt[K] / 2 ** S) + af * K
    lf = math.log(Yf[K] / 2 ** S) + af * K
    out = dict(L1=str(L1), Lam=str(Lam), zf=zf, sigma=str(sig), K=K, s=S, Z=Z, alpha=[alpha.numerator, alpha.denominator],
               q=[q.numerator, q.denominator], steps=steps, maxbits=bits, logMt=lt, logMf=lf)
    json.dump(out, open(sys.argv[6], 'w'))
    print(f"steps={len(steps)} maxbits={bits} logM(true,K)={lt:.4f} logM(false,K)={lf:.4f}")

main()
