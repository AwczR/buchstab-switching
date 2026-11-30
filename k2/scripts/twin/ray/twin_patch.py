"""Twin-prime (p+2) adaptation of the Chen ray tools in /home/claude/indep (toolkit tgz).

Set-up (x = e^L, X = x/2, units X V(z), V(z) = prod_{3<=p<=z} (1 - 1/(p-1))):
  weight a_n = Lambda(n) (1 - n/x)_+ on n <= x, sifted sequence n + 2.
  * ordinary side: A_d = sum_{n<=x, n = -2 (d)} a_n.  Under GRH the progression bound used by the
    tools (Grenie-Molteni form, |A_d - X/phi(d)| <= sqrt(x)(max(6.254, 0.5375 log d) + L/800),
    odd d <= x^{3/5}) bounds each nonprincipal character sum and is uniform in the residue class
    a with (a,d)=1; a = -2 is coprime to every odd d.  So ordinary.py / ray_check's ordinary part
    is used UNCHANGED with N -> x.  g(p) = 1/(p-1) for every odd p (the tools' worst case
    'N has no odd prime factor' is exactly the twin case).
  * switched side: p + 2 = m = qrs.  The weight of p is log p (1 - p/x) <= L * W(m/x) with
        W(t) = (c - t)_+ (1 + log(t)/L),   c = 1 + 2/x,
    since log(m-2) <= log m = L + log(m/x).  (Even-N version: weight m/N on m <= N, smoothed
    majorant W_* with delta = 1/1024.)  Two inputs change:
      (i)  principal mass:  P(T)/T^2 (sum of primes) is replaced by
             TW(t, L) >= T^{-2} sum_{p<=T} (T - p)(1 - log(T/p)/L),   T = e^t,
           see twin_up() for the derivation; used in sharp_mass and strip_mass;
      (ii) Mellin transform: What(w) = c^{w+1}/(w(w+1)) * [1 + log c/L - (1/w + 1/(w+1))/L],
           so on Re w = 1/2: |What| <= cW / sqrt((1/4+tau^2)(9/4+tau^2)),
           cW = c^{3/2} (1 + (log c + 8/3)/L)  (nonincreasing in L).
    The support of W is t <= c, so log B = L + log c <= L + 2^-20: DELTA := 2^-20 (window top,
    W_* cut-off and the e^{2 delta} factors in strips/repeats, all conservative).
  * local factor corr (primes p | N above z) is kept (it is >= 1; twin value would be 1).
"""
import sys, math
import os as _os; _TK = _os.environ.get('TWIN_TOOLKIT', _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), 'toolkit')); sys.path.insert(0, _TK); sys.path.insert(0, _os.path.join(_TK, 'ray'))
import numpy as np
from ival import I, _up, _dn, PI
import primes as PR, switched as S, explicit as EX

STATE = dict(L=None, logw=True)
DELTA_T = 2.0 ** -20
LOG2 = I(_dn(math.log(2.0), 1e-12), _up(math.log(2.0), 1e-12))


def twin_up(t, L=None):
    """Upper bound for T^{-2} sum_{p<=T} (T-p) phi(p), phi(p) = 1 - log(T/p)/L (phi = 1 if L None),
    T = e^t, 20 <= t <= L.  Derivation (theta(v) = v + R(v), K(v) = (T-v) phi(v)/log v, K(T)=0):
      sum = -int_2^T theta K' = 2K(2) + int_2^T K dv - int_2^T R K',
      |R(v)| <= sqrt(T) t^2/25 on [2,T]  (Lee-Nosal/Schoenfeld RH bound for v >= 2657, |R| <= v below),
      TV(K) <= 2T/log 2 (K = decreasing * increasing in [0,1]),   2K(2) <= 2T/log 2.
      int_2^T K = T^2 int (1-u)(1-a/L)/(t-a) du, a = -log u;  u < e^{-t/2}: <= e^{-t/2}/log 2;
      a <= t/2: 1/(t-a) <= (1/t)(1 + r + r^2 + 2r^3), r = a/t, and with m_k = int_0^1 (1-u) a^k du
      = k!(1 - 2^{-k-1}):  <= (1/t)[m0 + m1/t + m2/t^2 + 2 m3/t^3
                                 - (m1 - eps(1+t/2))/L - (m2 - eps(t^2/4+t+2))/(L t)],  eps = e^{-t/2}.
    Result: TW = main + e^{-t/2}(1 + 2 t^2/25)/log 2 + 2 e^{-t}/log 2."""
    t = t if isinstance(t, I) else I.exact(t)
    assert np.all(np.asarray(t.lo) >= 20.0)
    m0, m1, m2, m3 = I.frac(1, 2), I.frac(3, 4), I.frac(7, 4), I.frac(45, 8)
    main = m0 + m1 / t + m2 / (t * t) + 2.0 * m3 / (t * t * t)
    eps = (t * I.frac(-1, 2)).exp()
    if L is not None:
        assert np.all(np.asarray(t.hi) <= L)
        Li = I.exact(float(L))
        n1 = m1 - eps * (1.0 + t * I.frac(1, 2))
        n2 = m2 - eps * (t * t * I.frac(1, 4) + t + 2.0)
        main = main - (n1 + n2 / t) / Li
    err = eps * (1.0 + 2.0 * t * t / I.exact(25.0)) / LOG2 + 2.0 * (-t).exp() / LOG2
    return main / t + err


def pup_twin(t):
    return twin_up(t, STATE['L'] if STATE['logw'] else None)


def plow_zero(t):
    return I(np.zeros_like(np.atleast_1d(t.lo)), np.zeros_like(np.atleast_1d(t.hi)))


def cW_twin(L):
    # c^{3/2} <= 1 + 4e^{-L}; log c <= 2e^{-L}; |1/w + 1/(w+1)| <= 2 + 2/3 on Re w = 1/2
    base = 1.0 + 1e-12
    if STATE['logw']:
        return _up(base * (1.0 + (8.0 / 3.0 + 1e-9) / L))
    return base


def mellin_J_twin(delta, cW_in):
    """J0 = (1/pi) int_0^inf |What| dtau, J1 = (1/pi) int_0^inf |What| log(tau+4) dtau for the twin W."""
    cW = cW_twin(STATE['L']) * max(1.0, cW_in)
    t = np.concatenate((np.linspace(0, 10, 2001), np.geomspace(10, 1e7, 200001)[1:]))
    tl, th = t[:-1], t[1:]
    f = 1.0 / np.sqrt((0.25 + tl * tl) * (2.25 + tl * tl)) * (1 + 1e-12)   # decreasing: left value
    dt = th - tl
    J0 = np.sum(f * dt); J1 = np.sum(f * np.log(th + 4.0) * (1 + 1e-12) * dt)
    X = t[-1]
    J0 += 1.0 / X
    J1 += math.log(X + 4.0) / X + 0.25 * math.log((X + 4.0) / X)
    pi_lo = float(PI.lo)
    return _up(cW * J0 / pi_lo * (1 + 1e-9)), _up(cW * J1 / pi_lo * (1 + 1e-9))


def apply(L1, logw=True):
    STATE['L'] = float(L1); STATE['logw'] = logw
    PR.Pup = pup_twin
    PR.Plow = plow_zero          # f2 dropped (rigorous ray mode)
    S.DELTA = DELTA_T
    EX.mellin_J = mellin_J_twin
    S._MASS_CACHE.clear()


if __name__ == '__main__':
    for tt in (40.0, 64.0, 80.0, 120.0):
        g = float(PR.Pup(I.exact(tt)).hi[()] if hasattr(PR.Pup(I.exact(tt)).hi, 'shape') else PR.Pup(I.exact(tt)).hi)
        print(tt, 'Pup*2t', g * 2 * tt, 'twin*2t', float(twin_up(tt).hi) * 2 * tt,
              'twin(L=200)*2t', float(twin_up(tt, 200.0).hi) * 2 * tt)
    print('Goldbach-form J', EX.mellin_J(1.0 / 1024, 1.0))
    STATE['L'] = 200.0
    print('twin J (L=200, logw)', mellin_J_twin(0, 1.0))
