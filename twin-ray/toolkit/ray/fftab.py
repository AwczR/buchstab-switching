"""Rigorous tables of the linear-sieve functions F (upper) and f (lower) on a grid of step D.

Facts used (Iwaniec; Halberstam-Richert): F(s) = 2e^g/s on (0,3], f(s) = 0 on (0,2],
  sF(s) = 2e^g + int_2^{s-1} f(u) du   (s >= 3),     sf(s) = int_1^{s-1} F(u) du   (s >= 2),
F is decreasing and f increasing on (0, inf). Monotone Riemann sums give, at grid points t_i,
  int_a^b f <= sum f_hi(right) D,  int_a^b f >= sum f_lo(left) D,
  int_a^b F <= sum F_hi(left) D,   int_a^b F >= sum F_lo(right) D.
Float64 arithmetic; recursive summation of n terms has relative error <= n u (u = 2^-53), so a final
relative widening of 1e-8 covers all rounding for n <= 10^6 (n u < 1.2e-10). Off-grid values use
monotonicity: F(s) <= F_hi(t_floor), f(s) >= f_lo(t_floor).
"""
import math, os
import numpy as np

EG2_HI = 2 * math.exp(0.57721566490153286061) * (1 + 1e-15)
EG2_LO = 2 * math.exp(0.57721566490153286061) * (1 - 1e-15)
M = 100000                      # grid points per unit
D = 1.0 / M
SMAX = 8.0
_T = None


def build():
    n = int(SMAX * M) + 1
    t = np.arange(n) / M
    Fhi = np.full(n, np.inf); Flo = np.zeros(n); fhi = np.zeros(n); flo = np.zeros(n)
    i1, i2, i3 = M, 2 * M, 3 * M
    tt = t[i1:i3 + 1]
    Fhi[i1:i3 + 1] = EG2_HI / tt; Flo[i1:i3 + 1] = EG2_LO / tt
    # running integrals, indexed by upper limit grid index
    # IF_hi[k] >= int_1^{t_k} F, IF_lo[k] <= int_1^{t_k} F ; If_hi[k] >= int_2^{t_k} f, If_lo <= ...
    IFhi = np.zeros(n); IFlo = np.zeros(n); Ifhi = np.zeros(n); Iflo = np.zeros(n)
    for k in range(i1 + 1, n):
        # F at k needs If up to k - M; f at k needs IF up to k - M
        if k > i3:
            Fhi[k] = (EG2_HI + Ifhi[k - M]) / t[k]
            Flo[k] = (EG2_LO + Iflo[k - M]) / t[k]
        if k > i2:
            fhi[k] = IFhi[k - M] / t[k]
            flo[k] = IFlo[k - M] / t[k]
        IFhi[k] = IFhi[k - 1] + Fhi[k - 1] * D        # F <= F(left)
        IFlo[k] = IFlo[k - 1] + Flo[k] * D            # F >= F(right)
        if k > i2:
            Ifhi[k] = Ifhi[k - 1] + fhi[k] * D        # f <= f(right)
            Iflo[k] = Iflo[k - 1] + flo[k - 1] * D    # f >= f(left)
    W = 1e-8
    return t, Fhi * (1 + W), Flo * (1 - W), fhi * (1 + W), flo * (1 - W)


def table():
    global _T
    if _T is None:
        fn = '/home/claude/indep/ray/fftab.npz'
        if os.path.exists(fn):
            z = np.load(fn); _T = tuple(z[k] for k in ('t', 'Fhi', 'Flo', 'fhi', 'flo'))
        else:
            _T = build(); np.savez(fn, t=_T[0], Fhi=_T[1], Flo=_T[2], fhi=_T[3], flo=_T[4])
    return _T


def F_hi(s):
    t, Fhi, *_ = table()
    assert 1.0 <= s <= SMAX
    k = int(math.floor(s * M * (1 - 1e-14)))
    return float(Fhi[k])


def f_lo(s):
    t, _, _, _, flo = table()
    assert 0 < s <= SMAX
    if s < 2: return 0.0
    k = int(math.floor(s * M * (1 - 1e-14)))
    return float(flo[k])


if __name__ == '__main__':
    import sys; sys.path.insert(0, '/home/claude/indep/ray')
    import ff
    T = table()
    for s in (3.0, 3.5, 4.0, 5.0, 5.005, 6.0, 7.0):
        k = int(round(s * M))
        print(s, 'F', T[2][k], T[1][k], ff.F(s), ' f', T[4][k], T[3][k], ff.f(s))
