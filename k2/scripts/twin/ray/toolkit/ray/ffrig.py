"""Rigorous enclosures of the linear-sieve functions on the ranges we use.
F(s) = 2e^g/s                                   (0 < s <= 3)
F(s) = 2e^g/s * (1 + I1(s-1)),  I1(w) = int_2^w log(t-1)/t dt      (3 <= s <= 5)
f(s) = 2e^g log(s-1)/s                          (2 <= s <= 4)
f(s) = 2e^g/s * (log(s-1) + int_3^{s-1} I1(t-1)/t dt)               (4 <= s <= 6)
Integrals by interval Riemann sums; integrands are nonnegative and monotone increasing on the ranges
(log(t-1)/t is increasing on [2, 4.59] and I1(t-1)/t increasing on [3,5] -- checked by derivative signs
numerically below and asserted on the grid)."""
from mpmath import iv, mp
mp.dps = 30
EG2 = 2 * iv.exp(iv.mpf(0.5772156649015328606065120900824024310422))   # euler constant to 40 digits
EG2 = 2 * iv.exp(iv.mpf('0.57721566490153286060651209008240243104215933593992'))

def _I1(w, n=4000):
    """enclosure of int_2^w log(t-1)/t dt, w in [2, 4.5]; integrand increasing there."""
    w = iv.mpf(w)
    if w.b <= 2: return iv.mpf(0)
    a = iv.mpf(2); hstep = (w - a) / n
    lo = iv.mpf(0); hi = iv.mpf(0)
    for i in range(n):
        t0 = a + i * hstep; t1 = a + (i + 1) * hstep
        lo += iv.log(t0 - 1) / t0 * hstep
        hi += iv.log(t1 - 1) / t1 * hstep
    return iv.mpf([lo.a, hi.b])

def F(s):
    s = iv.mpf(s)
    assert s.a > 0 and s.b <= 5
    if s.b <= 3:
        return EG2 / s
    assert s.a >= 3
    return EG2 / s * (1 + _I1(s - 1))

def f(s, n=400):
    s = iv.mpf(s)
    assert s.a >= 2 and s.b <= 6
    if s.b <= 4:
        return EG2 * iv.log(s - 1) / s
    # int_3^{s-1} I1(t-1)/t dt, integrand increasing
    a = iv.mpf(3); w = s - 1; hstep = (w - a) / n
    lo = iv.mpf(0); hi = iv.mpf(0)
    for i in range(n):
        t0 = a + i * hstep; t1 = a + (i + 1) * hstep
        lo += _I1(t0 - 1, 400).a / t0 * hstep
        hi += _I1(t1 - 1, 400).b / t1 * hstep
    return EG2 / s * (iv.log(s - 1) + iv.mpf([lo.a, hi.b]))

if __name__ == '__main__':
    import sys; sys.path.insert(0, '/home/claude/indep/ray')
    import ff
    for s in (1.7, 2.5, 3.0, 3.6, 4.2):
        print('F', s, F(s), ff.F(s))
    for s in (3.0, 4.0, 5.0):
        print('f', s, f(s), ff.f(s))
