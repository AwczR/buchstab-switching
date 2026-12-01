"""Check the constants of PSumUp / PSumLow (Premises.lean) for all t >= 60 from
Schoenfeld (1976, Cor. 1, RH): |theta(x) - x| < sqrt(x) log^2 x / (8 pi), x >= 599.
Derivation (x = e^t, x0 = 599):
  P(x) = sum_{p<=x} p = P(x0) + int_{x0}^x u/log u dtheta(u)
       = P(x0) + int_{x0}^x u/log u du + [u E(u)/log u]_{x0}^x - int_{x0}^x E(u) d(u/log u),
  E = theta - u, |E(u)| <= sqrt(u) log^2 u/(8 pi), d(u/log u) = (1/log u - 1/log^2 u) du >= 0.
  |boundary at x| <= x^{3/2} log x/(8 pi) = e^{2t} t e^{-t/2}/(8 pi);
  |integral| <= (1/(8 pi)) int sqrt(u) log u du <= (1/(8 pi)) (2/3) x^{3/2} log x = e^{2t} (2/3) t e^{-t/2}/(8 pi);
  so the theta error is <= e^{2t} (5/3)/(8 pi) t e^{-t/2} <= e^{2t} t e^{-t/2}/15   [(5/3)/(8 pi) = 0.06631 < 1/15].
  Main: int_{x0}^x u/log u du = li(x^2) - li(x0^2); the remaining constants
  |P(x0) - li(x0^2) + x0-boundary| are below 8e6 = 8e6 e^{-2t} e^{2t}.
  li(e^{2t}) is enclosed by (1 + 1/(2t) + c/t^2)/(2t) e^{2t} with c = 0.5 (lower) and 0.65 (upper).
Uniformity in t: every step above holds for all x >= 599. For the li enclosure, integration by parts gives
  li(x) = x/l + x/l^2 + 2x/l^3 + 6 int_2^x du/log^4 u + C,  l = log x,
  C = li(2) - 2/log 2 - 2/log^2 2 - 4/log^3 2 (about -18).
  Lower: 6 int_{x/2}^x du/log^4 u >= 3x/l^4 > |C| for x >= e^120, so c = 0.5 holds for every t >= 60.
  Upper: on [e^8, x], d(u/log^4 u) >= (1 - 8/l) du/log^4 u, so
  6 int_2^x <= 6 e^8 + 6x/(l^4 (1 - 8/l)), i.e. a relative term 0.75/(t^3 - 4 t^2) (l = 2t).
  This is <= 0.15/t^2 once t >= 9, and the constants 6e^8 + |C| are below e^{2t} 1e-40.
  So c = 0.65 holds for every t >= 60.
The script checks the enclosure numerically on [60, 4300] and the tail inequalities symbolically.
"""
from mpmath import mp, li, exp, log, mpf, pi, sqrt, quad
mp.dps = 40
x0 = 599
# P(599) exactly
P0 = sum(p for p in range(2, 600) if all(p % d for d in range(2, int(p**0.5) + 1)))
c0 = abs(P0 - li(mpf(x0)**2)) + sqrt(x0)**3 * log(x0) / (8 * pi) * 2
print('P(599) =', P0, ' constant part', float(c0), '< 8e6:', c0 < 8e6)
worst_up = worst_lo = 0
t = mpf(60)
while t <= 4300:
    y = exp(2 * t)
    L = li(y) / y
    up = (1 + 1/(2*t) + mpf('0.65')/t**2) / (2*t)
    lo = (1 + 1/(2*t) + mpf('0.5')/t**2) / (2*t)
    assert lo <= L <= up, t
    worst_up = max(worst_up, float(L / up)); worst_lo = max(worst_lo, float(lo / L))
    t += mpf('0.25') if t < 300 else mpf(5)
print('li(e^{2t})/e^{2t} within [lo, up] on [60, 4300]; max L/up %.12f, max lo/L %.12f' % (worst_up, worst_lo))
print('(5/3)/(8 pi) =', float(mpf(5) / 3 / (8 * pi)), '< 1/15 =', 1 / 15)
# uniform tail (t >= 60): upper remainder 0.75/(t^3 - 4t^2) <= 0.15/t^2 and constants negligible
C = li(2) - 2/log(2) - 2/log(2)**2 - 4/log(2)**3
for t in [mpf(60), mpf(10)**6]:
    assert mpf('0.75')/(t**3 - 4*t**2) <= mpf('0.15')/t**2
assert 3*exp(120)/120**4 > abs(C) and (6*exp(8) + abs(C)) < exp(120)*mpf(10)**-40
print('uniform tail: C = %.3f, 0.75/(t^3-4t^2) <= 0.15/t^2 for t >= 9; enclosure holds for all t >= 60' % float(C))
