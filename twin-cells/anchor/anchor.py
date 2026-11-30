import sys
from mpmath import iv, mp
iv.dps = 60
pi2 = {}
for line in open(__import__('os').path.join(__import__('os').path.dirname(__file__), 'b007508.txt')):
    if line.startswith('#') or not line.strip(): continue
    k, v = line.split(); pi2[int(k)] = int(v)
LN10 = iv.log(iv.mpf(10))
def ratio(k):  # rigorous enclosure of pi2(10^k) * log^2(10^(k+1)) / 10^(k+1)
    return iv.mpf(pi2[k]) * ((k + 1) * LN10) ** 2 / iv.mpf(10) ** (k + 1)
cs = []
for k in sorted(pi2):
    r = ratio(k); cs.append((r.a, k))
    print(k, pi2[k], 'ratio in', mp.nstr(r.a, 8), mp.nstr(r.b, 8), ' >=0.0044:', r.a >= 0.0044)
print('min over k (decade step) =', mp.nstr(min(cs)[0], 10), 'at k=', min(cs)[1])
# how far does the last anchor reach: largest L with c e^L / L^2 <= pi2(10^K)
K = max(pi2)
for c in ('0.0044', '0.0043737', '0.004'):
    cc = iv.mpf(c); lo, hi = iv.mpf(K * 2.302585), iv.mpf(80)
    # bisection on L for f(L) = c e^L/L^2 - pi2 <= 0 (f increasing for L>2); keep lo certified
    for _ in range(80):
        m = (lo + hi) / 2; m = iv.mpf(m.a)
        f = cc * iv.exp(m) / m ** 2 - pi2[K]
        if f.b <= 0: lo = m
        else: hi = m
    print('c=%s: anchor pi2(10^%d) covers log x <= %s' % (c, K, mp.nstr(lo.a, 8)))
