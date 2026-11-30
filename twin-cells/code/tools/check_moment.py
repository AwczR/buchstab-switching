"""Numerical sanity check of twin_moment_upper / twin_prefix_lower against exact prime sums."""
import sys, math; sys.path.insert(0, sys.argv[1])
from fractions import Fraction as Q
from bounds import SCALE
import smoothing as Sm
from finite import odd_primes
b = Q(401, 8)
for t in (Q(14), Q(16), Q(17), Q(18)):
    U = math.exp(t); ps = [2] + list(odd_primes(int(U)))
    g = lambda x: x*(1-x)*(1+math.log(x)/float(b))
    exact = sum(g(p/U) for p in ps)/U
    up = Sm.twin_moment_upper(t, b).hi/SCALE
    print('t', t, 'exact', exact, 'upper', up, up >= exact)
    for r in (t-6, t-2, t-Q(1,2)):
        R = math.exp(r)
        for u in (t,):
            pre = sum(g(p/U) for p in ps if p <= R)/U
            lo = Sm.twin_prefix_lower(r, t, t, b)/SCALE
            print('   r', float(r), 'prefix exact', pre, 'lower', lo, lo <= pre)
