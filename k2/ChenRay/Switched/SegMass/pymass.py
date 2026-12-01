"""Python mass_tot (mass + extras + rep) of switched.py at L = a, for the chain segments."""
import sys, json, math
sys.path.insert(0,'/home/claude/indep'); sys.path.insert(0,'/home/claude/indep/ray')
import switched as S, primes as PR
from ival import I
import numpy as np
PR.Plow = lambda t: I(np.zeros_like(np.atleast_1d(t.lo)), np.zeros_like(np.atleast_1d(t.hi)))  # raynet's F2=0 mode (the chain's)
S.ETA = 1/100; S.DELTA = 1/1000
K0 = 1512
def mass_tot(a, th, zf, yf):
    h = a / K0
    Z = int(math.floor(zf * K0)); Y = int(math.floor(yf * K0))
    zl, yl = Z * h, Y * h
    pcs = sorted(set(round((zl + (yl - zl) * fr) / h) * h for fr in (0.15, 0.3, 0.45, 0.6, 0.75, 0.9)))
    sig = (0.0, 0.5, 1.0)
    out = S.switched(a, a, h, Z, Y, th, pieces=pcs, w=a / 6000, J=0, snap=(0.0, {s: (1.0, 1.0) for s in sig}))
    return out['mass'] + out['extras'] + out['rep'], Z, Y
if __name__ == '__main__':
    f = sys.argv[1]
    for l in open(f):
        x = json.loads(l)
        m, Z, Y = mass_tot(x['L1'], x['th'], x['zf'], x['yf'])
        print(json.dumps(dict(a=x['L1'], Lam=x['Lam'], th=x['th'], zf=x['zf'], yf=x['yf'], Z=Z, Y=Y, mt=m)), flush=True)
