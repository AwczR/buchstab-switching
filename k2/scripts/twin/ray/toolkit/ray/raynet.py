"""Ray prototype with the two L-uniformity changes: W_* without log-steps (J=0, coefficient -> limit 1)
and the subtracted term f2 replaced by its L->infinity infimum 0. Moments: hybrid label majorant H."""
import sys, json
sys.path.insert(0, '/home/claude/indep'); sys.path.insert(0, '/home/claude/indep/ray')
import switched as S, primes as PR, cont as CT
from ival import I
import numpy as np
PR.Plow = lambda t: I(np.zeros_like(np.atleast_1d(t.lo)), np.zeros_like(np.atleast_1d(t.hi)))
_orig = S.switched
def sw0(*a, **k):
    k['J'] = 0
    return _orig(*a, **k)
S.switched = sw0
if __name__ == '__main__':
    a = float(sys.argv[1])
    for th in [float(x) for x in sys.argv[2:]]:
        r = CT.net_at(a, th)
        print(json.dumps({k: (round(v, 6) if isinstance(v, float) else v) for k, v in r.items()}), flush=True)
