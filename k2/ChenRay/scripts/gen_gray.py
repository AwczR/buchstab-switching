"""G-ray certificate record (design doc §8, §8b, §8n): one evaluation at L1 = 350 covering all L >= L1.

Usage (from k2/):
  python3 ChenRay/scripts/gen_fftab.py 200 1050 40 0.5767 0.5777 > /tmp/t200.json
  python3 ChenRay/scripts/gen_gray.py /tmp/t200.json [L1 theta yf tlo] > ChenRay/GRay/Data/gray350.json

Runs the prototype ray_check.certify (/home/claude/indep/ray, pure label majorant G, W_* with J = 0,
f2 dropped, switching window 1/128) with F, f replaced by the *Lean* step-1/200 tables
(SieveFunctions/Data/Table200: F(s) <= Fh[floor(200 s)]/2^40, f(s) >= fl[floor(200 s)]/2^40,
2e^gamma bracketed by gamma in (0.5767, 0.5777)), and records with exact rationals:
  * main terms (nonincreasing in L, design doc §8b): lower_main (subtracted from 1 side: added),
    half_main, main_sw, sq, end, endpoint;
  * every error term E(L1) g(lam), g <= exp(-a (lam - 1)) lam^k: (name, value, a, k);
  * the growth factor of 1/v and the mass error of the label weights (LabelList.labs_mass:
    eps ((1/V)^2 - 1), made <= MASS_ERR by the choice of the grid Z);
  * net = lower_main - half_main - sq - end - main_sw - endpoint - grow * sum(errors) - mass slack.
Values are the prototype's floats rounded outward to rationals (relative 2^-40 widening): upward for
subtracted quantities, downward for lower_main; rates a are rounded down and exponents k up.
The script checks a >= k for every term and net > 0 in exact rational arithmetic.
"""
import sys, os, json, math, inspect
from fractions import Fraction as Fr
sys.path.insert(0, '/home/claude/indep'); sys.path.insert(0, '/home/claude/indep/ray')

tab = json.load(open(sys.argv[1]))
L1 = float(sys.argv[2]) if len(sys.argv) > 2 else 350.0
TH = float(sys.argv[3]) if len(sys.argv) > 3 else 0.46
YF = float(sys.argv[4]) if len(sys.argv) > 4 else 0.31
TLO = float(sys.argv[5]) if len(sys.argv) > 5 else 0.48
MASS_ERR = Fr(1, 10**12)

M, K, S = tab['M'], tab['K'], 2 ** tab['SB']
USED = {}


def F_tab(s):
    k = int(math.floor(s * M * (1 - 1e-14)))
    assert M <= k <= K, s
    USED.setdefault('F', set()).add(k)
    return tab['Fh'][k] / S * (1 + 2 ** -45)


def f_tab(s):
    k = int(math.floor(s * M * (1 - 1e-14)))
    assert M <= k <= K, s
    USED.setdefault('f', set()).add(k)
    return tab['fl'][k] / S * (1 - 2 ** -45)


import switched as S_
S_.ETA = 1.0 / 128
import ray_check as RC
# certify with its term list returned
src = inspect.getsource(RC.certify).replace("    return out\n", "    out['terms'] = terms\n    return out\n")
exec(compile(src, RC.__file__, 'exec'), RC.__dict__)
RC.FFUN['F'] = F_tab
RC.FFUN['f'] = f_tab

r = RC.certify(L1, TH, yf=YF, tlo=TLO)

W = Fr(1) + Fr(1, 2 ** 40)


def up(x):
    return Fr(x) * W if x >= 0 else Fr(x) / W


def dn(x):
    return Fr(x) / W if x >= 0 else Fr(x) * W


terms = []
for t in r['terms']:
    terms.append(dict(name=t['name'], val=up(t['val']), a=dn(t['a']), k=up(t['k'])))
for t in terms:
    assert t['a'] >= t['k'], t
# the growth factor of 1/v (err_tot = grow * sum)
ssum = sum(t['val'] for t in r['terms'])
grow = up(r['err_tot'] / ssum)
main = dict(lower_main=dn(r['lower_main']), half_main=up(r['half_main']), main_sw=up(r['main_sw']),
            sq=up(r['sq']), end=up(r['end']), endpoint=up(r['endpoint']))
err = grow * sum(t['val'] for t in terms)
# mass errors: lower (1 use), upper q-bins (half of sum H_q <= 1 use), switched Tps (1 use)
mass = 3 * MASS_ERR
net = (main['lower_main'] - main['half_main'] - main['sq'] - main['end'] - main['main_sw']
       - main['endpoint'] - err - mass)
assert net > 0, float(net)


def q(x):
    return [x.numerator, x.denominator]


out = dict(L1=L1, theta=TH, yf=YF, tlo=TLO, zf=0.096, eta_sw=1 / 128, tables='Data200 (M=200, K=1050)',
           main={k: q(v) for k, v in main.items()}, grow=q(grow), mass_err=q(MASS_ERR),
           terms=[dict(name=t['name'], val=q(t['val']), a=q(t['a']), k=q(t['k'])) for t in terms],
           err=q(err), net=q(net), net_float=float(net),
           min_margin=float(min(t['a'] - t['k'] for t in terms)),
           F_indices=sorted(USED.get('F', [])), f_indices=sorted(USED.get('f', [])))
json.dump(out, sys.stdout, indent=1)
print(file=sys.stderr)
print('net', float(net), 'terms', len(terms), 'min a-k', out['min_margin'], 'err', float(err),
      {k: float(v) for k, v in main.items()}, file=sys.stderr)
