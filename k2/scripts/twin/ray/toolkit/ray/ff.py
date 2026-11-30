"""Linear sieve functions F, f (Jurkat-Richert) by numerical integration of the delay equations.
F(s)=2e^g/s (0<s<=3), f(s)=0 (s<=2); (sF)'=f(s-1), (sf)'=F(s-1)."""
import numpy as np, math
EG = math.exp(0.5772156649015329)
_ds = 1e-4
_S = np.arange(0.0, 12.0 + _ds, _ds)
_F = np.zeros_like(_S); _f = np.zeros_like(_S)
_F[1:] = 2 * EG / _S[1:]
n1 = int(round(1 / _ds))
i2 = int(round(2 / _ds)); i3 = int(round(3 / _ds))
# integrate sequentially
sF = _S * _F; sf = np.zeros_like(_S)
for i in range(i2 + 1, len(_S)):
    # (s f)' = F(s-1)
    sf[i] = sf[i - 1] + 0.5 * _ds * (_F[i - n1] + _F[i - 1 - n1])
    _f[i] = sf[i] / _S[i]
    if i > i3:
        sF[i] = sF[i - 1] + 0.5 * _ds * (_f[i - n1] + _f[i - 1 - n1])
        _F[i] = sF[i] / _S[i]
def F(s): return float(np.interp(s, _S, _F)) if s > 0 else math.inf
def f(s): return float(np.interp(s, _S, _f))
if __name__ == '__main__':
    for s in (2, 3, 4, 5, 6, 8):
        print(s, F(s), f(s))
