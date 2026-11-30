"""Shen-Li style random labels: tau_p >= J(p) = log x * prod_{p<=q<x}(1-g(q)).
Level-inflation cost: A(eta) = sum_p max(0, (1-eta) log p - J(p)) over labelled primes p>=p0.
We take x = e^20 boundary + RH tail: for x > e^20, prod over [e^20,x) of (1-g) = (20/log x) e^{+-eps}, eps tiny,
so J(p) = 20 * prod_{p<=q<e^20}(1-g(q)) * e^{+-eps} for p < e^20 (independent of x)."""
import sys, numpy as np
sys.path.insert(0, '/home/claude/indep')
import primes as PR
P, G = PR.table()
lp = np.log(P)
lg = np.log1p(-G)
suf = np.cumsum(lg[::-1])[::-1]          # sum_{q>=p} log(1-g(q)) over q<e^20
J = 20.0 * np.exp(suf) * (1 - 3e-4)       # conservative RH tail factor
for p0 in (3, 23, 101, 1009):
    m = P >= p0
    for eta in (0.0, 0.0005, 0.001, 0.002, 0.005, 0.0121):
        A = np.sum(np.maximum(0.0, (1 - eta) * lp[m] - J[m]))
        print(p0, eta, round(float(A), 3), 'exact-small log', round(float(np.sum(lp[P < p0])), 2))
