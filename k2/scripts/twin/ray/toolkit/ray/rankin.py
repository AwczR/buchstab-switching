"""Crude analytic (Rankin) support bound: for squarefree d with P+(d) < e^X, log d <= ell:
   sum d^{-s} <= min_c e^{(1-s)ell - c} * exp( sum_{p<e^X} p^{-s} * p^{-(1-s) + c/ell} ... )
   i.e. with kappa = 1 - s - c/ell... we use  sum_{d<=Y} d^{-s} <= Y^{k} prod (1 + p^{-s-k}),  k = 1-s-c/ell.
Returns log of the bound."""
import sys, math, numpy as np
sys.path.insert(0, '/home/claude/indep')
import primes as PR
P, G = PR.table(); lp = np.log(P)
def log_sum_bound(s, X, ell):
    best = math.inf
    for c in np.linspace(0.5, 40, 80):
        k = 1 - s - c / ell
        if k <= -s: continue
        e = s + k                         # exponent on p: p^{-e}, e = 1 - c/ell
        m = lp < X
        S = np.sum(np.log1p(np.exp(-e * lp[m])))
        if X > 20:                        # tail: sum_{e^20<p<e^X} p^{-e} <= int e^{(1-e)u} du/u (1+tiny)
            us = np.linspace(20, X, 4000); du = us[1] - us[0]
            S += np.sum(np.exp((1 - e) * us) / us) * du * 1.001
        best = min(best, k * ell + S)
    return best
