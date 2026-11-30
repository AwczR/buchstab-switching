"""Small-prime tail families and the range constant Psi for the absolute-cost range lemma.

Setting. H at L uses exact primes p <= P (cost J(p) = L-independent lower bound of the label,
weight p^{-s}) and labels tau >= c1(P) = J(next prime > P) for larger primes. A supported set is
B (big, labels) followed by a tail T of small primes; with kappa = cap - sum_B tau,
    H = sum_B w(B) A^{pi(|B|)}(kappa),
where A^0 (A^1) is the tail family whose odd (even) local positions are tested:
    sum_{i<=j} J(p_i) + 2 J(p_j) < kappa  at tested j  (p_1 > p_2 > ... ).
Range lemma. For L = lam L1, lam in [1, Lam]: put tau = lam u on the big labels; with P(lam) the
largest prime with J(next) < lam c1 all primes <= P(lam) are exact at L, and the big labels range
over u in [c1, X] exactly as at L1. Then
    H_L(lam l, lam X) <= e^{(1-s)(lam-1) l} * Psi * H_{L1}(l + c, X),
    Psi = sup_{lam, kappa, pi} e^{-(1-s)(lam-1) kappa} A_lam^pi(lam kappa) / A_1^pi(kappa + c).
(The big weight e^{(1-s) lam sum u} = e^{(1-s) sum u} e^{(1-s)(lam-1)(l - kappa)}; the tail at
L has capacity lam*kappa_u; H_{L1}(l+c) dominates the big operator applied to A_1(. + c).)

Grid DPs (step hg) with real costs J:
  upper  Aup[pi][k] >= A^pi(kappa) for all kappa <= k hg   (floor costs)
  lower  Alo[pi][k] <= A^pi(kappa) for all kappa >= k hg   (ceil costs)
Adding a prime p (larger than all previous, becomes local position 1):
  A^0_new(kappa) = A^0(kappa) + w [3J < kappa] A^1(kappa - J)
  A^1_new(kappa) = A^1(kappa) + w [J <= kappa] A^0(kappa - J)
(an untested position 1 still has J < kappa: the next test or the preceding big test bounds the
total; this constraint holds on the true family, so imposing it keeps both DPs valid).
"""
import sys, math
import numpy as np
sys.path.insert(0, '/home/claude/indep')
import primes as PR

def Jlow():
    P, G = PR.table()
    lg = np.log1p(-G); suf = np.cumsum(lg[::-1])[::-1]
    return P, 20.0 * np.exp(suf) * (1 - 3e-4)

def _add(A0, A1, w, cj, test3, mode):
    """one prime; cj, test3 integer offsets already rounded for the mode."""
    K = len(A0) - 1
    n0, n1 = A0.copy(), A1.copy()
    # A0: needs k > test3 (upper: 3*floor < k ; lower: 3*ceil < k) and shift cj
    lo0 = max(test3 + 1, cj)
    if lo0 <= K:
        n0[lo0:] += w * A1[lo0 - cj:K + 1 - cj]
    if cj <= K:
        n1[cj:] += w * A0[0:K + 1 - cj]
    return n0, n1

def psi(s, P1, Lam, c, kmax, hg=None, nsub=8, verbose=False):
    hg = hg or float(__import__("os").environ.get("HG", "0.002"))
    P, J = Jlow()
    n1 = int(np.searchsorted(P, P1, 'right'))
    c1 = float(J[n1])
    nmax = int(np.searchsorted(J, Lam * c1, 'left'))      # primes with J < Lam*c1
    K1 = int(math.ceil((kmax + c) / hg)) + 2
    KU = int(math.ceil(Lam * kmax / hg)) + 2
    # lower DP for A_1 (primes <= P1), ceil costs
    L0 = np.ones(K1 + 1); L1_ = np.ones(K1 + 1)
    for i in range(n1):
        p = float(P[i]); w = p ** (-s) * (1 - 1e-12)
        cj = int(math.ceil(J[i] / hg)); t3 = int(math.ceil(3 * J[i] / hg))
        L0, L1_ = _add(L0, L1_, w, cj, t3, 'lo')
    # upper DP, primes added in increasing order; family index m = number of primes
    U0 = np.ones(KU + 1); U1 = np.ones(KU + 1)
    def upd(U0, U1, i):
        p = float(P[i]); w = p ** (-s) * (1 + 1e-12)
        cj = int(math.floor(J[i] / hg)); t3 = int(math.floor(3 * J[i] / hg))
        return _add(U0, U1, w, cj, t3, 'up')
    for i in range(n1):
        U0, U1 = upd(U0, U1, i)
    kap = np.arange(int(kmax / hg) + 1) * hg               # left ends of kappa cells [k hg, (k+1) hg]
    best = 0.0; arg = None
    m = n1
    # pieces: family with primes [0, m) valid for lam with J[m-1] < lam c1 <= J[m]  (m <= nmax)
    while True:
        lam_a = max(1.0, float(J[m - 1]) / c1) if m > n1 else 1.0
        lam_b = min(Lam, float(J[m]) / c1) if m < len(J) else Lam
        if lam_b > lam_a or m == n1:
            for q in range(nsub):
                la = lam_a + (lam_b - lam_a) * q / nsub
                lb = lam_a + (lam_b - lam_a) * (q + 1) / nsub
                # numerator: A_lam(lam kappa) <= U[ceil(lb (k+1) hg / hg)], times e^{-(1-s)(la-1) k hg}
                iu = np.minimum(np.ceil(lb * (kap + hg) / hg * (1 + 1e-12)).astype(int), KU)
                # denominator: A_1(kappa + c) >= Lo[floor((k hg + c)/hg)]
                il = np.floor((kap + c) / hg * (1 - 1e-12)).astype(int)
                fac = np.exp(-(1 - s) * (la - 1) * kap)
                for U, Lo_ in ((U0, L0), (U1, L1_)):
                    r = U[iu] * fac / Lo_[il]
                    j = int(np.argmax(r))
                    if r[j] > best:
                        best = float(r[j]); arg = (m, la, lb, kap[j])
        if m >= nmax or lam_b >= Lam:
            break
        U0, U1 = upd(U0, U1, m); m += 1
    if verbose:
        print(dict(s=s, P1=P1, Lam=Lam, c=c, psi=best, arg=arg, nextra=m - n1))
    return best * (1 + 1e-9)

if __name__ == '__main__':
    P1 = float(sys.argv[1]); Lam = float(sys.argv[2]); c = float(sys.argv[3]); kmax = float(sys.argv[4])
    for s in (0.0, 0.5, 1.0):
        psi(s, P1, Lam, c, kmax, verbose=True)
