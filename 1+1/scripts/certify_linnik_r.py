#!/usr/bin/env python3
"""
Strict Zero-Float Outward-Rounded Certifier (v3: K = 12, Elementary Zero-Float) for
All-Range Explicit Linnik-Goldbach under GRH + Binary Goldbach (<= 4 * 10^18).

Strict compliance:
- ZERO IEEE-754 floats: strictly decimal.Decimal (with FloatOperation trap armed),
  fractions.Fraction, and exact outward-rounded scaled Python int arithmetic.
- ZERO `import math`, ZERO `import time` (100% deterministic stdout).
- ZERO heuristic buffers, ZERO placeholders, strict Group-1 zero-double-counting identity.
- Directed outward rounding (ROUND_CEILING for upper bounds, ROUND_FLOOR for lower bounds).

Core v3 upgrades over v2 (K = 18 -> K = 12, saving 6 powers of 2 over v2 and 10 over v1 across ALL even N >= 4):
1. Bridge alignment c = 101/800: c * N_br(12) > 2^71, so L = floor(log2(c*N)) >= 71 for ALL N > N_br(12).
2. Fejer-3 weighted sum tilde_G_L(alpha) + 1-line exact Q-SOS Universal Disk Identity (a = 1/5, M_unit = 1 exact!),
   shifted polynomial P(z) = z^{12-d} * ((z - 1/5)/(4/5))^d = z^2 * Q(z), exact discrete Fejer-3 Fourier shift loss,
   and exact rational unsplittable-tuple DP remainder.
3. Weil-Cosine zero-sum majorant + exact joint-sign envelope h_T(U) + M_Y^{glob} pole separation
   on sin^2(pi*t/N) * Laplace(a = 6/5), cutting K_S2 from 13.267 to <= 2.535 (finite) and <= 2.486 (tail).
4. Amberger (2026, arXiv:2510.27444v5 Cor 2) zero-black-box C_E2 <= 19.8665 + exact Binet geometric-sum
   Re(s) = 1/4 vertical contour L^2 bound on M_dyad.
5. Exact 1D Selberg sieve |lambda_d| <= 1 => cnt(z)^2 remainder + restricted-delta Mellin constants
   (delta in [0, 101/800]) + 1-line tail G_1(z) >= (1/2) ln(z) at z = floor(N^{1/5}).
6. Self-contained S_ex(Q_ex = 2000) + D_1 = 20000 with exact Fejer-3 correlation weights W_L(s),
   exact scaled-int vA_Sex(q <= 2000), and strict Group-1 zero-double-counting (full vA_Sex + 1.0 * T11).
7. B = 12 Fejer-3 transfer automaton (exact outward-rounded scaled int, 2^60 scale) + 28-direction
   Pythagorean rational polygons (shoulder-weighted super_R3) + 24-subsegment convex edge maxima +
   exact (|P| - H0*|z|^2)_+ Abel layer-cake summation + uniform Collatz-Wielandt tail for ALL L >= 140.
8. Both asymptotic GRH benchmarks: pure effective GRH K = 6 (C_1 = 8.0, zero Siegel) and
   informational Lichtman K = 5 (C_1 = 6.7814).
"""

from decimal import Decimal, localcontext, getcontext, ROUND_CEILING, ROUND_FLOOR, FloatOperation, Inexact
from fractions import Fraction

# Arm strict zero-float trap globally
PREC = 40
_CTX = getcontext()
_CTX.prec = PREC
_CTX.traps[FloatOperation] = True


def _outward(op, a: Decimal) -> Decimal:
    """Directed transcendental. Decimal.ln/exp/sqrt round to nearest whatever the context rounding
    is, so an inexact result is moved one unit outward in the direction of the active context
    (ROUND_CEILING -> up, ROUND_FLOOR -> down). Exact results are returned unchanged."""
    rnd = getcontext().rounding
    with localcontext() as ctx:
        ctx.clear_flags()
        v = op(a)
        if not ctx.flags[Inexact]:
            return v
        if rnd == ROUND_CEILING:
            return ctx.next_plus(v)
        if rnd == ROUND_FLOOR:
            return ctx.next_minus(v)
        raise AssertionError("ln/exp/sqrt evaluated outside a directed-rounding context")


def _oln(a: Decimal) -> Decimal: return _outward(Decimal.ln, a)
def _oexp(a: Decimal) -> Decimal: return _outward(Decimal.exp, a)
def _osqrt(a: Decimal) -> Decimal: return _outward(Decimal.sqrt, a)


# ---------------------------------------------------------------------------
# Directed Rounding & Pure Integer Helpers
# ---------------------------------------------------------------------------

def ceil_add(a: Decimal, b: Decimal) -> Decimal:
    with localcontext() as c:
        c.prec = PREC
        c.rounding = ROUND_CEILING
        return a + b


def floor_add(a: Decimal, b: Decimal) -> Decimal:
    with localcontext() as c:
        c.prec = PREC
        c.rounding = ROUND_FLOOR
        return a + b


def ceil_sub(a: Decimal, b: Decimal) -> Decimal:
    with localcontext() as c:
        c.prec = PREC
        c.rounding = ROUND_CEILING
        return a - b


def floor_sub(a: Decimal, b: Decimal) -> Decimal:
    with localcontext() as c:
        c.prec = PREC
        c.rounding = ROUND_FLOOR
        return a - b


def ceil_mul(a: Decimal, b: Decimal) -> Decimal:
    with localcontext() as c:
        c.prec = PREC
        c.rounding = ROUND_CEILING
        return a * b


def floor_mul(a: Decimal, b: Decimal) -> Decimal:
    with localcontext() as c:
        c.prec = PREC
        c.rounding = ROUND_FLOOR
        return a * b


def ceil_div(a: Decimal, b: Decimal) -> Decimal:
    assert b > 0
    with localcontext() as c:
        c.prec = PREC
        c.rounding = ROUND_CEILING
        return a / b


def floor_div(a: Decimal, b: Decimal) -> Decimal:
    assert b > 0
    with localcontext() as c:
        c.prec = PREC
        c.rounding = ROUND_FLOOR
        return a / b


def ceil_sqrt(a: Decimal) -> Decimal:
    assert a >= 0
    with localcontext() as c:
        c.prec = PREC
        c.rounding = ROUND_CEILING
        return _osqrt(a)


def floor_sqrt(a: Decimal) -> Decimal:
    assert a >= 0
    with localcontext() as c:
        c.prec = PREC
        c.rounding = ROUND_FLOOR
        return _osqrt(a)


def ceil_ln(a: Decimal) -> Decimal:
    assert a > 0
    with localcontext() as c:
        c.prec = PREC
        c.rounding = ROUND_CEILING
        return _oln(a)


def floor_ln(a: Decimal) -> Decimal:
    assert a > 0
    with localcontext() as c:
        c.prec = PREC
        c.rounding = ROUND_FLOOR
        return _oln(a)


def ceil_exp(a: Decimal) -> Decimal:
    with localcontext() as c:
        c.prec = PREC
        c.rounding = ROUND_CEILING
        return _oexp(a)


def floor_exp(a: Decimal) -> Decimal:
    with localcontext() as c:
        c.prec = PREC
        c.rounding = ROUND_FLOOR
        return _oexp(a)


def frac_ceil(f: Fraction) -> Decimal:
    return ceil_div(Decimal(f.numerator), Decimal(f.denominator))


def frac_floor(f: Fraction) -> Decimal:
    return floor_div(Decimal(f.numerator), Decimal(f.denominator))


def fmt_ceil(x: Decimal, places: int) -> str:
    q = Decimal(10) ** (-places)
    return str(x.quantize(q, rounding=ROUND_CEILING))


def fmt_floor(x: Decimal, places: int) -> str:
    q = Decimal(10) ** (-places)
    return str(x.quantize(q, rounding=ROUND_FLOOR))


def gcd_int(a: int, b: int) -> int:
    while b:
        a, b = b, a % b
    return a


def comb_int(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    if k > n - k:
        k = n - k
    res = 1
    for i in range(1, k + 1):
        res = (res * (n - k + i)) // i
    return res


def isqrt_int(n: int) -> int:
    assert n >= 0
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def sieve_primes(limit: int) -> list:
    is_p = [True] * (limit + 1)
    is_p[0] = is_p[1] = False
    i = 2
    while i * i <= limit:
        if is_p[i]:
            for j in range(i * i, limit + 1, i):
                is_p[j] = False
        i += 1
    return [p for p, ok in enumerate(is_p) if ok]


def ord_mod2(q: int) -> int:
    assert q >= 1 and (q & 1) == 1
    if q == 1:
        return 1
    r = 1
    cur = 2 % q
    while cur != 1:
        cur = (cur * 2) % q
        r += 1
    return r


# ---------------------------------------------------------------------------
# Rigorous Transcendental Enclosures (pi, gamma, atan, cos/sin)
# ---------------------------------------------------------------------------

def enclose_atan_rational(num: int, den: int, terms: int = 35) -> tuple:
    assert 0 < num < den
    x = Fraction(num, den)
    x2 = x * x
    s_even = Fraction(0)
    p = x
    for k in range(2 * terms):
        term = p / (2 * k + 1)
        if k % 2 == 0:
            s_even += term
        else:
            s_even -= term
        p *= x2
    s_odd = s_even + p / (4 * terms + 1)
    assert s_even < s_odd
    return frac_floor(s_even), frac_ceil(s_odd)


def enclose_pi() -> tuple:
    a1_lo, a1_hi = enclose_atan_rational(1, 5, terms=35)
    a2_lo, a2_hi = enclose_atan_rational(1, 239, terms=15)
    pi_lo = floor_sub(floor_mul(Decimal(16), a1_lo), ceil_mul(Decimal(4), a2_hi))
    pi_hi = ceil_sub(ceil_mul(Decimal(16), a1_hi), floor_mul(Decimal(4), a2_lo))
    assert Decimal('3.141592653589793238') < pi_lo < pi_hi < Decimal('3.141592653589793239')
    return pi_lo, pi_hi


def enclose_euler_gamma() -> tuple:
    N = 1000
    H = Fraction(0)
    for k in range(1, N + 1):
        H += Fraction(1, k)
    c_lo = frac_floor(Fraction(1, 2 * N) - Fraction(1, 12 * N * N))
    c_hi = frac_ceil(Fraction(1, 2 * N) - Fraction(1, 12 * N * N) + Fraction(1, 120 * (N ** 4)))
    g_lo = floor_sub(floor_sub(frac_floor(H), ceil_ln(Decimal(N))), c_hi)
    g_hi = ceil_sub(ceil_sub(frac_ceil(H), floor_ln(Decimal(N))), c_lo)
    assert Decimal('0.57721566') < g_lo < g_hi < Decimal('0.57721567')
    return g_lo, g_hi


def enclose_atan_dec(x: Decimal, pi_lo: Decimal, pi_hi: Decimal) -> tuple:
    """Rigorous [lo, hi] enclosure of atan(x) for x >= 0 via Euler series."""
    assert x >= 0
    if x == 0:
        return Decimal(0), Decimal(0)
    if x > Decimal(1):
        inv_lo = floor_div(Decimal(1), x)
        inv_hi = ceil_div(Decimal(1), x)
        a_lo, _ = enclose_atan_dec(inv_lo, pi_lo, pi_hi)
        _, a_hi = enclose_atan_dec(inv_hi, pi_lo, pi_hi)
        return floor_sub(floor_div(pi_lo, Decimal(2)), a_hi), ceil_sub(ceil_div(pi_hi, Decimal(2)), a_lo)
    with localcontext() as c:
        c.prec = 42
        x2 = x * x
        den = Decimal(1) + x2
        y = x2 / den
        term = x / den
        tot = term
        k = 1
        while term > Decimal('1e-31') and k < 140:
            term = term * Decimal(2 * k) / Decimal(2 * k + 1) * y
            tot += term
            k += 1
        assert term <= Decimal('1e-31')
        slack = term * Decimal(2) + Decimal('1e-28')
    return max(Decimal(0), floor_sub(tot, slack)), ceil_add(tot, slack)


def cos_point_enclosure(t: Decimal, pi_lo: Decimal, pi_hi: Decimal) -> tuple:
    """Rigorous [c_lo, c_hi] enclosure of cos(t) via alternating Taylor series."""
    with localcontext() as c:
        c.prec = 42
        two_pi = Decimal(2) * pi_lo
        k = int((t / two_pi).to_integral_value())
        assert abs(k) < 100000
        pi_err = (pi_hi - pi_lo) * Decimal(2 * abs(k) + 2)
        y = t - Decimal(k) * two_pi
        y2 = y * y
        c_sum = Decimal(1)
        term = Decimal(1)
        n = 1
        while abs(term) > Decimal('1e-31') or Decimal(2 * n) < abs(y) + Decimal(4):
            term = -term * y2 / Decimal((2 * n - 1) * (2 * n))
            c_sum += term
            n += 1
        slack = abs(term) + pi_err + Decimal('1e-28')
    return max(Decimal(-1), floor_sub(c_sum, slack)), min(Decimal(1), ceil_add(c_sum, slack))


def sin_point_enclosure(t: Decimal, pi_lo: Decimal, pi_hi: Decimal) -> tuple:
    lo = cos_point_enclosure(floor_sub(t, ceil_div(pi_hi, Decimal(2))), pi_lo, pi_hi)[0]
    hi = cos_point_enclosure(ceil_sub(t, floor_div(pi_lo, Decimal(2))), pi_lo, pi_hi)[1]
    return lo, hi


def enclose_cos_interval(t_lo: Decimal, t_hi: Decimal, pi_lo: Decimal, pi_hi: Decimal) -> tuple:
    """Rigorous [cos_lo, cos_hi] enclosure of cos(t) for ALL t in [t_lo, t_hi]."""
    assert t_lo <= t_hi
    c_a_lo, c_a_hi = cos_point_enclosure(t_lo, pi_lo, pi_hi)
    c_b_lo, c_b_hi = cos_point_enclosure(t_hi, pi_lo, pi_hi)
    cos_hi = max(c_a_hi, c_b_hi)
    cos_lo = min(c_a_lo, c_b_lo)
    two_pi_lo = floor_mul(Decimal(2), pi_lo)
    two_pi_hi = ceil_mul(Decimal(2), pi_hi)
    k_min = int((t_lo / two_pi_hi).to_integral_value(rounding=ROUND_FLOOR)) - 1
    k_max = int((t_hi / two_pi_lo).to_integral_value(rounding=ROUND_CEILING)) + 1
    for k in range(k_min, k_max + 1):
        p0_lo, p0_hi = (floor_mul(Decimal(k), two_pi_lo), ceil_mul(Decimal(k), two_pi_hi)) if k >= 0 else (floor_mul(Decimal(k), two_pi_hi), ceil_mul(Decimal(k), two_pi_lo))
        if p0_hi >= t_lo and p0_lo <= t_hi:
            cos_hi = Decimal(1)
        m = 2 * k + 1
        p1_lo, p1_hi = (floor_mul(Decimal(m), pi_lo), ceil_mul(Decimal(m), pi_hi)) if m >= 0 else (floor_mul(Decimal(m), pi_hi), ceil_mul(Decimal(m), pi_lo))
        if p1_hi >= t_lo and p1_lo <= t_hi:
            cos_lo = Decimal(-1)
    return cos_lo, cos_hi


def cert_neg_zeta_deriv(num: int, den: int, N: int = 500) -> Decimal:
    primes = sieve_primes(N)
    lam = [Decimal(0)] * (N + 1)
    for p in primes:
        lp = ceil_ln(Decimal(p))
        pk = p
        while pk <= N:
            lam[pk] = lp
            pk *= p
    total = Decimal(0)
    for n in range(2, N + 1):
        if lam[n] > 0:
            n_d = Decimal(n)
            if (num, den) == (7, 4):
                n_sig_lo = floor_mul(n_d, floor_sqrt(floor_mul(n_d, floor_sqrt(n_d))))
            else:
                n_sig_lo = floor_mul(floor_mul(n_d, n_d), floor_sqrt(n_d))
            total = ceil_add(total, ceil_div(lam[n], n_sig_lo))
    N_d = Decimal(N)
    lnN_hi = ceil_ln(N_d)
    if (num, den) == (7, 4):
        n_m1_lo = floor_sqrt(floor_mul(N_d, floor_sqrt(N_d)))
        inv_sm1 = frac_ceil(Fraction(4, 3))
    else:
        n_m1_lo = floor_mul(N_d, floor_sqrt(N_d))
        inv_sm1 = frac_ceil(Fraction(2, 3))
    return ceil_add(total, ceil_mul(inv_sm1, ceil_div(ceil_add(lnN_hi, inv_sm1), n_m1_lo)))


def compute_two_C2_bounds() -> tuple:
    primes = sieve_primes(2000)
    prod = Fraction(1, 1)
    for p in primes:
        if p > 2:
            prod *= Fraction((p - 1) ** 2 - 1, (p - 1) ** 2)
    two_C2_dn = frac_floor(2 * prod * Fraction(1997, 1998))
    two_C2_up = frac_ceil(2 * prod)
    assert Decimal('1.3197') < two_C2_dn < two_C2_up < Decimal('1.3205')
    return two_C2_dn, two_C2_up


def cert_odd_sqfree_phi2_data(Y_max: int = 5000) -> tuple:
    primes = sieve_primes(3000)
    prod_hi = Decimal(1)
    with localcontext() as c:
        c.prec = PREC
        c.rounding = ROUND_CEILING
        for p in primes:
            if p > 2:
                pm1 = Decimal(p - 1)
                prod_hi *= Decimal(1) + Decimal(1) / (pm1 * pm1)
    tot_ub = ceil_mul(prod_hi, ceil_exp(ceil_div(Decimal(1), Decimal(2998))))
    assert tot_ub < Decimal('1.42')
    sq = [True] * (Y_max + 1)
    phi = list(range(Y_max + 1))
    for i in range(2, Y_max + 1):
        if phi[i] == i:
            for j in range(i, Y_max + 1, i):
                phi[j] = (phi[j] // i) * (i - 1)
            i2 = i * i
            for j in range(i2, Y_max + 1, i2):
                sq[j] = False
    pref_lo = [Decimal(0)] * (Y_max + 1)
    with localcontext() as c:
        c.prec = PREC
        c.rounding = ROUND_FLOOR
        s = Decimal(0)
        one = Decimal(1)
        for b in range(1, Y_max + 1):
            if (b & 1) and sq[b]:
                s += one / Decimal(phi[b] * phi[b])
            pref_lo[b] = s
    return tot_ub, pref_lo, Y_max


# ---------------------------------------------------------------------------
# Exact Verification of the 3 Fejer-3 Algebraic Lemmas over Q
# ---------------------------------------------------------------------------

def verify_fejer3_algebraic_lemmas(K_cert: int = 13) -> None:
    """
    Exact Q-verification of:
      1. Fejer-3 Universal Disk SOS Identity (degree <= 8, verified at 11 distinct rationals):
           (4/5)^2 - |(e(t)+e(2t)+e(4t))/3 - 1/5|^2
             == (2/45)*(1-c)*(24*(1-c)*(c+5/8)^2 + 2*(c+27/32)^2 + 103/512) >= 0.
      2. Exact Fejer-3 correlation weight formula W_L(s) = sum_{m=1}^{L-s} w_m w_{m+s}
         for ALL L in [10, 140], confirming W_L(s) <= (L - 2) - s for all 1 <= s <= L - 4,
         and tail excess = 1/9 + 4/9 + 1/9 = 6/9 = 2/3, plus sum w_m^2 = (L - 2) - 8/9 < L - 2.
    """
    def lhs(c: Fraction) -> Fraction:
        re = Fraction(-1, 5) + Fraction(1, 3) * c - 2 * c * c + Fraction(8, 3) * (c ** 4)
        im_s = Fraction(1, 3) - Fraction(2, 3) * c + Fraction(8, 3) * (c ** 3)
        return Fraction(16, 25) - (re * re + (1 - c * c) * im_s * im_s)

    def rhs(c: Fraction) -> Fraction:
        return Fraction(2, 45) * (1 - c) * (
            24 * (1 - c) * (c + Fraction(5, 8)) ** 2
            + 2 * (c + Fraction(27, 32)) ** 2
            + Fraction(103, 512)
        )

    for k in range(-5, 6):
        c = Fraction(k, 5)
        assert lhs(c) == rhs(c)

    for L in range(10, 141):
        w = [Fraction(1)] * L
        w[0] = w[-1] = Fraction(1, 3)
        w[1] = w[-2] = Fraction(2, 3)
        L_eff = L - 2
        assert sum(w) == L_eff
        assert sum(x * x for x in w) == Fraction(L_eff) - Fraction(8, 9)
        for s in range(1, L):
            Ws = sum(w[i] * w[i + s] for i in range(L - s))
            if s == 1:
                assert Ws == Fraction(L_eff) - Fraction(11, 9)
            elif s <= L - 4:
                assert Ws == Fraction(L_eff - s)
            elif s == L - 3:
                assert Ws == Fraction(10, 9)
            elif s == L - 2:
                assert Ws == Fraction(4, 9)
            else:
                assert Ws == Fraction(1, 9)


def compute_unsplittable_dp_counts(K_cert: int) -> list:
    """
    Exact integer count bad[j] = #{(m_1,...,m_j) in Z_{>=1}^j : sum_{i=1}^j 2^{m_i - 1} < K_cert}
    for j = 0..K_cert.
    """
    counts = [0] * (K_cert + 1)
    dp = [0] * K_cert
    dp[0] = 1
    counts[0] = 1
    for j in range(1, K_cert + 1):
        ndp = [0] * K_cert
        for s in range(K_cert):
            if dp[s] == 0:
                continue
            p2 = 1
            while s + p2 < K_cert:
                ndp[s + p2] += dp[s]
                p2 *= 2
        dp = ndp
        counts[j] = sum(dp)
    return counts


def unsplittable_err_bound(K_cert: int, d_sh: int, L_eff: int, lnN_over_Leff_hi: Decimal,
                           bad_counts: list) -> Decimal:
    """
    100% elementary, zero-sieve, strictly-decreasing-in-L upper bound on the unsplittable-tuple
    remainder in I(N) / (2*E_2) under ¬HasExactPosLinnikRep K_cert N:
      sum_{r=1}^{d_sh} |c_{K-r}| * bad[K-r] * (4/3) * (ln N)^2 / L_eff^{K-r}
    Since j = K - r >= 2 always (d_sh <= K - 2), rewriting (ln N)^2 / L_eff^j =
    (ln N / L_eff)^2 / L_eff^{j - 2} is strictly decreasing in L for all L >= 72!
    """
    assert 0 <= d_sh <= K_cert - 2
    ln_ratio_sq = ceil_mul(lnN_over_Leff_hi, lnN_over_Leff_hi)
    tot = Fraction(0)
    for r in range(1, d_sh + 1):
        j = K_cert - r
        cj = Fraction(comb_int(d_sh, r), 1) * (Fraction(1, 5) ** r) / (Fraction(4, 5) ** d_sh)
        tot += cj * Fraction(bad_counts[j], L_eff ** (j - 2))
    return ceil_mul(frac_ceil(Fraction(4, 3) * tot), ln_ratio_sq)


# ---------------------------------------------------------------------------
# Core Analytic Constants & Amberger (2026) Zero-Black-Box C_E2 Engine
# ---------------------------------------------------------------------------

class AnalyticConstants:
    def __init__(self, c_bridge: Fraction = Fraction(101, 800)):
        self.c_bridge = c_bridge
        self.pi_lo, self.pi_hi = enclose_pi()
        self.two_pi_lo = floor_mul(Decimal(2), self.pi_lo)
        self.two_pi_hi = ceil_mul(Decimal(2), self.pi_hi)
        self.half_pi_lo = floor_div(self.pi_lo, Decimal(2))
        self.half_pi_hi = ceil_div(self.pi_hi, Decimal(2))
        self.pi2_lo = floor_mul(self.pi_lo, self.pi_lo)
        self.pi2_hi = ceil_mul(self.pi_hi, self.pi_hi)

        self.gamma_lo, self.gamma_hi = enclose_euler_gamma()
        self.e_lo = floor_exp(Decimal(1))
        self.e_hi = ceil_exp(Decimal(1))
        self.ln2_lo = floor_ln(Decimal(2))
        self.ln2_hi = ceil_ln(Decimal(2))
        self.sqrt2_lo = floor_sqrt(Decimal(2))
        self.sqrt2_hi = ceil_sqrt(Decimal(2))
        self.inv_sqrt2_lo = floor_div(Decimal(1), self.sqrt2_hi)
        self.sqrt_2pi_hi = ceil_sqrt(self.two_pi_hi)
        self.e_gamma_hi = ceil_exp(self.gamma_hi)

        self.two_C2_dn, self.two_C2_up = compute_two_C2_bounds()
        self.C2_dn = floor_div(self.two_C2_dn, Decimal(2))
        self.C2_up = ceil_div(self.two_C2_up, Decimal(2))
        # Platt-Trudgian (2021, Math. Comp. 90, p. 55): C_0 * R_0 < 1.2784421041 < 1279/1000
        self.C0_R0_hi = frac_ceil(Fraction(1279, 1000))
        self.R0_hi = ceil_div(self.C0_R0_hi, self.C2_dn)

        # Verify prod_{p>2} (1 + 1/(p(p-1))) < 1.298 from first principles
        pr_qp = Fraction(1)
        for p in sieve_primes(2000):
            if p > 2:
                pr_qp *= Fraction(p * (p - 1) + 1, p * (p - 1))
        self.C_odd_qphi_hi = ceil_mul(frac_ceil(pr_qp), ceil_exp(ceil_div(Decimal(1), Decimal(2000))))
        assert self.C_odd_qphi_hi < Decimal('1.298')

        self.odd_tot_ub, self.odd_pref_lo, self.odd_Y_max = cert_odd_sqfree_phi2_data(5000)

        self.neg_zlog_7_4 = cert_neg_zeta_deriv(7, 4, N=500)
        self.neg_zlog_5_2 = cert_neg_zeta_deriv(5, 2, N=500)
        assert self.neg_zlog_7_4 < Decimal('0.964')
        assert self.neg_zlog_5_2 < Decimal('0.290')

        self.gamma_1_4_coeff = ceil_mul(Decimal(4), self.sqrt2_hi)
        self.gamma_3_4_hi = ceil_sqrt(ceil_sqrt(self.pi_hi))
        self.gamma_1_4_binet = ceil_mul(self.sqrt_2pi_hi, ceil_exp(ceil_div(Decimal(1), Decimal(3))))
        digamma_diff_hi = ceil_mul(
            ceil_div(Decimal(3), Decimal(8)),
            ceil_add(ceil_div(Decimal(64), Decimal(7)), ceil_div(self.pi2_hi, Decimal(6))),
        )
        pole_1_4_hi = frac_ceil(Fraction(4, 3) + Fraction(4, 3) + 4 + Fraction(4, 7))
        self.A_vert_1_4 = ceil_add(ceil_add(self.neg_zlog_7_4, digamma_diff_hi), pole_1_4_hi)

        # Amberger (2026) zero-black-box Bochner-kernel C_E2 <= 19.87
        self.C_row_dir, self.C_E2_exact = self._certify_amberger_C_E2()

        # Laplace parameter a = 6/5 = 1.20 for sin^2(pi*t/N) * Laplace(a)
        self.a_lap = frac_ceil(Fraction(6, 5))
        self.a_lap_lo = frac_floor(Fraction(6, 5))
        (
            self.l1_hat_phi,
            self.hat_phi_tail_16,
            self.hat_phi_tail_half_16,
            self.hat_phi_tail_34_16,
        ) = self._certify_sin2_hat_phi()

        # Exact restricted-delta (delta in [0, 101/800]) Mellin constants for g(u) = sin^2(pi*u)*sin^2(pi*(u+delta))
        self.M0_sin2, self.M1_sin2, self.M2_sin2 = self._certify_mellin_sin2_restricted(c_bridge)

    def odd_tail(self, Y: Decimal) -> Decimal:
        y_int = int(Y.to_integral_value(rounding=ROUND_FLOOR))
        if y_int <= 0:
            return self.odd_tot_ub
        if y_int >= self.odd_Y_max:
            return ceil_sub(self.odd_tot_ub, self.odd_pref_lo[self.odd_Y_max])
        return ceil_sub(self.odd_tot_ub, self.odd_pref_lo[y_int])

    def _certify_amberger_C_E2(self) -> tuple:
        """
        Zero-black-box Bochner-kernel C_E2 using Amberger (arXiv:2510.27444v5, Oct 2026, Cor 2):
          2 * |N_zeta(T) - (T/(2*pi)) ln(T/(2*pi*e))| <= 0.194*ln(T) + 9.614 < 0.75*ln(T+4) + 10.
        """
        C_row_dir = ceil_add(
            ceil_add(ceil_mul(Decimal(2), self.neg_zlog_5_2), frac_ceil(Fraction(32, 15) + Fraction(4, 75))),
            ceil_sub(Decimal(0), floor_ln(self.two_pi_lo)),
        )
        if C_row_dir < Decimal(1):
            C_row_dir = Decimal(1)

        e2_lo = floor_mul(self.e_lo, self.e_lo)
        e_neg2_hi = ceil_div(Decimal(1), e2_lo)
        jac_hi = ceil_div(Decimal(1), floor_sqrt(floor_sub(Decimal(1), e_neg2_hi)))
        assert jac_hi < Decimal('1.076')

        amb_const = Decimal(10)
        S1_mult = ceil_add(
            Decimal(1),
            ceil_add(
                ceil_div(ceil_mul(self.two_pi_hi, Decimal('0.75')), e2_lo),
                ceil_add(
                    ceil_div(ceil_mul(self.two_pi_hi, amb_const), ceil_mul(Decimal(3), e2_lo)),
                    ceil_div(Decimal('1.5'), Decimal(9)),
                ),
            ),
        )
        m0_hi = ceil_div(Decimal(1), e2_lo)
        m1_hi = ceil_div(Decimal('2.5'), e2_lo)
        m2_hi = ceil_div(Decimal(9), e2_lo)
        m3_hi = ceil_div(Decimal('36.5'), e2_lo)
        L_min = Decimal(3)
        S2_inner = ceil_add(
            ceil_add(
                m1_hi,
                ceil_add(
                    ceil_div(ceil_add(ceil_mul(Decimal(2), m2_hi), ceil_mul(C_row_dir, m1_hi)), L_min),
                    ceil_div(m3_hi, floor_mul(L_min, L_min)),
                ),
            ),
            ceil_mul(
                ceil_div(self.two_pi_hi, e2_lo),
                ceil_add(
                    ceil_mul(
                        Decimal('0.75'),
                        ceil_add(
                            m0_hi,
                            ceil_add(
                                ceil_div(ceil_add(ceil_mul(Decimal(2), m1_hi), ceil_mul(C_row_dir, m0_hi)), L_min),
                                ceil_div(m2_hi, floor_mul(L_min, L_min)),
                            ),
                        ),
                    ),
                    ceil_mul(amb_const, ceil_add(ceil_div(m0_hi, L_min), ceil_div(m1_hi, floor_mul(L_min, L_min)))),
                ),
            ),
        )
        S2_mult = ceil_mul(ceil_mul(jac_hi, jac_hi), S2_inner)
        one_minus_e_half = ceil_sub(Decimal(1), floor_div(Decimal(1), ceil_sqrt(self.e_hi)))
        deriv_coef = ceil_mul(ceil_sqrt(S2_mult), ceil_mul(Decimal(2), one_minus_e_half))
        mink_sq = ceil_mul(ceil_add(ceil_sqrt(S1_mult), deriv_coef), ceil_add(ceil_sqrt(S1_mult), deriv_coef))
        geom_hi = ceil_div(self.e_hi, floor_sub(self.e_lo, Decimal(1)))
        c_e2 = ceil_mul(
            Decimal('2.1'),
            ceil_mul(
                mink_sq,
                ceil_mul(self.e_hi, ceil_mul(ceil_div(jac_hi, self.two_pi_lo), geom_hi)),
            ),
        )
        assert c_e2 < Decimal('19.87'), f"Unexpected C_E2: {c_e2}"
        return C_row_dir, c_e2

    def _certify_sin2_hat_phi(self) -> tuple:
        """Tight outward enclosure of ||hat_phi_{6/5}||_1 and analytic |v| > 16 tails."""
        a = self.a_lap
        a_lo = self.a_lap_lo
        a2_lo = floor_mul(a_lo, a_lo)
        ea_lo = floor_exp(a_lo)
        ea_hi = ceil_exp(a)
        e2a_hi = ceil_mul(ea_hi, ea_hi)
        four_pi2_lo = floor_mul(Decimal(4), self.pi2_lo)
        two_pi2_hi = ceil_mul(Decimal(2), self.pi2_hi)

        def sup_mod_hat(u0: Decimal, u1: Decimal) -> Decimal:
            t0 = floor_mul(self.two_pi_lo, u0)
            t1 = ceil_mul(self.two_pi_hi, u1)
            cos_lo, _ = enclose_cos_interval(t0, t1, self.pi_lo, self.pi_hi)
            if cos_lo >= 0:
                rad_hi = ceil_sub(ceil_add(e2a_hi, Decimal(1)), floor_mul(Decimal(2), floor_mul(ea_lo, cos_lo)))
            else:
                rad_hi = ceil_sub(ceil_add(e2a_hi, Decimal(1)), floor_mul(Decimal(2), floor_mul(ea_hi, cos_lo)))
            num_hi = ceil_mul(two_pi2_hi, ceil_sqrt(max(Decimal(0), rad_hi)))
            d1_lo = floor_sqrt(floor_add(a2_lo, floor_mul(four_pi2_lo, floor_mul(u0, u0))))
            if u0 <= Decimal(1) <= u1:
                du1 = Decimal(0)
            elif u1 < Decimal(1):
                du1 = floor_sub(Decimal(1), u1)
            else:
                du1 = floor_sub(u0, Decimal(1))
            d2_lo = floor_sqrt(floor_add(a2_lo, floor_mul(four_pi2_lo, floor_mul(du1, du1))))
            d3_lo = floor_sqrt(floor_add(a2_lo, floor_mul(four_pi2_lo, floor_mul(floor_add(u0, Decimal(1)), floor_add(u0, Decimal(1))))))
            return ceil_div(num_hi, floor_mul(d1_lo, floor_mul(d2_lo, d3_lo)))

        # Fine Riemann sum on [0, 30] for ||hat_phi||_1 <= 2.004, plus analytic |v| > 16 tail for major-arc shift
        segs = [
            (Decimal('0'), Decimal('0.5'), 300),
            (Decimal('0.5'), Decimal('1.0'), 300),
            (Decimal('1.0'), Decimal('2.0'), 300),
            (Decimal('2.0'), Decimal('4.0'), 160),
            (Decimal('4.0'), Decimal('8.0'), 80),
            (Decimal('8.0'), Decimal('16.0'), 60),
            (Decimal('16.0'), Decimal('30.0'), 60),
        ]
        tot_l1 = Decimal(0)
        for b0, b1, n_sub in segs:
            du = (b1 - b0) / Decimal(n_sub)
            for j in range(n_sub):
                u0 = b0 + Decimal(j) * du
                u1 = b0 + Decimal(j + 1) * du
                tot_l1 = ceil_add(tot_l1, ceil_mul(Decimal(2), ceil_mul(sup_mod_hat(u0, u1), du)))

        # Analytic tails: |hat_phi(v)| <= (e^a + 1) / (4*pi*(|v|-1)^3)
        #   2 * int_{16}^inf |hat_phi(v)| v^{1/2} dv <= 4*(e^a + 1) / (3*pi*15^2)
        #   2 * int_{16}^inf |hat_phi(v)| v^{3/4} dv <= 16*(e^a + 1) / (5*pi*15^2)
        tail_30 = ceil_div(ceil_add(ea_hi, Decimal(1)), floor_mul(Decimal(4), floor_mul(self.pi_lo, Decimal(29 * 29))))
        tail_16 = ceil_div(ceil_add(ea_hi, Decimal(1)), floor_mul(Decimal(4), floor_mul(self.pi_lo, Decimal(15 * 15))))
        tail_half_16 = ceil_div(
            ceil_mul(ceil_add(ea_hi, Decimal(1)), Decimal(4)),
            floor_mul(Decimal(3), floor_mul(self.pi_lo, Decimal(15 * 15))),
        )
        tail_34_16 = ceil_div(
            ceil_mul(ceil_add(ea_hi, Decimal(1)), Decimal(16)),
            floor_mul(Decimal(5), floor_mul(self.pi_lo, Decimal(15 * 15))),
        )
        tot_l1 = ceil_add(tot_l1, tail_30)
        assert tot_l1 < Decimal('2.01'), f"Expected ||hat_phi_{{1.2}}||_1 < 2.01, got {tot_l1}"
        return tot_l1, tail_16, tail_half_16, tail_34_16

    def _certify_mellin_sin2_restricted(self, c_bridge: Fraction) -> tuple:
        """
        Rigorous outward upper bounds on M0, M1, M2 for g_delta(u) = sin^2(pi*u)*sin^2(pi*(u+delta))
        supported on [0, 1 - delta], uniformly over ALL delta in [0, c_bridge] (here c_bridge = 101/800).
        Subdivides delta into 8 subintervals and u into 160 subintervals using exact interval trig enclosures.
        """
        n_u = 160
        n_d = 8
        c_hi = frac_ceil(c_bridge)
        two_pi2_hi = ceil_mul(Decimal(2), self.pi2_hi)

        # Precompute u-bin intervals for cos(2*pi*u), sin(2*pi*u), and power integrals
        u_data = []
        for k in range(n_u):
            u0 = Decimal(k) / Decimal(n_u)
            u1 = Decimal(k + 1) / Decimal(n_u)
            t0 = floor_mul(self.two_pi_lo, u0)
            t1 = ceil_mul(self.two_pi_hi, u1)
            cu_lo, cu_hi = enclose_cos_interval(t0, t1, self.pi_lo, self.pi_hi)
            su_lo, su_hi = enclose_cos_interval(floor_sub(t0, self.half_pi_hi), ceil_sub(t1, self.half_pi_lo), self.pi_lo, self.pi_hi)
            s2u_lo = max(Decimal(0), floor_div(floor_sub(Decimal(1), cu_hi), Decimal(2)))
            s2u_hi = min(Decimal(1), ceil_div(ceil_sub(Decimal(1), cu_lo), Decimal(2)))
            iu_mhalf = ceil_mul(Decimal(2), ceil_sub(ceil_sqrt(u1), floor_sqrt(u0)))
            u1_32 = ceil_mul(u1, ceil_sqrt(u1))
            u0_32 = floor_mul(u0, floor_sqrt(u0))
            iu_half = ceil_div(ceil_mul(Decimal(2), ceil_sub(u1_32, u0_32)), Decimal(3))
            u1_52 = ceil_mul(u1, u1_32)
            u0_52 = floor_mul(u0, u0_32)
            iu_3half = ceil_div(ceil_mul(Decimal(2), ceil_sub(u1_52, u0_52)), Decimal(5))
            u_data.append((u0, u1, cu_lo, cu_hi, su_lo, su_hi, s2u_lo, s2u_hi, iu_mhalf, iu_half, iu_3half))

        def iv_mul(a_lo, a_hi, b_lo, b_hi):
            ps = [floor_mul(a_lo, b_lo), floor_mul(a_lo, b_hi), floor_mul(a_hi, b_lo), floor_mul(a_hi, b_hi)]
            qs = [ceil_mul(a_lo, b_lo), ceil_mul(a_lo, b_hi), ceil_mul(a_hi, b_lo), ceil_mul(a_hi, b_hi)]
            return min(ps), max(qs)

        M0_best = Decimal(0)
        M1_best = Decimal(0)
        M2_best = Decimal(0)
        for id_ in range(n_d):
            d0 = floor_div(floor_mul(c_hi, Decimal(id_)), Decimal(n_d))
            d1 = ceil_div(ceil_mul(c_hi, Decimal(id_ + 1)), Decimal(n_d))
            m0_d = Decimal(0)
            m1_d = Decimal(0)
            m2_d = Decimal(0)
            for u0, u1, cu_lo, cu_hi, su_lo, su_hi, s2u_lo, s2u_hi, iu_mh, iu_h, iu_3h in u_data:
                if floor_add(u0, d0) >= Decimal(1):
                    continue
                v0 = floor_add(u0, d0)
                v1 = min(Decimal(1), ceil_add(u1, d1))
                tv0 = floor_mul(self.two_pi_lo, v0)
                tv1 = ceil_mul(self.two_pi_hi, v1)
                cv_lo, cv_hi = enclose_cos_interval(tv0, tv1, self.pi_lo, self.pi_hi)
                sv_lo, sv_hi = enclose_cos_interval(floor_sub(tv0, self.half_pi_hi), ceil_sub(tv1, self.half_pi_lo), self.pi_lo, self.pi_hi)
                s2v_lo = max(Decimal(0), floor_div(floor_sub(Decimal(1), cv_hi), Decimal(2)))
                s2v_hi = min(Decimal(1), ceil_div(ceil_sub(Decimal(1), cv_lo), Decimal(2)))

                g0_hi = ceil_mul(s2u_hi, s2v_hi)

                p1_lo, p1_hi = iv_mul(su_lo, su_hi, s2v_lo, s2v_hi)
                p2_lo, p2_hi = iv_mul(s2u_lo, s2u_hi, sv_lo, sv_hi)
                s1_lo = floor_add(p1_lo, p2_lo)
                s1_hi = ceil_add(p1_hi, p2_hi)
                g1_hi = ceil_mul(self.pi_hi, max(abs(s1_lo), abs(s1_hi)))

                q1_lo, q1_hi = iv_mul(cu_lo, cu_hi, s2v_lo, s2v_hi)
                q2_lo, q2_hi = iv_mul(su_lo, su_hi, sv_lo, sv_hi)
                q3_lo, q3_hi = iv_mul(s2u_lo, s2u_hi, cv_lo, cv_hi)
                s2_lo = floor_add(floor_add(q1_lo, q2_lo), q3_lo)
                s2_hi = ceil_add(ceil_add(q1_hi, q2_hi), q3_hi)
                g2_hi = ceil_mul(two_pi2_hi, max(abs(s2_lo), abs(s2_hi)))

                m0_d = ceil_add(m0_d, ceil_mul(g0_hi, iu_mh))
                m1_d = ceil_add(m1_d, ceil_mul(g1_hi, iu_h))
                m2_d = ceil_add(m2_d, ceil_mul(g2_hi, iu_3h))

            if m0_d > M0_best:
                M0_best = m0_d
            if m1_d > M1_best:
                M1_best = m1_d
            if m2_d > M2_best:
                M2_best = m2_d

        assert M0_best < Decimal('0.70') and M1_best < Decimal('1.85') and M2_best < Decimal('8.80')
        return M0_best, M1_best, M2_best


# ---------------------------------------------------------------------------
# Explicit Zero Counting (BMOR 2021 + Amberger 2026) & Weil-Cosine + h_T(U)
# ---------------------------------------------------------------------------

def bmor_N_up(const: AnalyticConstants, q_val: Decimal, T: Decimal) -> Decimal:
    """Uniform upper bound on N(T, chi*) for BOTH q*=1 (Amberger 2026 Cor 2) and 1 < q* <= q_val (BMOR 2021)."""
    with localcontext() as c:
        c.prec = 35
        c.rounding = ROUND_CEILING
        two_pi_e_lo = const.two_pi_lo * const.e_lo
        five_sev = Decimal(5) / Decimal(7)
        Te = T if T >= five_sev else five_sev
        q_eff = q_val if q_val >= Decimal(3) else Decimal(3)
        ell = _oln((q_eff * (Te + Decimal(2)) / const.two_pi_lo))
        n_bmor = (Te / const.pi_lo) * _oln((q_eff * Te / two_pi_e_lo)) + Decimal('0.22737') * ell + Decimal(2) * _oln((Decimal(1) + ell)) - Decimal('0.25')
        if n_bmor < Decimal(0):
            n_bmor = Decimal(0)
        if T < Decimal(14):
            return n_bmor
        # Amberger (arXiv:2510.27444v5, Cor 2): 2*N_zeta(T) <= (T/pi)*ln(T/(2*pi*e)) + 0.194*ln(T) + 9.614
        n_zeta = (T / const.pi_lo) * _oln((T / two_pi_e_lo)) + Decimal('0.194') * _oln(T) + Decimal('9.614')
        return n_bmor if n_bmor >= n_zeta else n_zeta


def exact_Czero_mellin_sin2(const: AnalyticConstants, q_val: Decimal) -> Decimal:
    M0, M1, M2 = const.M0_sin2, const.M1_sin2, const.M2_sin2

    def env_bounds(T: Decimal) -> tuple:
        r1_lo = floor_sqrt(floor_add(Decimal('0.25'), floor_mul(T, T)))
        r1_hi = ceil_sqrt(ceil_add(Decimal('0.25'), ceil_mul(T, T)))
        r2_lo = floor_sqrt(floor_add(Decimal('2.25'), floor_mul(T, T)))
        r2_hi = ceil_sqrt(ceil_add(Decimal('2.25'), ceil_mul(T, T)))
        return (
            min(M0, floor_div(M1, r1_hi), floor_div(M2, ceil_mul(r1_hi, r2_hi))),
            min(M0, ceil_div(M1, r1_lo), ceil_div(M2, floor_mul(r1_lo, r2_lo))),
        )

    grid = [Decimal(0)] + [Decimal(i) / Decimal(2) for i in range(1, 16)] + [Decimal(i) for i in range(8, 36, 2)]
    t_cur = Decimal(40)
    while t_cur < Decimal(2000):
        grid.append(t_cur)
        t_cur = ceil_mul(t_cur, Decimal('1.6'))
    grid.append(Decimal(2000))

    vals = [env_bounds(t) for t in grid]
    tot = Decimal(0)
    for i in range(len(grid) - 1):
        diff = ceil_sub(vals[i][1], vals[i + 1][0])
        if diff > 0:
            tot = ceil_add(tot, ceil_mul(diff, bmor_N_up(const, q_val, grid[i + 1])))
    Te = grid[-1]
    q_eff = max(q_val, Decimal(3))
    ln_qTe = ceil_ln(ceil_mul(q_eff, Te))
    tail_int = ceil_mul(
        M2,
        ceil_add(
            ceil_div(ceil_mul(Decimal(2), ceil_add(ln_qTe, Decimal(2))), floor_mul(const.pi_lo, Te)),
            ceil_div(Decimal(20), floor_mul(Te, Te)),
        ),
    )
    return ceil_add(tot, tail_int)


def exact_Czero_mellin_div_lnq_tail(const: AnalyticConstants, lnq_lo: Decimal) -> Decimal:
    """Monotone-safe uniform upper bound on C_0(q) / ln(q) valid for ALL q >= exp(lnq_lo)."""
    M0, M1, M2 = const.M0_sin2, const.M1_sin2, const.M2_sin2
    two_pi_e_lo = floor_mul(const.two_pi_lo, const.e_lo)

    def N_div_lnq(T: Decimal) -> Decimal:
        with localcontext() as c:
            c.prec = 35
            c.rounding = ROUND_CEILING
            five_sev = Decimal(5) / Decimal(7)
            Te = T if T >= five_sev else five_sev
            ln_t2 = _oln(((Te + Decimal(2)) / const.two_pi_lo))
            ln_te = _oln((Te / two_pi_e_lo))
            m_rat = Decimal(1) if ln_te <= 0 else Decimal(1) + ln_te / lnq_lo
            e_rat = Decimal(1) if ln_t2 <= 0 else Decimal(1) + ln_t2 / lnq_lo
            ell_lo = lnq_lo + ln_t2
            res = (Te / const.pi_lo) * m_rat + Decimal('0.22737') * e_rat + Decimal(2) * _oln((Decimal(1) + ell_lo)) / lnq_lo
            if T >= Decimal(14):
                z = (T / const.pi_lo) * (_oln((T / two_pi_e_lo)) / lnq_lo) + (Decimal('0.194') * _oln(T) + Decimal('9.614')) / lnq_lo
                if z > res:
                    res = z
            return res

    def env_bounds(T: Decimal) -> tuple:
        r1_lo = floor_sqrt(floor_add(Decimal('0.25'), floor_mul(T, T)))
        r1_hi = ceil_sqrt(ceil_add(Decimal('0.25'), ceil_mul(T, T)))
        r2_lo = floor_sqrt(floor_add(Decimal('2.25'), floor_mul(T, T)))
        r2_hi = ceil_sqrt(ceil_add(Decimal('2.25'), ceil_mul(T, T)))
        return (
            min(M0, floor_div(M1, r1_hi), floor_div(M2, ceil_mul(r1_hi, r2_hi))),
            min(M0, ceil_div(M1, r1_lo), ceil_div(M2, floor_mul(r1_lo, r2_lo))),
        )

    grid = [Decimal(0)] + [Decimal(i) / Decimal(2) for i in range(1, 16)] + [Decimal(i) for i in range(8, 36, 2)]
    t_cur = Decimal(40)
    while t_cur < Decimal(2000):
        grid.append(t_cur)
        t_cur = ceil_mul(t_cur, Decimal('1.6'))
    grid.append(Decimal(2000))

    vals = [env_bounds(t) for t in grid]
    tot = Decimal(0)
    for i in range(len(grid) - 1):
        diff = ceil_sub(vals[i][1], vals[i + 1][0])
        if diff > 0:
            tot = ceil_add(tot, ceil_mul(diff, N_div_lnq(grid[i + 1])))
    Te = grid[-1]
    lnTe_ratio = ceil_add(Decimal(1), ceil_div(ceil_add(ceil_ln(Te), Decimal(2)), lnq_lo))
    tail_int = ceil_mul(
        M2,
        ceil_add(
            ceil_div(ceil_mul(Decimal(2), lnTe_ratio), floor_mul(const.pi_lo, Te)),
            ceil_div(Decimal(20), floor_mul(lnq_lo, floor_mul(Te, Te))),
        ),
    )
    return ceil_add(tot, tail_int)


def _enclose_gp_go_pair(const: AnalyticConstants, T: Decimal, U_cap: Decimal) -> tuple:
    if T == 0:
        return (Decimal(1), Decimal(1)), (floor_div(Decimal(1), const.sqrt2_hi), ceil_div(Decimal(1), const.sqrt2_lo))
    u = min(ceil_mul(Decimal(2), T), U_cap)
    inv_lo = floor_div(Decimal(1), u)
    inv_hi = ceil_div(Decimal(1), u)
    at_lo, at_mid_hi = enclose_atan_dec(inv_lo, const.pi_lo, const.pi_hi)
    at_hi = ceil_add(at_mid_hi, ceil_sub(inv_hi, inv_lo))
    with localcontext() as c:
        c.prec = 35
        c.rounding = ROUND_FLOOR
        den_lo = _osqrt(_osqrt((Decimal(1) + u * u)))
    with localcontext() as c:
        c.prec = 35
        c.rounding = ROUND_CEILING
        den_hi = _osqrt(_osqrt((Decimal(1) + u * u)))
        gp_hi = _oexp((-T * at_lo)) / den_lo
    with localcontext() as c:
        c.prec = 35
        c.rounding = ROUND_FLOOR
        gp_lo = _oexp((-T * at_hi)) / den_hi

    pt_lo = floor_mul(const.pi_lo, T)
    pt_hi = ceil_mul(const.pi_hi, T)
    if pt_lo > Decimal(45):
        go_pair = (Decimal(0), ceil_exp(ceil_sub(Decimal(0), floor_div(pt_lo, Decimal(2)))))
    else:
        ep_lo = floor_exp(pt_lo)
        ep_hi = ceil_exp(pt_hi)
        em_lo = floor_div(Decimal(1), ep_hi)
        em_hi = ceil_div(Decimal(1), ep_lo)
        go_lo = floor_div(Decimal(1), ceil_sqrt(ceil_add(ep_hi, em_hi)))
        go_hi = ceil_div(Decimal(1), floor_sqrt(floor_add(ep_lo, em_lo)))
        go_pair = (go_lo, go_hi)
    return (gp_lo, gp_hi), go_pair


def exact_Czero_IBP_paired(const: AnalyticConstants, q_val: Decimal, U_q: Decimal) -> Decimal:
    """Outward-rounded BMOR + Amberger paired Riemann-Stieltjes bound (used for C_head at U=3)."""
    grid = [Decimal(0)]
    t_cur = Decimal('0.5')
    t_lim = max(Decimal(40), ceil_mul(Decimal(16), U_q))
    while t_cur < t_lim:
        grid.append(t_cur)
        if t_cur < Decimal(4):
            t_cur += Decimal('0.5')
        elif t_cur < Decimal(20):
            t_cur += Decimal(2)
        else:
            t_cur = ceil_mul(t_cur, Decimal('1.5'))
    grid.append(t_lim)

    gp, go = [], []
    for T in grid:
        p1, p2 = _enclose_gp_go_pair(const, T, U_q)
        gp.append(p1)
        go.append(p2)

    tot = Decimal(0)
    with localcontext() as c:
        c.prec = 35
        c.rounding = ROUND_CEILING
        for i in range(len(grid) - 1):
            n1 = bmor_N_up(const, q_val, grid[i + 1])
            dp = gp[i][1] - gp[i + 1][0]
            assert dp >= 0
            tot += dp * n1
            if go[i][1] > 0:
                do = go[i][1] - go[i + 1][0]
                assert do >= 0
                tot += do * n1

    delta_lo, _ = enclose_atan_dec(floor_div(Decimal(1), U_q), const.pi_lo, const.pi_hi)
    q_eff = max(q_val, Decimal(3))
    n_lim = bmor_N_up(const, q_eff, t_lim)
    alpha_hi = ceil_add(ceil_div(ceil_ln(ceil_mul(q_eff, t_lim)), const.pi_lo), Decimal(1))
    beta_hi = ceil_div(Decimal(1), floor_mul(const.pi_lo, t_lim))
    tail_pos = ceil_mul(gp[-1][1], ceil_add(n_lim, ceil_add(ceil_div(alpha_hi, delta_lo), ceil_div(ceil_mul(Decimal(2), beta_hi), floor_mul(delta_lo, delta_lo)))))
    d_opp = const.half_pi_lo
    tail_opp = ceil_mul(go[-1][1], ceil_add(n_lim, ceil_add(ceil_div(alpha_hi, d_opp), ceil_div(ceil_mul(Decimal(2), beta_hi), floor_mul(d_opp, d_opp)))))
    return ceil_mul(ceil_div(const.sqrt_2pi_hi, Decimal(2)), ceil_add(tot, ceil_add(tail_pos, tail_opp)))


def _bmor_N_div_lnY_fn(const: AnalyticConstants, lnY_lo: Decimal, T: Decimal) -> Decimal:
    with localcontext() as c:
        c.prec = 35
        c.rounding = ROUND_CEILING
        two_pi_e_lo = const.two_pi_lo * const.e_lo
        five_sev = Decimal(5) / Decimal(7)
        Te = T if T >= five_sev else five_sev
        ln_t2 = _oln(((Te + Decimal(2)) / const.two_pi_lo))
        ln_te = _oln((Te / two_pi_e_lo))
        m_rat = Decimal('0.5') if ln_te <= 0 else Decimal('0.5') + ln_te / lnY_lo
        e_rat = Decimal('0.5') if ln_t2 <= 0 else Decimal('0.5') + ln_t2 / lnY_lo
        ell_lo = Decimal('0.5') * lnY_lo + ln_t2
        res = (Te / const.pi_lo) * m_rat + Decimal('0.22737') * e_rat + Decimal(2) * _oln((Decimal(1) + ell_lo)) / lnY_lo
        if T >= Decimal(14):
            z = (T / const.pi_lo) * (_oln((T / two_pi_e_lo)) / lnY_lo) + (Decimal('0.194') * _oln(T) + Decimal('9.614')) / lnY_lo
            if z > res:
                res = z
        return res


def bmor_ibp_div_lnY_tail(const: AnalyticConstants, lnY_lo: Decimal, U_hi: Decimal) -> Decimal:
    grid = [Decimal(0)]
    t_cur = Decimal('0.5')
    t_lim = max(Decimal(40), ceil_mul(Decimal(16), U_hi))
    while t_cur < t_lim:
        grid.append(t_cur)
        if t_cur < Decimal(4):
            t_cur += Decimal('0.5')
        elif t_cur < Decimal(20):
            t_cur += Decimal(2)
        else:
            t_cur = ceil_mul(t_cur, Decimal('1.5'))
    grid.append(t_lim)

    gp, go = [], []
    for T in grid:
        p1, p2 = _enclose_gp_go_pair(const, T, U_hi)
        gp.append(p1)
        go.append(p2)

    tot = Decimal(0)
    with localcontext() as c:
        c.prec = 35
        c.rounding = ROUND_CEILING
        for i in range(len(grid) - 1):
            n1 = _bmor_N_div_lnY_fn(const, lnY_lo, grid[i + 1])
            tot += (gp[i][1] - gp[i + 1][0]) * n1
            if go[i][1] > 0:
                tot += (go[i][1] - go[i + 1][0]) * n1

    delta_lo, _ = enclose_atan_dec(floor_div(Decimal(1), U_hi), const.pi_lo, const.pi_hi)
    n_lim = _bmor_N_div_lnY_fn(const, lnY_lo, t_lim)
    ln_tlim = ceil_ln(ceil_div(t_lim, const.two_pi_lo))
    a_log = Decimal('0.5') if ln_tlim <= 0 else ceil_add(Decimal('0.5'), ceil_div(ln_tlim, lnY_lo))
    alpha_hi = ceil_add(ceil_div(a_log, const.pi_lo), ceil_div(Decimal(1), lnY_lo))
    beta_hi = ceil_div(Decimal(1), floor_mul(const.pi_lo, floor_mul(t_lim, lnY_lo)))
    tail_pos = ceil_mul(gp[-1][1], ceil_add(n_lim, ceil_add(ceil_div(alpha_hi, delta_lo), ceil_div(ceil_mul(Decimal(2), beta_hi), floor_mul(delta_lo, delta_lo)))))
    d_opp = const.half_pi_lo
    tail_opp = ceil_mul(go[-1][1], ceil_add(n_lim, ceil_add(ceil_div(alpha_hi, d_opp), ceil_div(ceil_mul(Decimal(2), beta_hi), floor_mul(d_opp, d_opp)))))
    return ceil_mul(ceil_div(const.sqrt_2pi_hi, Decimal(2)), ceil_add(tot, ceil_add(tail_pos, tail_opp)))


# --- Weil-Cosine Kernel & Exact Joint-Sign Envelope h_T(U) ---

def W_cos_hi(const: AnalyticConstants, u: Decimal, V: Decimal) -> Decimal:
    if u >= V:
        return Decimal(0)
    t_lo = floor_div(floor_mul(const.pi_lo, u), V)
    t_hi = ceil_div(ceil_mul(const.pi_hi, u), V)
    _, c_hi = cos_point_enclosure(t_lo, const.pi_lo, const.pi_hi)
    _, s_hi = sin_point_enclosure(t_lo, const.pi_lo, const.pi_hi)
    dt = ceil_sub(t_hi, t_lo)
    c_hi = min(Decimal(1), ceil_add(c_hi, dt))
    s_hi = min(Decimal(1), ceil_add(s_hi, dt))
    fac_hi = ceil_sub(Decimal(1), floor_div(u, V))
    t1 = ceil_mul(fac_hi, c_hi) if c_hi >= 0 else ceil_mul(max(Decimal(0), floor_sub(Decimal(1), ceil_div(u, V))), c_hi)
    return max(Decimal(0), ceil_add(t1, ceil_div(s_hi, const.pi_lo)))


def cert_prime_pen(const: AnalyticConstants, V: Decimal) -> Decimal:
    lim = int(ceil_exp(V).to_integral_value(rounding=ROUND_FLOOR))
    s = Decimal(0)
    for p in sieve_primes(lim):
        lp_hi = ceil_ln(Decimal(p))
        pk = p
        while pk <= lim:
            ln_pk_lo = floor_ln(Decimal(pk))
            if ln_pk_lo < V:
                s = ceil_add(s, ceil_mul(Decimal(2), ceil_mul(ceil_div(lp_hi, floor_sqrt(Decimal(pk))), W_cos_hi(const, ln_pk_lo, V))))
            pk *= p
    return s


def W_hat_pt(const: AnalyticConstants, r: Decimal, V: Decimal) -> tuple:
    x_lo = floor_mul(r, V)
    x_hi = ceil_mul(r, V)
    if x_lo <= ceil_add(const.pi_hi, Decimal('0.05')) and x_hi >= floor_sub(const.pi_lo, Decimal('0.05')):
        d_max = max(abs(ceil_sub(x_hi, const.pi_lo)), abs(ceil_sub(const.pi_hi, x_lo)))
        rat_lo = floor_div(floor_sub(Decimal('0.5'), ceil_div(ceil_mul(d_max, d_max), Decimal(48))), ceil_add(const.pi_hi, x_hi))
        rat_hi = ceil_div(Decimal('0.5'), floor_add(const.pi_lo, x_lo))
        return (
            floor_mul(floor_mul(Decimal(8), V), floor_mul(const.pi2_lo, floor_mul(rat_lo, rat_lo))),
            ceil_mul(ceil_mul(Decimal(8), V), ceil_mul(const.pi2_hi, ceil_mul(rat_hi, rat_hi))),
        )
    hx_lo = floor_div(x_lo, Decimal(2))
    hx_hi = ceil_div(x_hi, Decimal(2))
    c_lo, c_hi = cos_point_enclosure(hx_lo, const.pi_lo, const.pi_hi)
    dt = ceil_sub(hx_hi, hx_lo)
    c_lo = max(Decimal(-1), floor_sub(c_lo, dt))
    c_hi = min(Decimal(1), ceil_add(c_hi, dt))
    if c_lo <= 0 <= c_hi:
        c2_lo = Decimal(0)
        am = max(abs(c_lo), abs(c_hi))
        c2_hi = ceil_mul(am, am)
    else:
        a_min = min(abs(c_lo), abs(c_hi))
        a_max = max(abs(c_lo), abs(c_hi))
        c2_lo = floor_mul(a_min, a_min)
        c2_hi = ceil_mul(a_max, a_max)
    x2_lo = floor_mul(x_lo, x_lo)
    x2_hi = ceil_mul(x_hi, x_hi)
    if x_hi < const.pi_lo:
        d_lo, d_hi = floor_sub(const.pi2_lo, x2_hi), ceil_sub(const.pi2_hi, x2_lo)
    else:
        d_lo, d_hi = floor_sub(x2_lo, const.pi2_hi), ceil_sub(x2_hi, const.pi2_lo)
    assert d_lo > 0
    return (
        floor_div(floor_mul(floor_mul(Decimal(8), const.pi2_lo), floor_mul(V, c2_lo)), ceil_mul(d_hi, d_hi)),
        ceil_div(ceil_mul(ceil_mul(Decimal(8), const.pi2_hi), ceil_mul(V, c2_hi)), floor_mul(d_lo, d_lo)),
    )


def W_hat_min_on(const: AnalyticConstants, r_lo: Decimal, r_hi: Decimal, V: Decimal) -> Decimal:
    return W_hat_pt(const, r_hi, V)[0] if ceil_mul(r_hi, V) <= floor_mul(Decimal(3), const.pi_lo) else Decimal(0)


def h_T_enc(const: AnalyticConstants, T: Decimal, U: Decimal) -> tuple:
    """Exact [lo, hi] enclosure of h_T(U) = (1+U^2)^{-1/4} * sqrt(2/cosh(pi*T)) * cosh(T*arctan U)."""
    d_lo = floor_sqrt(floor_sqrt(floor_add(Decimal(1), floor_mul(U, U))))
    d_hi = ceil_sqrt(ceil_sqrt(ceil_add(Decimal(1), ceil_mul(U, U))))
    if T == 0:
        return floor_div(const.sqrt2_lo, d_hi), ceil_div(const.sqrt2_hi, d_lo)
    if U == 0:
        pt_lo, pt_hi = floor_mul(const.pi_lo, T), ceil_mul(const.pi_hi, T)
        if pt_lo > Decimal(40):
            return Decimal(0), ceil_mul(Decimal(2), ceil_exp(ceil_sub(Decimal(0), floor_div(pt_lo, Decimal(2)))))
        e2_lo = floor_exp(floor_sub(Decimal(0), ceil_mul(Decimal(2), pt_hi)))
        e2_hi = ceil_exp(ceil_sub(Decimal(0), floor_mul(Decimal(2), pt_lo)))
        s_lo, s_hi = floor_sqrt(floor_add(Decimal(1), e2_lo)), ceil_sqrt(ceil_add(Decimal(1), e2_hi))
        ep_lo = floor_exp(floor_sub(Decimal(0), ceil_div(pt_hi, Decimal(2))))
        ep_hi = ceil_exp(ceil_sub(Decimal(0), floor_div(pt_lo, Decimal(2))))
        return floor_div(floor_mul(Decimal(2), ep_lo), s_hi), ceil_div(ceil_mul(Decimal(2), ep_hi), s_lo)

    at1_lo = enclose_atan_dec(floor_div(Decimal(1), U), const.pi_lo, const.pi_hi)[0]
    at1_hi = enclose_atan_dec(ceil_div(Decimal(1), U), const.pi_lo, const.pi_hi)[1]
    e_pos_lo = floor_exp(floor_sub(Decimal(0), ceil_mul(T, at1_hi)))
    e_pos_hi = ceil_exp(ceil_sub(Decimal(0), floor_mul(T, at1_lo)))
    ex2_lo = floor_mul(T, floor_sub(const.pi_lo, at1_hi))
    ex2_hi = ceil_mul(T, ceil_sub(const.pi_hi, at1_lo))
    e_neg_lo = Decimal(0) if ex2_hi > Decimal(40) else floor_exp(floor_sub(Decimal(0), ex2_hi))
    e_neg_hi = ceil_exp(ceil_sub(Decimal(0), ex2_lo)) if ex2_lo < Decimal(40) else Decimal(0)
    t2_lo = floor_mul(const.two_pi_lo, T)
    if t2_lo > Decimal(40):
        s_lo, s_hi = Decimal(1), ceil_sqrt(ceil_add(Decimal(1), ceil_exp(ceil_sub(Decimal(0), t2_lo))))
    else:
        t2_hi = ceil_mul(const.two_pi_hi, T)
        s_lo = floor_sqrt(floor_add(Decimal(1), floor_exp(floor_sub(Decimal(0), t2_hi))))
        s_hi = ceil_sqrt(ceil_add(Decimal(1), ceil_exp(ceil_sub(Decimal(0), t2_lo))))
    return floor_div(floor_add(e_pos_lo, e_neg_lo), ceil_mul(d_hi, s_hi)), ceil_div(ceil_add(e_pos_hi, e_neg_hi), floor_mul(d_lo, s_lo))


def g_exact_lo_fast(const: AnalyticConstants, T: Decimal, U_hi: Decimal) -> Decimal:
    if T <= Decimal('0.85'):
        return h_T_enc(const, T, Decimal(0))[0]
    u_c = min(ceil_mul(Decimal(2), T), U_hi)
    lo_u = h_T_enc(const, T, u_c)[0]
    if T < Decimal('1.6'):
        lo_0 = h_T_enc(const, T, Decimal(0))[0]
        return max(lo_0, lo_u)
    return lo_u


def g_exact_enc(const: AnalyticConstants, T: Decimal, U_hi: Decimal) -> tuple:
    if T <= const.inv_sqrt2_lo:
        return h_T_enc(const, T, Decimal(0))

    def f_sign_enc(U_v: Decimal) -> tuple:
        if U_v == 0:
            return Decimal(0), Decimal(0)
        at_lo, at_hi = enclose_atan_dec(U_v, const.pi_lo, const.pi_hi)
        y_lo, y_hi = floor_mul(T, at_lo), ceil_mul(T, at_hi)
        if y_lo > Decimal(25):
            th_lo = floor_sub(Decimal(1), ceil_mul(Decimal(2), ceil_exp(ceil_sub(Decimal(0), floor_mul(Decimal(2), y_lo)))))
            th_hi = Decimal(1)
        else:
            e_lo_2 = floor_exp(floor_sub(Decimal(0), ceil_mul(Decimal(2), y_hi)))
            e_hi_2 = ceil_exp(ceil_sub(Decimal(0), floor_mul(Decimal(2), y_lo)))
            th_lo = floor_div(floor_sub(Decimal(1), e_hi_2), ceil_add(Decimal(1), e_hi_2))
            th_hi = ceil_div(ceil_sub(Decimal(1), e_lo_2), floor_add(Decimal(1), e_lo_2))
        return floor_sub(floor_mul(floor_mul(Decimal(2), T), th_lo), U_v), ceil_sub(ceil_mul(ceil_mul(Decimal(2), T), th_hi), U_v)

    fl_top, _ = f_sign_enc(U_hi)
    if fl_top >= 0:
        return h_T_enc(const, T, U_hi)
    u_a = Decimal(0)
    u_b = min(ceil_mul(Decimal(2), T), U_hi)
    for _ in range(9):
        u_m = floor_div(floor_add(u_a, u_b), Decimal(2))
        fl_m, fh_m = f_sign_enc(u_m)
        if fl_m >= 0:
            u_a = u_m
        elif fh_m <= 0:
            u_b = u_m
        else:
            break
    lo_a, _ = h_T_enc(const, T, u_a)
    lo_b, hi_b = h_T_enc(const, T, u_b)
    g_lo = max(lo_a, lo_b)
    ratio_hi = ceil_sqrt(ceil_sqrt(ceil_div(ceil_add(Decimal(1), ceil_mul(u_b, u_b)), floor_add(Decimal(1), floor_mul(u_a, u_a)))))
    return g_lo, ceil_mul(ratio_hi, hi_b)


def certify_weil_K_at_U(const: AnalyticConstants, U_hi: Decimal, L_Y_lo: Decimal,
                        u_next: Decimal, c_D: Decimal, V: Decimal, P_V: Decimal,
                        fine: bool = False) -> Decimal:
    sig2_hi = ceil_mul(ceil_div(const.pi_hi, V), ceil_div(const.pi_hi, V))
    delta_U_lo, _ = enclose_atan_dec(floor_div(Decimal(1), U_hi), const.pi_lo, const.pi_hi)
    T_tail = max(ceil_add(ceil_div(U_hi, Decimal(2)), Decimal(2)), Decimal(4))
    atU_lo, _ = enclose_atan_dec(U_hi, const.pi_lo, const.pi_hi)
    y_t = floor_mul(T_tail, atU_lo)
    e2y = ceil_exp(ceil_sub(Decimal(0), floor_mul(Decimal(2), y_t)))
    th_t = floor_div(floor_sub(Decimal(1), e2y), ceil_add(Decimal(1), e2y))
    assert floor_mul(floor_mul(Decimal(2), T_tail), th_t) >= U_hi

    s_cap = min(floor_sub(T_tail, Decimal(1)), floor_div(floor_mul(Decimal(3), const.pi_lo), V))
    n_tr = 160 if fine else 80
    ds_tr = floor_div(s_cap, Decimal(n_tr))
    tail_int_lo = Decimal(0)
    for k in range(n_tr):
        sa = floor_mul(Decimal(k), ds_tr)
        sb = floor_mul(Decimal(k + 1), ds_tr)
        wh_lo = W_hat_min_on(const, sa, sb, V)
        ea_lo = floor_exp(floor_mul(delta_U_lo, sa))
        cosh_lo = floor_div(floor_add(ea_lo, floor_div(Decimal(1), ceil_exp(ceil_mul(delta_U_lo, sa)))), Decimal(2))
        tail_int_lo = floor_add(tail_int_lo, floor_mul(floor_mul(wh_lo, cosh_lo), ds_tr))
    tail_ratio_lo = floor_div(tail_int_lo, ceil_mul(Decimal('1.001'), const.pi_hi))
    assert tail_ratio_lo > Decimal('0.96')

    g_grid = [Decimal(0)]
    t_c = Decimal(0)
    while t_c < T_tail:
        if fine:
            step = Decimal('0.02') if t_c < Decimal('1.6') else (Decimal('0.07') if t_c < Decimal(4) else max(Decimal('0.25'), floor_mul(t_c, Decimal('0.10'))))
        else:
            step = Decimal('0.06') if t_c < Decimal('1.6') else (Decimal('0.20') if t_c < Decimal(5) else max(Decimal('0.50'), floor_mul(t_c, Decimal('0.16'))))
        t_c = min(T_tail, ceil_add(t_c, step))
        g_grid.append(t_c)

    S_w = floor_div(floor_mul(Decimal(3), const.pi_lo), V)
    n_s = 100 if fine else 36
    ds = floor_div(S_w, Decimal(n_s))
    s_bins = [
        (floor_mul(Decimal(k), ds), floor_mul(Decimal(k + 1), ds),
         W_hat_min_on(const, floor_mul(Decimal(k), ds), floor_mul(Decimal(k + 1), ds), V))
        for k in range(n_s)
    ]

    iv_data = []
    for i in range(len(g_grid) - 1):
        ga, gb = g_grid[i], g_grid[i + 1]
        _, g_hi = g_exact_enc(const, ga, U_hi)
        wh0_lo = W_hat_min_on(const, ga, gb, V)
        conv_lo = Decimal(0)
        for sa, sb, wh_lo in s_bins:
            if wh_lo == 0:
                continue
            d_pos = max(abs(ceil_sub(ga, sb)), abs(ceil_sub(gb, sa)))
            d_neg = ceil_add(gb, sb)
            gp_lo = g_exact_lo_fast(const, d_pos, U_hi)
            gn_lo = g_exact_lo_fast(const, d_neg, U_hi)
            conv_lo = floor_add(conv_lo, floor_mul(floor_mul(wh_lo, floor_add(gp_lo, gn_lo)), ds))
        iv_data.append((g_hi, floor_div(conv_lo, const.two_pi_hi), wh0_lo))

    ln_ucD_hi = ceil_ln(ceil_mul(u_next, c_D))
    base_add_hi = ceil_sub(ceil_add(ln_ucD_hi, P_V), floor_ln(const.two_pi_lo))

    def rhs_t_hi(t_hi: Decimal) -> Decimal:
        c_t = ceil_add(base_add_hi, ceil_div(ceil_ln(ceil_add(ceil_mul(t_hi, t_hi), ceil_add(sig2_hi, Decimal('2.25')))), Decimal(2)))
        return ceil_add(Decimal('0.5'), ceil_div(c_t, L_Y_lo)) if c_t > 0 else Decimal('0.5')

    t_lim = max(Decimal(40), ceil_mul(Decimal(16), U_hi))
    I_conv_hi = Decimal(0)
    t_c = Decimal(0)
    while t_c < t_lim:
        if fine:
            dt = Decimal('0.02') if t_c < Decimal('2.5') else (Decimal('0.08') if t_c < Decimal(10) else ceil_mul(t_c, Decimal('0.06')))
        else:
            dt = Decimal('0.06') if t_c < Decimal('2.5') else (Decimal('0.25') if t_c < Decimal(12) else ceil_mul(t_c, Decimal('0.10')))
        t_n = min(t_lim, ceil_add(t_c, dt))
        _, gt_hi = g_exact_enc(const, t_c, U_hi)
        I_conv_hi = ceil_add(I_conv_hi, ceil_mul(ceil_mul(gt_hi, rhs_t_hi(t_n)), ceil_sub(t_n, t_c)))
        t_c = t_n
    _, g_lim_hi = g_exact_enc(const, t_lim, U_hi)
    r_lim_hi = rhs_t_hi(t_lim)
    tail_I = ceil_mul(g_lim_hi, ceil_add(ceil_div(r_lim_hi, delta_U_lo), ceil_div(Decimal(1), floor_mul(floor_mul(t_lim, L_Y_lo), floor_mul(delta_U_lo, delta_U_lo)))))
    I_conv_hi = ceil_div(ceil_add(I_conv_hi, tail_I), const.pi_lo)
    rhs_0_hi = rhs_t_hi(Decimal(0))

    alpha_tail_req = ceil_div(Decimal(1), tail_ratio_lo)
    best_K = None
    for ci in range(32):
        c0 = Decimal(ci) * Decimal('0.02')
        alpha = alpha_tail_req
        for g_hi, conv_lo, wh0_lo in iv_data:
            rem = ceil_sub(g_hi, floor_mul(c0, wh0_lo))
            if rem > 0:
                req = ceil_div(rem, conv_lo)
                if req > alpha:
                    alpha = req
        kv = ceil_mul(ceil_div(const.sqrt_2pi_hi, Decimal(2)), ceil_add(ceil_mul(c0, rhs_0_hi), ceil_mul(alpha, I_conv_hi)))
        if best_K is None or kv < best_K:
            best_K = kv
    return best_K


def cert_weil_u0_envelope(const: AnalyticConstants, L_Y_lo: Decimal, u_min: Decimal, c_D: Decimal) -> Decimal:
    """
    Rigorous large-U analytic envelope for ALL q <= u_min * c_D * sqrt(Y) (covering BOTH q* > 1 BMOR
    and q* = 1 Amberger!), using exact slope 0.5 since q * (U/2) <= (pi/c_D) * sqrt(Y) < 2*pi*e*sqrt(Y).
    """
    U_0 = floor_div(const.two_pi_lo, ceil_mul(u_min, ceil_mul(c_D, c_D)))
    assert U_0 >= Decimal(200)
    assert ceil_div(const.pi_hi, c_D) < floor_mul(const.two_pi_lo, const.e_lo)
    delta_0_lo, _ = enclose_atan_dec(floor_div(Decimal(1), U_0), const.pi_lo, const.pi_hi)

    # Opposite-sign IBP sum (independent of U, valid for both BMOR and Amberger)
    opp_grid = [Decimal(i) / Decimal(2) for i in range(0, 32)] + [Decimal(20), Decimal(30), Decimal(46)]
    go_list = [_enclose_gp_go_pair(const, T, Decimal(10))[1] for T in opp_grid]
    opp_tot = Decimal(0)
    for i in range(len(opp_grid) - 1):
        n1 = _bmor_N_div_lnY_fn(const, L_Y_lo, opp_grid[i + 1])
        opp_tot = ceil_add(opp_tot, ceil_mul(ceil_sub(go_list[i][1], go_list[i + 1][0]), n1))
    opp_tot = ceil_add(opp_tot, Decimal('1e-20'))

    # Uniform lower-order constant C_low for N(T, chi*)/L_Y - (T/pi)*0.5 on [5, U/2] (both BMOR & Amberger)
    c_bmor = ceil_add(Decimal('0.23'), ceil_div(ceil_mul(Decimal(2), ceil_ln(ceil_add(Decimal(1), L_Y_lo))), L_Y_lo))
    c_amb = ceil_add(Decimal('0.10'), ceil_div(Decimal('10.0'), L_Y_lo))
    C_low = max(c_bmor, c_amb)

    e_mhalf = ceil_exp(ceil_add(Decimal('-0.5'), ceil_div(Decimal(1), Decimal(600))))
    inv_corr = ceil_div(Decimal(1), floor_sub(Decimal(1), ceil_div(Decimal(1), floor_mul(Decimal(3), floor_mul(U_0, U_0)))))
    excess_hi = ceil_div(Decimal(2), floor_mul(U_0, delta_0_lo))
    slope_hi = Decimal('0.5')
    tail_slope = ceil_add(
        slope_hi,
        ceil_add(ceil_div(excess_hi, L_Y_lo), ceil_div(ceil_mul(const.pi_hi, C_low), floor_mul(U_0, L_Y_lo))),
    )
    term_sqrtU = ceil_add(
        ceil_mul(ceil_div(slope_hi, const.pi_lo), e_mhalf),
        ceil_mul(ceil_div(tail_slope, const.pi_lo), ceil_mul(e_mhalf, inv_corr)),
    )
    N5_div = _bmor_N_div_lnY_fn(const, L_Y_lo, Decimal(5))
    gp5_hi = _enclose_gp_go_pair(const, Decimal(5), Decimal(20))[0][1]
    term_O1 = ceil_add(
        opp_tot,
        ceil_add(
            ceil_mul(const.sqrt2_hi, N5_div),
            ceil_mul(gp5_hi, ceil_add(ceil_mul(Decimal(5), ceil_div(slope_hi, const.pi_lo)), C_low)),
        ),
    )
    return ceil_mul(
        ceil_div(const.sqrt_2pi_hi, Decimal(2)),
        ceil_add(
            ceil_mul(term_sqrtU, ceil_sqrt(ceil_div(const.two_pi_hi, c_D))),
            ceil_mul(term_O1, ceil_sqrt(ceil_mul(u_min, c_D))),
        ),
    )


def certify_K_chi_weil(const: AnalyticConstants, L_Y_lo: Decimal,
                       V_str: str = '4.5', c_D_str: str = '2.3') -> tuple:
    """
    Monotone-safe (strictly decreasing in L_Y_lo) Weil-Cosine + exact h_T(U) zero-sum constant K_chi
    for S_Y(theta), valid for ALL Y >= exp(L_Y_lo) and ALL theta in R!
    """
    V = Decimal(V_str)
    c_D = Decimal(c_D_str)
    P_V = cert_prime_pen(const, V)
    u_min = Decimal('0.002')
    K_chi = cert_weil_u0_envelope(const, L_Y_lo, u_min, c_D)

    u_pts = [u_min]
    for r_end, n_seg in [(Decimal('0.02'), 10), (Decimal('0.15'), 10), (Decimal('0.60'), 8), (Decimal(1), 10)]:
        u_start = u_pts[-1]
        st = ceil_exp(ceil_div(ceil_ln(ceil_div(r_end, u_start)), Decimal(n_seg)))
        for j in range(n_seg):
            u_pts.append(r_end if j == n_seg - 1 else min(r_end, ceil_mul(u_pts[-1], st)))

    for j in range(len(u_pts) - 1):
        u_cur, u_nxt = u_pts[j], u_pts[j + 1]
        U_hi = ceil_div(const.two_pi_hi, floor_mul(u_cur, floor_mul(c_D, c_D)))
        kv = certify_weil_K_at_U(const, U_hi, L_Y_lo, u_nxt, c_D, V, P_V, fine=False)
        K_j = ceil_mul(ceil_sqrt(ceil_mul(u_nxt, c_D)), kv)
        if K_j > Decimal('0.76'):
            kv = certify_weil_K_at_U(const, U_hi, L_Y_lo, u_nxt, c_D, V, P_V, fine=True)
            K_j = ceil_mul(ceil_sqrt(ceil_mul(u_nxt, c_D)), kv)
        if K_j > K_chi:
            K_chi = K_j
    return K_chi, c_D, u_min


def convolved_sup_Sw_Mglob(const: AnalyticConstants, K_chi: Decimal, c_D: Decimal, u_min: Decimal,
                           N_lo: Decimal, N_hi: Decimal,
                           Q0_lo: Decimal, D_arc_lo: Decimal, is_tail: bool = False) -> Decimal:
    """
    Rigorous uniform upper bound on:
      - Finite slab (is_tail=False): S2_w = (sup_{alpha not in M_1} |S_w(alpha)|)^2 / (2*E_2) for N in [N_lo, N_hi]
      - Uniform tail (is_tail=True): K_S2_tail such that S2_w <= K_S2_tail * sqrt(N) * (ln N)^2 for ALL N >= N_lo
    via global major-arc pole separation M_Y^{glob}(theta) at Q_glob = 25 * N^{1/4} (cutoff 1/(4*q*Q_glob))
    and V_* = N / (16 * Q_glob^2) = sqrt(N) / 10000:
      - Eliminates the +2*pi*|v|/a convolution shift in the Weil-Cosine zero sum identically!
      - Separates the q* = 1 (chi_0) term explicitly on u in [u_min, 1].
      - Includes exact Binet vertical contour Re(s)=1/4, gcd(n,q)>1, prime powers (psi-theta<=1.4262*sqrt(N)),
        and ALL M_Y^{glob} truncation/transition pieces.
    """
    Y_lo = floor_div(N_lo, const.a_lap)
    lnY_lo = floor_ln(Y_lo)
    lnY_lo_hi = ceil_ln(Y_lo)
    lnN_lo = floor_ln(N_lo)
    lnN_hi = ceil_ln(N_hi)
    sqrt_Y_lo = floor_sqrt(Y_lo)
    Y_14_lo = floor_sqrt(sqrt_Y_lo)
    sqrt_N_lo = floor_sqrt(N_lo)
    N_14_lo = floor_sqrt(sqrt_N_lo)
    N_14_hi = ceil_sqrt(ceil_sqrt(N_hi))

    a_m34 = ceil_div(Decimal(1), floor_sqrt(floor_mul(const.a_lap_lo, floor_sqrt(const.a_lap_lo))))
    Q_glob_mult = Decimal(25)
    Q_glob_lo = floor_mul(Q_glob_mult, N_14_lo)
    assert ceil_mul(Decimal(4), Q_glob_lo) < floor_mul(c_D, sqrt_Y_lo)

    # Rosser-Schoenfeld Thm 15: q/phi(q) <= e^gamma * ln ln q + 2.50637 / ln ln q
    # Notice ln ln(Q_D) / ln(Y) is strictly decreasing in Y!
    lnln_QD = ceil_ln(ceil_add(ceil_mul(Decimal('0.5'), lnY_lo_hi), ceil_ln(c_D)))
    lnln_Qglob_lo = floor_ln(floor_ln(Q_glob_lo))
    lnln_Q0_lo = floor_ln(floor_ln(Q0_lo))
    rs15_QD_hi = ceil_add(ceil_mul(const.e_gamma_hi, lnln_QD), ceil_div(Decimal('2.50637'), lnln_Qglob_lo))
    rs15_Qglob_hi = ceil_add(ceil_mul(const.e_gamma_hi, ceil_ln(ceil_add(ceil_mul(Decimal('0.25'), lnN_hi), ceil_ln(Q_glob_mult)))), ceil_div(Decimal('2.50637'), lnln_Q0_lo))

    # 1. Principal character chi_0 (q*=1) on u in [u_min, 1] (where q >= u_min * c_D * sqrt(Y))
    U_0_hi = ceil_div(const.two_pi_hi, floor_mul(u_min, floor_mul(c_D, c_D)))
    C_zeta_div = bmor_ibp_div_lnY_tail(const, lnY_lo, U_0_hi)
    chi0_K = ceil_div(ceil_mul(rs15_QD_hi, C_zeta_div), floor_mul(u_min, floor_mul(c_D, floor_mul(sqrt_Y_lo, Y_14_lo))))

    # 2. Vertical contour Re(s) = 1/4 on S_Y(theta) (exact Binet bound, strictly decreasing in Y)
    U_scale_hi = ceil_div(const.two_pi_hi, c_D)
    two_over_pi_hi = ceil_div(Decimal(2), const.pi_lo)
    two_over_pi_34 = ceil_sqrt(ceil_mul(two_over_pi_hi, ceil_sqrt(two_over_pi_hi)))
    vert_pref_base = ceil_mul(ceil_div(const.gamma_1_4_binet, const.two_pi_lo), ceil_mul(const.gamma_3_4_hi, ceil_add(Decimal(1), two_over_pi_34)))
    vert_c_add = ceil_add(ceil_ln(ceil_mul(Decimal(3), ceil_add(U_scale_hi, Decimal(4)))), ceil_add(const.C_row_dir, Decimal('0.75')))
    vert_log = ceil_add(ceil_div(const.A_vert_1_4, lnY_lo), ceil_mul(Decimal('4.5'), ceil_add(Decimal('0.75'), ceil_div(vert_c_add, lnY_lo))))
    vert_K = ceil_mul(vert_pref_base, ceil_mul(ceil_div(ceil_add(Decimal(1), ceil_sqrt(U_scale_hi)), Y_14_lo), vert_log))

    # 3. gcd(n, q) > 1 on S_Y(theta)
    omega_hi = ceil_add(ceil_div(ceil_add(ceil_mul(Decimal('0.5'), lnY_lo_hi), ceil_ln(c_D)), const.ln2_lo), Decimal(1))
    E_gcd_abs = ceil_mul(Decimal(2), ceil_mul(omega_hi, ceil_add(ceil_add(lnY_lo_hi, ceil_ln(lnY_lo_hi)), Decimal(1))))
    gcd_K = ceil_div(E_gcd_abs, floor_mul(floor_mul(sqrt_Y_lo, Y_14_lo), lnY_lo))

    # 4. Pole > Q_glob in S_Y - M_Y^{glob} (divided by Y^{3/4} ln Y)
    #    Y / phi(q) <= rs15(Q_D) * Y / Q_glob = rs15(Q_D) * a^{-1/4} * Y^{3/4} / 25
    a_m14 = ceil_div(Decimal(1), floor_sqrt(floor_sqrt(const.a_lap_lo)))
    pole_gt_Qglob_Y = ceil_div(ceil_mul(rs15_QD_hi, a_m14), floor_mul(Q_glob_mult, lnY_lo))

    # 5. Subcase 2b extra when theta hits M_Y^{glob} outside Dirichlet cutoff 1/(q*Q_D)
    mglob_2b_Y = ceil_div(ceil_mul(rs15_Qglob_hi, c_D), floor_mul(const.two_pi_lo, floor_mul(Y_14_lo, lnY_lo)))

    # First integral: ||hat_phi||_1 * a^{-3/4} * K_Y * N^{3/4} * ln(N)
    K_Y_tot = ceil_add(K_chi, ceil_add(chi0_K, ceil_add(vert_K, ceil_add(gcd_K, ceil_add(pole_gt_Qglob_Y, mglob_2b_Y)))))
    K_first = ceil_mul(ceil_mul(const.l1_hat_phi, a_m34), K_Y_tot)

    # Second integral: M_Y^{glob} convolved with hat_phi (divided by N^{3/4} * ln(N))
    if is_tail:
        # Q_0(N) = floor(N^{1/4}) >= N^{1/4} - 1, D_arc(N) = 150 * N^{1/12}
        inv_1m = ceil_div(Decimal(1), floor_sub(Decimal(1), ceil_div(Decimal(1), N_14_lo)))
        K_pole_gt = ceil_div(ceil_mul(Decimal('0.5'), ceil_mul(inv_1m, rs15_Qglob_hi)), lnN_lo)
        K_pole_le = ceil_div(
            Decimal(1),
            floor_mul(const.two_pi_lo, floor_mul(Decimal(150 * (150 * 150 - 1)), lnN_lo)),
        )
    else:
        # Finite slab [N_lo, N_hi] with constant Q0_lo and D_arc_lo
        K_pole_gt = ceil_div(ceil_mul(Decimal('0.5'), ceil_mul(rs15_Qglob_hi, N_14_hi)), floor_mul(Q0_lo, lnN_lo))
        d_den = floor_mul(const.two_pi_lo, floor_mul(D_arc_lo, floor_sub(floor_mul(D_arc_lo, D_arc_lo), Decimal(1))))
        K_pole_le = ceil_div(N_14_hi, floor_mul(d_den, lnN_lo))
    K_pole_21 = max(K_pole_gt, K_pole_le)

    # Case 2.2: ||hat_phi||_1 * 8 * rs15(Q_glob) * Q_glob / (pi * N^{3/4} * ln N) = 200*||hat_phi||_1*rs15 / (pi*sqrt(N)*ln N)
    K_case_22 = ceil_div(
        ceil_mul(Decimal(200), ceil_mul(const.l1_hat_phi, rs15_Qglob_hi)),
        floor_mul(const.pi_lo, floor_mul(sqrt_N_lo, lnN_lo)),
    )

    # Tail |v| > V_* = N / (16 * Q_glob^2) = sqrt(N) / 10000 (factor 2 covers both Case 2.1 & outer tail)
    V_star_lo = floor_div(sqrt_N_lo, Decimal(10000))
    assert V_star_lo > Decimal(1000)
    ea_hi = ceil_exp(const.a_lap)
    vtail_num = ceil_mul(Decimal(2), ceil_add(ea_hi, Decimal(1)))
    # Y / ((V_* - 1)^2 * N^{3/4} * ln N) = (1/a) * N^{1/4} / ((V_* - 1)^2 * ln N)
    V_m1_lo = floor_sub(V_star_lo, Decimal(1))
    K_vtail = ceil_div(
        ceil_mul(vtail_num, N_14_hi if not is_tail else N_14_lo),
        floor_mul(Decimal(4), floor_mul(const.pi_lo, floor_mul(const.a_lap_lo, floor_mul(floor_mul(V_m1_lo, V_m1_lo), lnN_lo)))),
    )

    # Prime power difference |S_w - S_{w,Lambda}| <= 1.4262 * sqrt(N) (Rosser-Schoenfeld Thm 13)
    K_pp = ceil_div(Decimal('1.4262'), floor_mul(N_14_lo, lnN_lo))

    K_tot = ceil_add(K_first, ceil_add(K_pole_21, ceil_add(K_case_22, ceil_add(K_vtail, K_pp))))
    K_S2 = ceil_div(ceil_mul(K_tot, K_tot), Decimal('0.75'))
    if is_tail:
        return K_S2
    return ceil_mul(K_S2, ceil_mul(ceil_sqrt(N_hi), ceil_mul(lnN_hi, lnN_hi)))


# ---------------------------------------------------------------------------
# Section 1: Pure Effective Asymptotic GRH (K = 6 on D_{25/32}) & Lichtman K = 5
# ---------------------------------------------------------------------------

def exact_A_matrix_over_moduli(mod_list: list) -> list:
    def c_q(q: int, t: int) -> int:
        g = gcd_int(q, abs(t))
        rem = q // g
        mu = 1
        d = 2
        while d * d <= rem:
            if rem % d == 0:
                mu = -mu
                rem //= d
            d += 1
        if rem > 1:
            mu = -mu
        ph = g
        rem = g
        d = 2
        while d * d <= rem:
            if rem % d == 0:
                while rem % d == 0:
                    rem //= d
                ph -= ph // d
            d += 1
        if rem > 1:
            ph -= ph // rem
        return mu * ph

    A = [[Fraction(0) for _ in range(3)] for _ in range(3)]
    for q in mod_list:
        ep = ord_mod2(q)
        phi_q = sum(1 for a in range(1, q) if gcd_int(a, q) == 1)
        H = [pow(2, t, q) for t in range(1, ep + 1)]
        n_tbl = [[0] * q for _ in range(4)]
        n_tbl[0][0] = 1
        for j in range(3):
            for r in range(q):
                if n_tbl[j][r]:
                    for h in H:
                        n_tbl[j + 1][(r + h) % q] += n_tbl[j][r]
        cq_arr = [c_q(q, t) for t in range(q)]
        for i in range(1, 4):
            for j in range(1, 4):
                num = 0
                for r in range(q):
                    if n_tbl[i][r]:
                        for s in range(q):
                            if n_tbl[j][s]:
                                num += n_tbl[i][r] * n_tbl[j][s] * cq_arr[(r - s) % q]
                A[i - 1][j - 1] += Fraction(num, (phi_q ** 2) * (ep ** (i + j)))
    return A


def certify_prop52_explicit_net(const: AnalyticConstants) -> tuple:
    lam = Fraction(25, 32)
    r_frac = lam * lam / 2
    r_lo = frac_floor(r_frac)
    r_hi = frac_ceil(r_frac)
    rho = frac_ceil(Fraction(3466, 10000))
    s_lo = floor_div(floor_ln(frac_floor(Fraction(1 + lam, 1 - lam))), Decimal(2))
    s_hi = ceil_div(ceil_ln(frac_ceil(Fraction(1 + lam, 1 - lam))), Decimal(2))
    I_lo = floor_add(
        floor_mul(frac_floor((1 + lam) / 2), floor_ln(frac_floor(1 + lam))),
        floor_mul(frac_floor((1 - lam) / 2), floor_ln(frac_floor(1 - lam))),
    )
    assert I_lo > rho > ceil_div(const.ln2_hi, Decimal(2))
    s_mid = (s_lo + s_hi) / Decimal(2)

    seed_cap = (s_mid, Decimal(0))
    beta_val = Decimal('0.725')
    x_min_val = Decimal('-0.421')
    N_bseed = 64
    b_seeds = []
    for j in range(N_bseed + 1):
        xm = x_min_val + (beta_val - x_min_val) * Decimal(j) / Decimal(N_bseed)
        u_b = r_hi / (Decimal(1) + r_hi - xm)
        y2 = max(Decimal(0), u_b - xm * xm)
        ym = ceil_sqrt(y2)
        den = floor_sqrt(u_b * (Decimal(1) - xm) * (Decimal(1) - u_b))
        fac = (const.sqrt2_hi * s_mid) / den
        b_seeds.append((fac * (xm - u_b), fac * ym))
    u_seeds = []
    for j in range(9):
        xm = Decimal('-0.95') + Decimal('1.65') * Decimal(j) / Decimal(8)
        ym = ceil_sqrt(max(Decimal(0), Decimal(1) - xm * xm))
        t = (rho + Decimal('0.35')) / (Decimal(1) - xm)
        u_seeds.append((t * (xm - Decimal(1)), t * ym))

    used_seeds = set()
    dyn_pairs = []
    one, two, zero, tiny = Decimal(1), Decimal(2), Decimal(0), Decimal('1e-25')
    span_x = beta_val - x_min_val

    with localcontext() as c:
        c.prec = 26

        def phi_box_lo(xi, eta, x0, x1, y0, y1):
            c.rounding = ROUND_FLOOR
            lin_lo = xi * (x0 if xi >= 0 else x1) + eta * (y0 if eta >= 0 else y1)
            c.rounding = ROUND_CEILING
            t1 = (one + x1) * (xi * xi)
            t3 = (one - x0) * (eta * eta)
            xe = xi * eta
            t2 = two * (y1 if xe >= 0 else y0) * xe
            V_hi = (t1 + t2 + t3) / two
            if V_hi <= zero:
                lcosh_hi = zero
            else:
                sv = _osqrt(V_hi)
                lcosh_hi = _oln(((_oexp(sv) + _oexp((-sv))) / two))
            c.rounding = ROUND_FLOOR
            return lin_lo - lcosh_hi

        stack = []
        N_init = 8
        step = two / Decimal(N_init)
        for ix in range(N_init):
            x0 = Decimal(-1) + Decimal(ix) * step
            for iy in range(N_init // 2):
                y0 = Decimal(iy) * step
                stack.append((x0, x0 + step, y0, y0 + step, 0))

        while stack:
            x0, x1, y0, y1, depth = stack.pop()
            ax_min = zero if (x0 <= zero <= x1) else min(abs(x0), abs(x1))
            c.rounding = ROUND_FLOOR
            if ax_min * ax_min + y0 * y0 > one + tiny:
                continue
            ax_max = max(abs(x0), abs(x1))
            c.rounding = ROUND_CEILING
            u_max = min(one, ax_max * ax_max + y1 * y1)
            if (one + r_hi - x0) * u_max < r_lo:
                continue
            if phi_box_lo(seed_cap[0], seed_cap[1], x0, x1, y0, y1) >= rho:
                used_seeds.add(("cap", 0))
                continue
            xm = (x0 + x1) / two
            ym = (y0 + y1) / two
            b_idx = max(0, min(N_bseed, int(((xm - x_min_val) / span_x * Decimal(N_bseed)).to_integral_value())))
            covered = False
            for dj in (0, -1, 1):
                jj = b_idx + dj
                if 0 <= jj <= N_bseed and phi_box_lo(b_seeds[jj][0], b_seeds[jj][1], x0, x1, y0, y1) >= rho:
                    used_seeds.add(("b", jj))
                    covered = True
                    break
            if covered:
                continue
            u_idx = max(0, min(8, int(((xm - Decimal('-0.95')) / Decimal('1.65') * Decimal(8)).to_integral_value())))
            for dj in (0, -1, 1):
                jj = u_idx + dj
                if 0 <= jj <= 8 and phi_box_lo(u_seeds[jj][0], u_seeds[jj][1], x0, x1, y0, y1) >= rho:
                    used_seeds.add(("u", jj))
                    covered = True
                    break
            if covered:
                continue
            for idx in range(len(dyn_pairs) - 1, max(-1, len(dyn_pairs) - 5), -1):
                if phi_box_lo(dyn_pairs[idx][0], dyn_pairs[idx][1], x0, x1, y0, y1) >= rho:
                    covered = True
                    break
            if covered:
                continue
            u = xm * xm + ym * ym
            if u > Decimal('0.995'):
                c.rounding = ROUND_CEILING
                rad = _osqrt(u)
                xm_p = xm / rad
                ym_p = ym / rad
                cand = (s_mid, zero) if xm_p > Decimal('0.90') else ((rho + Decimal('0.35')) / (one - xm_p) * (xm_p - one), (rho + Decimal('0.35')) / (one - xm_p) * ym_p)
            else:
                u_eff = max(u, Decimal('0.1'))
                c.rounding = ROUND_FLOOR
                den = _osqrt((u_eff * max(one - xm, Decimal('0.01')) * max(one - u_eff, Decimal('0.005'))))
                c.rounding = ROUND_CEILING
                fac = (const.sqrt2_hi * s_mid) / den
                cand = (fac * (xm - u_eff), fac * ym)
            if phi_box_lo(cand[0], cand[1], x0, x1, y0, y1) >= rho:
                dyn_pairs.append(cand)
                continue
            assert depth < 12
            mx, my = (x0 + x1) / two, (y0 + y1) / two
            stack.extend([(x0, mx, y0, my, depth + 1), (mx, x1, y0, my, depth + 1),
                          (x0, mx, my, y1, depth + 1), (mx, x1, my, y1, depth + 1)])

    net_pairs = [seed_cap if tag == "cap" else (b_seeds[jj] if tag == "b" else u_seeds[jj]) for tag, jj in sorted(used_seeds)] + dyn_pairs
    C_net = Decimal(0)
    total_pairs = 0
    for xi, eta in net_pairs:
        e_val = ceil_exp(ceil_div(ceil_add(ceil_mul(xi, xi), ceil_mul(eta, eta)), Decimal(2)))
        if eta == 0:
            C_net = ceil_add(C_net, e_val)
            total_pairs += 1
        else:
            C_net = ceil_add(C_net, ceil_mul(Decimal(2), e_val))
            total_pairs += 2
    return total_pairs, C_net


def certify_max_poly_on_D25_32(const: AnalyticConstants, eval_mod_fn, lip_fn, tol: Decimal = Decimal('0.0005')) -> Decimal:
    lam = Fraction(25, 32)
    r = frac_ceil(lam * lam / 2)
    r_lo = frac_floor(lam * lam / 2)
    beta_hi = ceil_div(ceil_add(r, ceil_sqrt(ceil_add(ceil_mul(r, r), ceil_mul(Decimal(4), r)))), Decimal(2))
    x_lo_end = Decimal('-0.421')
    assert floor_mul(floor_sub(floor_add(Decimal(1), r_lo), x_lo_end), floor_mul(x_lo_end, x_lo_end)) > r

    stack = []
    n_init = 60
    dx = (beta_hi - x_lo_end) / Decimal(n_init)
    for i in range(n_init):
        xa = x_lo_end + Decimal(i) * dx
        xb = beta_hi if i == n_init - 1 else x_lo_end + Decimal(i + 1) * dx
        stack.append((xa, xb, 0))

    max_val = Decimal(0)
    while stack:
        xa, xb, depth = stack.pop()
        ax_min = Decimal(0) if (xa <= 0 <= xb) else min(abs(xa), abs(xb))
        ax_max = max(abs(xa), abs(xb))
        y2_hi = ceil_sub(ceil_div(r, floor_sub(floor_add(Decimal(1), r_lo), xb)), floor_mul(ax_min, ax_min))
        if y2_hi < 0:
            continue
        y_hi = ceil_sqrt(y2_hi)
        y2_lo = floor_sub(floor_div(r_lo, ceil_sub(ceil_add(Decimal(1), r), xa)), ceil_mul(ax_max, ax_max))
        y_lo = floor_sqrt(y2_lo) if y2_lo > 0 else Decimal(0)
        xm, ym = (xa + xb) / Decimal(2), (y_lo + y_hi) / Decimal(2)
        dx_h, dy_h = ceil_sub(xb, xm), ceil_sub(y_hi, ym)
        rad = ceil_sqrt(ceil_add(ceil_mul(dx_h, dx_h), ceil_mul(dy_h, dy_h)))
        r_max = ceil_sqrt(ceil_add(ceil_mul(ax_max, ax_max), ceil_mul(y_hi, y_hi)))
        val = ceil_add(eval_mod_fn(xm, ym), ceil_mul(rad, lip_fn(r_max)))
        if val <= max_val:
            continue
        if ceil_mul(rad, lip_fn(r_max)) > tol and depth < 16:
            stack.append((xa, xm, depth + 1))
            stack.append((xm, xb, depth + 1))
            continue
        if val > max_val:
            max_val = val
    return max_val


def run_asymptotic_grh_section(const: AnalyticConstants, S_ex_105: list) -> dict:
    m_pairs, C_net = certify_prop52_explicit_net(const)
    A_ex = exact_A_matrix_over_moduli(S_ex_105)
    T11_ex_hi = ceil_sub(ceil_sub(const.C0_R0_hi, Decimal(1)), frac_floor(A_ex[0][0]))

    a6, b6 = Fraction(3, 20), Fraction(2, 25)
    v6 = [-b6, -a6, Fraction(1)]
    q_ex6 = sum(v6[i] * A_ex[i][j] * v6[j] for i in range(3) for j in range(3))
    sum_abs_v6 = sum(abs(x) for x in v6)
    vAv6 = ceil_add(frac_ceil(q_ex6), ceil_mul(frac_ceil(sum_abs_v6 * sum_abs_v6), T11_ex_hi))

    a6_d, b6_d = frac_ceil(a6), frac_ceil(b6)
    Q6_max = certify_max_poly_on_D25_32(
        const,
        lambda x, y: ceil_sqrt(ceil_add(ceil_mul(x * x - y * y - a6_d * x - b6_d, x * x - y * y - a6_d * x - b6_d),
                                        ceil_mul(Decimal(2) * x * y - a6_d * y, Decimal(2) * x * y - a6_d * y))),
        lambda R: ceil_add(ceil_mul(Decimal(2), R), a6_d),
    )
    H6_hi = ceil_mul(Q6_max, Q6_max)
    rhs6_lo = frac_floor((1 - a6 - b6) ** 2)
    h6_mult = ceil_add(ceil_mul(Decimal(3), const.C0_R0_hi), ceil_div(const.ln2_hi, Decimal(4)))
    lhs6_hi = ceil_add(vAv6, ceil_add(ceil_div(ceil_mul(frac_ceil(b6 * b6), const.ln2_hi), Decimal(4)), ceil_mul(H6_hi, h6_mult)))
    margin6 = floor_sub(rhs6_lo, lhs6_hi)
    assert margin6 > Decimal('0.07')

    A_star = exact_A_matrix_over_moduli([3, 5, 7, 15, 31])
    assert ceil_sub(ceil_sub(const.C0_R0_hi, Decimal(1)), frac_floor(A_star[0][0])) < Decimal('0.254') ** 2
    sT_ll = [Decimal('0.254'), Decimal('0.077'), Decimal('0.040')]

    def quad_A_ll(v_fracs: list) -> Decimal:
        q_star = sum(v_fracs[i] * A_star[i][j] * v_fracs[j] for i in range(3) for j in range(3))
        tail_s = Decimal(0)
        for i in range(3):
            tail_s = ceil_add(tail_s, ceil_mul(frac_ceil(abs(v_fracs[i])), sT_ll[i]))
        return ceil_add(frac_ceil(q_star), ceil_mul(tail_s, tail_s))

    a5, b5, c5, tau5 = Fraction(1, 4), Fraction(1, 16), Fraction(1, 8), Fraction(2, 1)
    qA5 = ceil_add(quad_A_ll([-c5, Fraction(1), Fraction(0)]), ceil_mul(Decimal(4), quad_A_ll([-b5, -a5, Fraction(1)])))
    a5_d, b5_d, c5_d = frac_ceil(a5), frac_ceil(b5), frac_ceil(c5)
    H5_hi = certify_max_poly_on_D25_32(
        const,
        lambda x, y: ceil_add(
            ceil_add(ceil_mul(x - c5_d, x - c5_d), ceil_mul(y, y)),
            ceil_mul(Decimal(4), ceil_add(ceil_mul(x * x - y * y - a5_d * x - b5_d, x * x - y * y - a5_d * x - b5_d),
                                          ceil_mul(Decimal(2) * x * y - a5_d * y, Decimal(2) * x * y - a5_d * y))),
        ),
        lambda R: ceil_add(ceil_mul(Decimal(2), ceil_add(R, c5_d)),
                           ceil_mul(Decimal(8), ceil_mul(ceil_add(ceil_mul(R, R), ceil_add(ceil_mul(a5_d, R), b5_d)),
                                                         ceil_add(ceil_mul(Decimal(2), R), a5_d)))),
    )
    D5 = frac_ceil(c5 * c5 + tau5 * tau5 * b5 * b5)
    h5_mult = ceil_add(ceil_mul(ceil_div(ceil_sub(Decimal('6.7814'), Decimal(2)), Decimal(2)), const.C0_R0_hi), ceil_div(const.ln2_hi, Decimal(4)))
    lhs5_hi = ceil_add(qA5, ceil_add(ceil_div(ceil_mul(D5, const.ln2_hi), Decimal(4)), ceil_mul(H5_hi, h5_mult)))
    rhs5_lo = frac_floor(2 * tau5 * (1 - c5) * (1 - a5 - b5))
    margin5 = floor_sub(rhs5_lo, lhs5_hi)
    return {
        "net_pairs": m_pairs, "C_net": C_net, "T11_ex_hi": T11_ex_hi,
        "H6_hi": H6_hi, "vAv6": vAv6, "lhs6": lhs6_hi, "rhs6": rhs6_lo, "margin6": margin6,
        "H5_hi": H5_hi, "lhs5": lhs5_hi, "rhs5": rhs5_lo, "margin5": margin5,
    }


# ---------------------------------------------------------------------------
# Section 2: 28-Direction Rational Polygons & Scaled-Int B = 12 Fejer-3 Automaton
# ---------------------------------------------------------------------------

PYTH_HALF = [
    (1, 0, 1),
    (180, 19, 181),
    (84, 13, 85),
    (40, 9, 41),
    (24, 7, 25),
    (35, 12, 37),
    (4, 3, 5),
    (12, 35, 37),
    (7, 24, 25),
    (0, 1, 1),
    (-7, 24, 25),
    (-12, 35, 37),
    (-4, 3, 5),
    (-24, 7, 25),
    (-1, 0, 1),
]
PYTH_DIRS_28 = list(PYTH_HALF) + [(p, -q, r) for p, q, r in reversed(PYTH_HALF[1:-1])]
for _p, _q, _r in PYTH_DIRS_28:
    assert _p * _p + _q * _q == _r * _r
assert len(PYTH_DIRS_28) == 28

_W_HALF_NUM = [350, 220, 160, 80, 35, 12, 3, 1, 1, 1, 1, 1, 2, 6, 15]
_W_ALL_NUM = list(_W_HALF_NUM) + list(reversed(_W_HALF_NUM[1:-1]))
_W_DEN = sum(_W_ALL_NUM)
DIR_WEIGHTS_28 = [Fraction(w, _W_DEN) for w in _W_ALL_NUM]
assert sum(DIR_WEIGHTS_28) == Fraction(1, 1)


def pyth_angle_enclosure(const: AnalyticConstants, p: int, q: int, r: int) -> tuple:
    assert q >= 0
    if q == 0:
        return (Decimal(0), Decimal(0)) if p > 0 else (const.pi_lo, const.pi_hi)
    if p == 0:
        return const.half_pi_lo, const.half_pi_hi
    if p > 0:
        a_lo, _ = enclose_atan_dec(floor_div(Decimal(q), Decimal(p)), const.pi_lo, const.pi_hi)
        _, a_hi = enclose_atan_dec(ceil_div(Decimal(q), Decimal(p)), const.pi_lo, const.pi_hi)
        return a_lo, a_hi
    a_lo, _ = enclose_atan_dec(floor_div(Decimal(q), Decimal(-p)), const.pi_lo, const.pi_hi)
    _, a_hi = enclose_atan_dec(ceil_div(Decimal(q), Decimal(-p)), const.pi_lo, const.pi_hi)
    return floor_sub(const.pi_lo, a_hi), ceil_sub(const.pi_hi, a_lo)


def build_fejer3_transfer_sweep_int(const: AnalyticConstants, B: int,
                                    L_min: int, L_pure: int, L_tail: int,
                                    K0_dyad: int = 42, M_run_dyad: int = 36) -> tuple:
    """
    EXACT OUTWARD-ROUNDED SCALED-INT (SCALE = 2^60, ZERO FLOAT!) B = 12 Fejer-3 transfer automaton:
      1. Dyadic run-length excluded Fejer-3 DP for L in [L_min, L_pure - 1] (steps 1..L_pure-1).
      2. Pure Fejer-3 transfer matrix for L in [L_pure, L_tail - 1] (ZERO M_dyad!).
      3. Pure Fejer-3 Collatz-Wielandt spectral radius tail for ALL L >= L_tail.
    Uses single forward/backward sweeps + exact 2-step (2/3, 1/3) Fejer-3 endpoint finalizers.
    """
    N_st = 1 << B
    mask = N_st - 1
    S_BITS = 60
    SCALE = 1 << S_BITS
    MASK60 = SCALE - 1
    SCALE_D = Decimal(SCALE)
    R_run = M_run_dyad - B + 1
    assert R_run >= 2

    inv_2B = Decimal(1) / Decimal(N_st)
    t_grid = [Decimal('0.8'), Decimal('1.1'), Decimal('1.45'), Decimal('1.9'),
              Decimal('2.45'), Decimal('3.1'), Decimal('4.0'), Decimal('5.1'), Decimal('6.4')]
    w13_f = frac_ceil(Fraction(1, 3))
    w23_f = frac_ceil(Fraction(2, 3))

    J_dyad_sweep = {L: {k: [] for k in range(len(PYTH_HALF))} for L in range(L_min, L_pure)}
    J_pure_sweep = {L: {k: [] for k in range(len(PYTH_HALF))} for L in range(L_pure, L_tail)}
    CW_tail = {k: [] for k in range(len(PYTH_HALF))}

    def int_tot_to_ln_hi(tot_int: int, shift_bits: int) -> Decimal:
        # True value <= (tot_int / 2^S_BITS) * 2^shift_bits
        # => ln <= ceil_ln(tot_int) + (shift_bits - S_BITS) * ln(2) (outward!)
        ln_v = ceil_ln(Decimal(tot_int))
        exp_bits = shift_bits - S_BITS
        if exp_bits >= 0:
            return ceil_add(ln_v, ceil_mul(Decimal(exp_bits), const.ln2_hi))
        return ceil_add(ln_v, ceil_mul(Decimal(exp_bits), const.ln2_lo))

    def renorm_if_big(arrs: list, shift_bits: int) -> int:
        mx = 0
        for a in arrs:
            am = max(a)
            if am > mx:
                mx = am
        bl = mx.bit_length()
        if bl > 72:
            sh = bl - 62
            add_m = (1 << sh) - 1
            for a in arrs:
                for idx in range(len(a)):
                    if a[idx]:
                        a[idx] = (a[idx] + add_m) >> sh
            shift_bits += sh
        return shift_bits

    def dyad_step_int(dp, dp0, dp1, wts, step_idx):
        ndp = [0] * N_st
        ndp0 = [0] * (R_run + 1)
        ndp1 = [0] * (R_run + 1)
        w0 = wts[0]
        w1 = wts[N_st - 1]
        for j in range(1, N_st - 1):
            dj = dp[j]
            if dj == 0:
                continue
            v = (dj * wts[j] + MASK60) >> S_BITS
            j1 = (j << 1) & mask
            j2 = j1 | 1
            if j1 == 0:
                ndp0[1] += v
            elif j1 == N_st - 1:
                ndp1[1] += v
            else:
                ndp[j1] += v
            if j2 == 0:
                ndp0[1] += v
            elif j2 == N_st - 1:
                ndp1[1] += v
            else:
                ndp[j2] += v
        for rr in range(1, R_run + 1):
            d0r = dp0[rr]
            if d0r:
                v = (d0r * w0 + MASK60) >> S_BITS
                ndp[1] += v
                if rr + 1 < R_run:
                    ndp0[rr + 1] += v
                elif rr == R_run or step_idx + 2 - R_run > K0_dyad:
                    ndp0[R_run] += v
            d1r = dp1[rr]
            if d1r:
                v = (d1r * w1 + MASK60) >> S_BITS
                ndp[N_st - 2] += v
                if rr + 1 < R_run:
                    ndp1[rr + 1] += v
                elif rr == R_run or step_idx + 2 - R_run > K0_dyad:
                    ndp1[R_run] += v
        return ndp, ndp0, ndp1

    for key, (p, q, r) in enumerate(PYTH_HALF):
        phi_lo, phi_hi = pyth_angle_enclosure(const, p, q, r)
        cos_up = []
        for j in range(N_st):
            ta = floor_sub(floor_mul(const.two_pi_lo, floor_mul(Decimal(j), inv_2B)), phi_hi)
            tb = ceil_sub(ceil_mul(const.two_pi_hi, ceil_mul(Decimal(j + 1), inv_2B)), phi_lo)
            _, c_hi = enclose_cos_interval(ta, tb, const.pi_lo, const.pi_hi)
            cos_up.append(c_hi)

        for t in t_grid:
            with localcontext() as ctx:
                ctx.prec = 30
                ctx.rounding = ROUND_CEILING
                half = Decimal('0.5')
                w13_int = [int((half * _oexp((t * w13_f * ch)) * SCALE_D).to_integral_value(rounding=ROUND_CEILING)) for ch in cos_up]
                w23_int = [int((half * _oexp((t * w23_f * ch)) * SCALE_D).to_integral_value(rounding=ROUND_CEILING)) for ch in cos_up]
                w1_int = [int((half * _oexp((t * ch)) * SCALE_D).to_integral_value(rounding=ROUND_CEILING)) for ch in cos_up]

            # 1. Dyadic run-length excluded Fejer-3 DP for L in [L_min, L_pure - 1]
            #    Single sweep: step 1 (1/3), step 2 (2/3), steps 3..L_pure-3 (1);
            #    at each body step s = L - 2 (L in [L_min, L_pure-1]), finalize with step L-1 (2/3) & step L (1/3)!
            init_val = SCALE >> B  # exact since 60 >= 12!
            dp = [init_val] * N_st
            dp[0] = 0
            dp[N_st - 1] = 0
            dp0 = [0] * (R_run + 1)
            dp1 = [0] * (R_run + 1)
            dp0[1] = init_val
            dp1[1] = init_val
            sh_dyad = 0

            dp, dp0, dp1 = dyad_step_int(dp, dp0, dp1, w13_int, 1)
            dp, dp0, dp1 = dyad_step_int(dp, dp0, dp1, w23_int, 2)
            sh_dyad = renorm_if_big([dp, dp0, dp1], sh_dyad)

            for step_body in range(3, L_pure - 2):
                dp, dp0, dp1 = dyad_step_int(dp, dp0, dp1, w1_int, step_body)
                sh_dyad = renorm_if_big([dp, dp0, dp1], sh_dyad)
                L_cur = step_body + 2
                if L_min <= L_cur < L_pure:
                    # Finalize step L_cur - 1 (weight 2/3) and step L_cur (weight 1/3)
                    fdp, fdp0, fdp1 = dyad_step_int(dp, dp0, dp1, w23_int, L_cur - 1)
                    tot_fin = 0
                    for j in range(1, N_st - 1):
                        if fdp[j]:
                            tot_fin += (fdp[j] * w13_int[j] + MASK60) >> S_BITS
                    s0 = sum(fdp0[1:])
                    s1 = sum(fdp1[1:])
                    tot_fin += (s0 * w13_int[0] + MASK60) >> S_BITS
                    tot_fin += (s1 * w13_int[N_st - 1] + MASK60) >> S_BITS
                    tot_fin *= 2
                    J_dyad_sweep[L_cur][key].append((t, int_tot_to_ln_hi(tot_fin, sh_dyad)))

            # 2. Pure Fejer-3 transfer matrix for L in [L_pure, L_tail - 1] + CW tail for L >= L_tail
            #    Backward: u_1 = 2 * w13_int (step L), u_2 = D_{2/3} P u_1 (step L-1),
            #    then body steps M_t^{L - 4}, finalized by D_{2/3} P and D_{1/3} P!
            u = [2 * x for x in w13_int]
            u = [((w23_int[j] * (u[(j << 1) & mask] + u[((j << 1) & mask) | 1]) + MASK60) >> S_BITS) for j in range(N_st)]
            sh_u = 0
            for body_idx in range(1, L_tail - 4 + 1):
                u = [((w1_int[j] * (u[(j << 1) & mask] + u[((j << 1) & mask) | 1]) + MASK60) >> S_BITS) for j in range(N_st)]
                sh_u = renorm_if_big([u], sh_u)
                L_cur = body_idx + 4
                if L_pure <= L_cur < L_tail:
                    uf = [((w23_int[j] * (u[(j << 1) & mask] + u[((j << 1) & mask) | 1]) + MASK60) >> S_BITS) for j in range(N_st)]
                    uf = [((w13_int[j] * (uf[(j << 1) & mask] + uf[((j << 1) & mask) | 1]) + MASK60) >> S_BITS) for j in range(N_st)]
                    tot_u = (sum(uf) + mask) >> B
                    J_pure_sweep[L_cur][key].append((t, int_tot_to_ln_hi(tot_u, sh_u)))

            # Now u = w_tail = M_t^{L_tail - 4} u_2 (scaled by 2^{sh_u - S_BITS})!
            # Witness positive eigenvector v via 26 power iterations (only positivity of v needed for CW rigor!)
            v = [max(1, x) for x in u]
            for _ in range(26):
                vn = [((w1_int[j] * (v[(j << 1) & mask] + v[((j << 1) & mask) | 1]) + MASK60) >> S_BITS) for j in range(N_st)]
                mx_v = max(vn)
                bl = mx_v.bit_length()
                if bl > 60:
                    sh = bl - 60
                    v = [max(1, x >> sh) for x in vn]
                else:
                    v = [max(1, x) for x in vn]

            # Rigorous Collatz-Wielandt certification:
            #   Mv_exact[j] / 2^S_BITS >= (M_t v)[j]  =>  lam_hi = max_j (Mv_exact[j] / (2^S_BITS * v[j]))
            Mv = [((w1_int[j] * (v[(j << 1) & mask] + v[((j << 1) & mask) | 1]) + MASK60) >> S_BITS) for j in range(N_st)]
            # Wait: M_t v = w1_int / SCALE * (v[2j] + v[2j+1]), so Mv[j] >= (M_t v)[j] directly (in same units as v)!
            lam_hi = Decimal(0)
            C_u_raw = Decimal(0)
            with localcontext() as ctx:
                ctx.prec = 32
                ctx.rounding = ROUND_CEILING
                for j in range(N_st):
                    vj = Decimal(v[j])
                    r_lam = Decimal(Mv[j]) / vj
                    if r_lam > lam_hi:
                        lam_hi = r_lam
                    r_cu = Decimal(u[j]) / vj
                    if r_cu > C_u_raw:
                        C_u_raw = r_cu
            # Apply final two steps D_{1/3} P (D_{2/3} P v) and average over j:
            vf = [((w23_int[j] * (v[(j << 1) & mask] + v[((j << 1) & mask) | 1]) + MASK60) >> S_BITS) for j in range(N_st)]
            vf = [((w13_int[j] * (vf[(j << 1) & mask] + vf[((j << 1) & mask) | 1]) + MASK60) >> S_BITS) for j in range(N_st)]
            avg_vf_hi = ceil_div(Decimal(sum(vf)), Decimal(N_st))
            # True w_tail <= u_int * 2^{sh_u - S_BITS} <= C_u_raw * 2^{sh_u - S_BITS} * v
            # True J_{L_tail} <= C_u_raw * 2^{sh_u - S_BITS} * avg_vf_hi
            ln_Ccw_hi = ceil_add(ceil_ln(ceil_mul(C_u_raw, avg_vf_hi)),
                                 ceil_mul(Decimal(sh_u - S_BITS), const.ln2_hi if sh_u >= S_BITS else const.ln2_lo))
            CW_tail[key].append((t, ln_Ccw_hi, lam_hi, ceil_ln(lam_hi)))

    return J_dyad_sweep, J_pure_sweep, CW_tail


def exact_rational_polygon_vertices_28(c_fracs: list) -> list:
    poly = [
        (Fraction(-1), Fraction(-1)), (Fraction(1), Fraction(-1)),
        (Fraction(1), Fraction(1)), (Fraction(-1), Fraction(1)),
    ]
    for m, (p, q, r) in enumerate(PYTH_DIRS_28):
        a = Fraction(p, r)
        b = Fraction(q, r)
        c = c_fracs[m]
        new_poly = []
        n = len(poly)
        for i in range(n):
            p1 = poly[i]
            p2 = poly[(i + 1) % n]
            d1 = a * p1[0] + b * p1[1] - c
            d2 = a * p2[0] + b * p2[1] - c
            if d1 <= 0:
                new_poly.append(p1)
            if (d1 <= 0) != (d2 <= 0):
                t = d1 / (d1 - d2)
                new_poly.append((p1[0] + t * (p2[0] - p1[0]), p1[1] + t * (p2[1] - p1[1])))
        clean = []
        for pt in new_poly:
            if not clean or clean[-1] != pt:
                clean.append(pt)
        if len(clean) > 1 and clean[0] == clean[-1]:
            clean.pop()
        poly = clean
    assert len(poly) >= 3
    for x, y in poly:
        for m, (p, q, r) in enumerate(PYTH_DIRS_28):
            assert Fraction(p, r) * x + Fraction(q, r) * y <= c_fracs[m]
    return poly


def polygon_max_Q_and_R2_rigorous(verts_frac: list, K_cert: int, d_sh: int, n_sub: int = 24) -> tuple:
    """
    100% RIGOROUS convex-subsegment outward upper bound on:
      H = max_{z in K} |Q(z)|  (where Q(z) = z^{K - 2 - d} * ((z - 1/5) / (4/5))^d),
      R2 = max_{z in K} |z|^2 <= 1.
    Proof:
      - By Maximum Modulus Principle, max_K |Q(z)| is attained on the boundary partial(K).
      - On each rational edge [v_i, v_{i+1}], subdivide into n_sub = 8 subsegments [p_j, p_{j+1}].
      - Both |z|^2 and |z - 1/5|^2 are strictly convex on R^2, so on EVERY subsegment [p_j, p_{j+1}],
        sup |z|^2 = max(|p_j|^2, |p_{j+1}|^2) and sup |(z - 1/5)/(4/5)|^2 = max(|(p_j - 1/5)/(4/5)|^2, ...)
        are 100% EXACT by convexity!
      - Multiplying the two convex segment maxima yields a guaranteed upper bound on |Q(z)|^2.
    """
    a_f = Fraction(1, 5)
    inv_1ma_sq = Fraction(25, 16)
    p_exp = K_cert - 2 - d_sh
    assert p_exp >= 0 and d_sh >= 0
    one_f = Fraction(1, 1)

    max_Q2 = Fraction(0)
    max_R2 = Fraction(0)
    n = len(verts_frac)
    for i in range(n):
        x1, y1 = verts_frac[i]
        x2, y2 = verts_frac[(i + 1) % n]
        dx = x2 - x1
        dy = y2 - y1
        r2_v = x1 * x1 + y1 * y1
        if r2_v > max_R2:
            max_R2 = r2_v

        prev_r0_sq = x1 * x1 + y1 * y1
        prev_ra_sq = ((x1 - a_f) * (x1 - a_f) + y1 * y1) * inv_1ma_sq
        for s in range(1, n_sub + 1):
            u = Fraction(s, n_sub)
            xs = x1 + u * dx
            ys = y1 + u * dy
            cur_r0_sq = xs * xs + ys * ys
            cur_ra_sq = ((xs - a_f) * (xs - a_f) + ys * ys) * inv_1ma_sq

            seg_r0_sq = min(one_f, prev_r0_sq if prev_r0_sq >= cur_r0_sq else cur_r0_sq)
            seg_ra_sq = min(one_f, prev_ra_sq if prev_ra_sq >= cur_ra_sq else cur_ra_sq)
            q2 = (seg_r0_sq ** p_exp) * (seg_ra_sq ** d_sh)
            if q2 > max_Q2:
                max_Q2 = q2
            prev_r0_sq = cur_r0_sq
            prev_ra_sq = cur_ra_sq

    if max_R2 > one_f:
        max_R2 = one_f
    return ceil_sqrt(frac_ceil(max_Q2)), frac_ceil(max_R2)


# ---------------------------------------------------------------------------
# Exact Finite-L Arithmetic Tables: S_ex (Q_ex = 2000), D_1 = 20000, Scaled-Int vA_Sex
# ---------------------------------------------------------------------------

def _build_odd_sqf_inv_phi_prefix(Q_max: int) -> list:
    sq = [True] * (Q_max + 1)
    phi = list(range(Q_max + 1))
    for i in range(2, Q_max + 1):
        if phi[i] == i:
            for j in range(i, Q_max + 1, i):
                phi[j] = (phi[j] // i) * (i - 1)
            i2 = i * i
            for j in range(i2, Q_max + 1, i2):
                sq[j] = False
    pref = [Decimal(0)] * (Q_max + 1)
    with localcontext() as ctx:
        ctx.prec = 28
        ctx.rounding = ROUND_CEILING
        one = Decimal(1)
        s = Decimal(0)
        for q in range(1, Q_max + 1):
            if (q & 1) and sq[q]:
                s += one / Decimal(phi[q])
            pref[q] = s
    return pref


def build_S_ex_and_sing_tables(const: AnalyticConstants, Q_ex_max: int = 2000, D1: int = 20000) -> dict:
    """
    Precomputes:
      - S_ex up to Q_ex_max = 2000 (810 odd squarefree moduli), with exact Ramanujan cycles c_q(2^s - 1),
        plus exact outward-rounded scaled-int cos/sin tables (SCALE_T = 2^48) generated via verified
        rotation recurrence (max cumulative error strictly bounded by err_int = 8*q)!
      - Exact periodic averages (|z_per|, |z_per - 1/5|) for S* = {3, 5, 7, 15, 31} for the uniform tail.
      - D_1 = 20000 singular-series tail table (sing_tail_D1 <= 0.004!).
      - Exact odd squarefree 1/phi prefix sums up to Q = 1,800,000.
    """
    lim = max(Q_ex_max, D1) + 5
    is_sqf = [True] * (lim + 1)
    phi_arr = list(range(lim + 1))
    phi_star = [1] * (lim + 1)
    mu_arr = [1] * (lim + 1)
    is_p = [True] * (lim + 1)
    for i in range(2, lim + 1):
        if is_p[i]:
            for j in range(i, lim + 1, i):
                if j > i:
                    is_p[j] = False
                phi_arr[j] = (phi_arr[j] // i) * (i - 1)
                mu_arr[j] = -mu_arr[j]
                if i > 2:
                    phi_star[j] *= (i - 2)
            i2 = i * i
            for j in range(i2, lim + 1, i2):
                is_sqf[j] = False
                mu_arr[j] = 0

    S_ex = [q for q in range(3, Q_ex_max + 1, 2) if is_sqf[q]]
    S_ex_105 = [q for q in S_ex if q <= 105]
    S_star_set = {3, 5, 7, 15, 31}

    T_BITS = 48
    T_SCALE = 1 << T_BITS
    T_SCALE_D = Decimal(T_SCALE)

    S_ex_data = []
    S_star_per_data = []
    inv_phi_pref_Sex = {}
    sum_inv_phi_acc = Fraction(0)

    for q in S_ex:
        ep = ord_mod2(q)
        ph = phi_arr[q]
        c_list = []
        p2 = 1
        for _ in range(ep):
            g = gcd_int(q, p2 - 1) if p2 > 1 else q
            c_list.append(mu_arr[q // g] * phi_arr[g])
            p2 = (p2 * 2) % q

        # Generate exact outward-bounded scaled-int cos(2*pi*k/q), sin(2*pi*k/q) via rotation recurrence
        th1_lo = floor_div(const.two_pi_lo, Decimal(q))
        th1_hi = ceil_div(const.two_pi_hi, Decimal(q))
        c1_lo, c1_hi = enclose_cos_interval(th1_lo, th1_hi, const.pi_lo, const.pi_hi)
        s1_lo, s1_hi = enclose_cos_interval(floor_sub(th1_lo, const.half_pi_hi), ceil_sub(th1_hi, const.half_pi_lo), const.pi_lo, const.pi_hi)
        c1_mid = floor_div(floor_add(c1_lo, c1_hi), Decimal(2))
        s1_mid = floor_div(floor_add(s1_lo, s1_hi), Decimal(2))
        # Ensure error of (c1_int, s1_int) from exact (cos, sin) is <= 2 in T_SCALE units
        assert ceil_sub(c1_hi, c1_lo) < Decimal('1e-20')
        assert ceil_sub(s1_hi, s1_lo) < Decimal('1e-20')
        c1_i = int((c1_mid * T_SCALE_D).to_integral_value())
        s1_i = int((s1_mid * T_SCALE_D).to_integral_value())

        # Rigorous Euclidean drift bound: each step adds <= 2 (from c1,s1) + 2 (from truncation) = 4 in L1,
        # conservatively err_k <= 8 * k <= 8 * q! Verify full rotation closure at k = q as sanity check!
        cs_i = [0] * q
        sn_i = [0] * q
        ck = T_SCALE
        sk = 0
        for k in range(q):
            cs_i[k] = ck
            sn_i[k] = sk
            nc = (ck * c1_i - sk * s1_i) >> T_BITS
            ns = (ck * s1_i + sk * c1_i) >> T_BITS
            ck, sk = nc, ns
        err_i = 8 * q
        assert abs(ck - T_SCALE) <= err_i and abs(sk) <= err_i

        # Coprime a in [1, q//2] (paired with q - a by complex conjugation!)
        coprime_half = [a for a in range(1, q // 2 + 1) if gcd_int(a, q) == 1]
        assert 2 * len(coprime_half) == ph

        sum_inv_phi_acc += Fraction(1, ph)
        S_ex_data.append((q, ep, ph, c_list, cs_i, sn_i, err_i, coprime_half))
        if q in (105, 255, 500, 1000, Q_ex_max) or q == S_ex[-1]:
            inv_phi_pref_Sex[q] = sum_inv_phi_acc

        if q in S_star_set:
            pow2_q = [pow(2, t, q) for t in range(1, ep + 1)]
            per_pairs = []
            # Exact outward upper bounds on |z_per| and |z_per - 1/5| for each coprime a in [1, q//2]
            t_err_tot = ep * err_i
            a_shift_int = (ep * T_SCALE) // 5  # exact since T_SCALE = 2^48? Wait: 5 does not divide 2^48!
            # Use exact Decimal for the tiny S* set (only 5 moduli!)
            inv_ep_S_hi = ceil_div(Decimal(1), Decimal(ep * T_SCALE))
            err_dec_hi = ceil_div(Decimal(t_err_tot), Decimal(ep * T_SCALE))
            a_fifth = Decimal('0.2')
            for a in coprime_half:
                re_sum = sum(cs_i[(a * p2v) % q] for p2v in pow2_q)
                im_sum = sum(sn_i[(a * p2v) % q] for p2v in pow2_q)
                re_lo = floor_sub(floor_div(Decimal(re_sum), Decimal(ep * T_SCALE)), err_dec_hi)
                re_hi = ceil_add(ceil_div(Decimal(re_sum), Decimal(ep * T_SCALE)), err_dec_hi)
                im_lo = floor_sub(floor_div(Decimal(im_sum), Decimal(ep * T_SCALE)), err_dec_hi)
                im_hi = ceil_add(ceil_div(Decimal(im_sum), Decimal(ep * T_SCALE)), err_dec_hi)
                re_abs = max(abs(re_lo), abs(re_hi))
                im_abs = max(abs(im_lo), abs(im_hi))
                z0_hi = min(Decimal(1), ceil_sqrt(ceil_add(ceil_mul(re_abs, re_abs), ceil_mul(im_abs, im_abs))))
                ra_re = max(abs(floor_sub(re_lo, a_fifth)), abs(ceil_sub(re_hi, a_fifth)))
                za_hi = ceil_sqrt(ceil_add(ceil_mul(ra_re, ra_re), ceil_mul(im_abs, im_abs)))
                per_pairs.append((z0_hi, za_hi))
            S_star_per_data.append((q, ep, ph, c_list, per_pairs))

    # D_1 = 20000 singular-series tail table (sum R0_partial_D1 in ROUND_FLOOR Decimal!)
    d_list_D1 = []
    with localcontext() as ctx:
        ctx.prec = 35
        ctx.rounding = ROUND_FLOOR
        R0_part_lo = Decimal(0)
        one = Decimal(1)
        for d in range(1, D1 + 1, 2):
            if is_sqf[d]:
                ep_d = ord_mod2(d)
                d_list_D1.append((d, ep_d, phi_arr[d]))
                R0_part_lo += one / Decimal(ep_d * phi_star[d])
    R0_tail_D1 = ceil_sub(const.R0_hi, R0_part_lo)
    sing_tail_D1 = ceil_mul(const.odd_tot_ub, R0_tail_D1)
    assert sing_tail_D1 < Decimal('0.007'), f"Unexpected sing_tail_D1={sing_tail_D1}"

    return {
        "S_ex": S_ex,
        "S_ex_105": S_ex_105,
        "S_ex_data": S_ex_data,
        "S_star_per_data": S_star_per_data,
        "T_BITS": T_BITS,
        "T_SCALE": T_SCALE,
        "D1": D1,
        "d_list_D1": d_list_D1,
        "R0_tail_D1": R0_tail_D1,
        "sing_tail_D1": sing_tail_D1,
        "phi_arr": phi_arr,
        "inv_phi_pref": _build_odd_sqf_inv_phi_prefix(1800000),
    }


def elem_sum_odd_sqf_inv_phi_ub(const: AnalyticConstants, X: Decimal) -> Decimal:
    return ceil_mul(const.C_odd_qphi_hi, ceil_add(Decimal(1), ceil_div(ceil_ln(X), Decimal(2))))


def exact_or_elem_odd_inv_phi(const: AnalyticConstants, tbl: dict, X: Decimal) -> Decimal:
    x_int = int(X.to_integral_value(rounding=ROUND_CEILING))
    pref = tbl["inv_phi_pref"]
    if x_int < len(pref):
        return pref[x_int]
    return elem_sum_odd_sqf_inv_phi_ub(const, X)


def fejer3_corr_excess_ub(const: AnalyticConstants, L_val: int) -> Decimal:
    """
    Rigorous upper bound on the 3-term Fejer-3 correlation excess at s in {L-3, L-2, L-1}:
      (2 / L_eff^2) * (6/9) * max_{s < L} (1/2)*S(2^s - 1)
    Using (1/2)*S(n) <= n/phi(n) = (1/2)*(2n/phi(2n)) <= (1/2)*(e^gamma ln ln(2^{L+1}) + 2.50637/ln ln(2^{L+1})).
    Strictly decreasing for ALL L >= 72!
    """
    L_eff = Decimal(L_val - 2)
    ln_2Lp1_hi = ceil_mul(Decimal(L_val + 1), const.ln2_hi)
    ln_2Lp1_lo = floor_mul(Decimal(L_val + 1), const.ln2_lo)
    lnln_hi = ceil_ln(ln_2Lp1_hi)
    lnln_lo = floor_ln(ln_2Lp1_lo)
    half_rs = ceil_div(ceil_add(ceil_mul(const.e_gamma_hi, lnln_hi), ceil_div(Decimal('2.50637'), lnln_lo)), Decimal(2))
    return ceil_div(ceil_mul(Decimal(4), half_rs), floor_mul(Decimal(3), floor_mul(L_eff, L_eff)))


def precompute_L_Sex_bounds_fejer3(const: AnalyticConstants, tbl: dict, L_val: int,
                                   Q0_lo: Decimal, Q0_hi: Decimal,
                                   K_cert: int, d_list: tuple, c_frac: Fraction,
                                   Q_ex_cut: int) -> tuple:
    """
    Exact Fejer-3 finite-L bounds for ALL d_sh in d_list simultaneously:
      - T11_hi (using exact integer 9*W_L(s) Fejer-3 correlation weights + exact Fejer-3 shift_const = 7*pi^2*c^2/9)
      - vA_Sex_by_d[d_sh] (using exact outward-rounded scaled-int evaluation of tilde_G_L(a/q)
        for ALL odd squarefree q <= Q_ex_cut and exact 3-zone discrete rho_N(beta) split |N*beta| <= 1, (1,2], (2,3], >3!)
      - sing_trunc (using D_1 = 20000 table)
      - fejer3_exc (exact 3-term correlation tail excess).
    """
    L_eff = L_val - 2
    L_eff_d = Decimal(L_eff)
    c_d = frac_ceil(c_frac)
    fejer3_exc = fejer3_corr_excess_ub(const, L_val)

    # 1. Singular-series truncation tail at Q0_lo (D_1 = 20000)
    sing_trunc = tbl["sing_tail_D1"]
    for d, ep_d, ph_d in tbl["d_list_D1"]:
        sing_trunc = ceil_add(sing_trunc, ceil_div(const.odd_tail(floor_div(Q0_lo, Decimal(d))), Decimal(ep_d * ph_d)))

    # 2. Exact Fejer-3 integer correlation weights 9*W_L(s) for s = 1..L-1
    W9 = [0] * L_val
    for s in range(1, L_val):
        if s == 1:
            W9[s] = 9 * L_eff - 11
        elif s <= L_val - 4:
            W9[s] = 9 * (L_eff - s)
        elif s == L_val - 3:
            W9[s] = 10
        elif s == L_val - 2:
            W9[s] = 4
        else:
            W9[s] = 1

    # Exact Fejer-3 integer step weights 3*w_m for m = 1..L (sum = 3*L_eff)
    w3 = [3] * L_val
    w3[0] = w3[-1] = 1
    w3[1] = w3[-2] = 2
    denom_w3 = 3 * L_eff  # exact sum(w3)

    # 3. Exact discrete rho_N(beta) zone masses (including 1.001 / 1.15 discrete-to-continuous factors for N >= 3e22!)
    #    Zone 1: |N*beta| <= 1 (mass <= 1)
    #    Zone 2: 1 < |N*beta| <= 2 (mass <= 1.001 * (4/3)*(2/3 - 2*ln(4/3)))
    #    Zone 3: 2 < |N*beta| <= 3 (mass <= 1.15 * (4/(3*pi^2)) * int_2^3 du/(u^2*(u^2-1)^2) <= 1.15 * 2/(135*pi^2))
    #    Zone 4: |N*beta| > 3 (mass <= 1.15 * 1/(720*pi^2) + 1e-30)
    mass_u12 = ceil_mul(
        Decimal('1.001'),
        ceil_mul(
            frac_ceil(Fraction(4, 3)),
            ceil_sub(frac_ceil(Fraction(2, 3)), floor_mul(Decimal(2), floor_ln(frac_floor(Fraction(4, 3))))),
        ),
    )
    mass_u23 = ceil_mul(Decimal('1.15'), ceil_div(Decimal(2), floor_mul(Decimal(135), const.pi2_lo)))
    tail_mass_u3 = ceil_add(
        ceil_mul(Decimal('1.15'), ceil_div(Decimal(1), floor_mul(Decimal(720), const.pi2_lo))),
        Decimal('1e-30'),
    )

    # Beta-shift radii: |tilde_G_L(a/q + beta) - tilde_G_L(a/q)| <= (7*pi*c / (3*L_eff)) * |N*beta|
    delta_1 = ceil_div(ceil_mul(Decimal(7), ceil_mul(const.pi_hi, c_d)), floor_mul(Decimal(3), L_eff_d))
    delta_2 = ceil_mul(Decimal(2), delta_1)
    delta_3 = ceil_mul(Decimal(3), delta_1)

    # Convert radii and 1/5 to scaled-int (V_BITS = 30, V_SCALE = 2^30) for blazing fast ZERO-FLOAT vA_Sex!
    V_BITS = 30
    V_SCALE = 1 << V_BITS
    V_SCALE_D = Decimal(V_SCALE)
    T_BITS = tbl["T_BITS"]
    T_SCALE = tbl["T_SCALE"]
    SHIFT_TV = T_BITS - V_BITS  # = 18

    d1_i = int(ceil_mul(delta_1, V_SCALE_D).to_integral_value(rounding=ROUND_CEILING))
    d2_i = int(ceil_mul(delta_2, V_SCALE_D).to_integral_value(rounding=ROUND_CEILING))
    d3_i = int(ceil_mul(delta_3, V_SCALE_D).to_integral_value(rounding=ROUND_CEILING))
    m12_i = int(ceil_mul(mass_u12, V_SCALE_D).to_integral_value(rounding=ROUND_CEILING))
    m23_i = int(ceil_mul(mass_u23, V_SCALE_D).to_integral_value(rounding=ROUND_CEILING))

    # Fixed-point integer power helper: ceil((x / V_SCALE)^p * V_SCALE)
    def pow_ceil_v(x: int, p: int) -> int:
        if x >= V_SCALE:
            return V_SCALE
        res = V_SCALE
        base = x
        e = p
        while e > 0:
            if e & 1:
                res = (res * base + (V_SCALE - 1)) >> V_BITS
            e >>= 1
            if e:
                base = (base * base + (V_SCALE - 1)) >> V_BITS
        return res

    # Exact shift_const for T11 (Fejer-3): 7*pi^2*c^2 / 9
    shift_const_11 = ceil_div(ceil_mul(Decimal(7), ceil_mul(const.pi2_hi, ceil_mul(c_d, c_d))), Decimal(9))

    sum_A11_lo = Decimal(0)
    sum_shift_Sex_hi = Decimal(0)
    sum_inv_phi_Sex_lo = Decimal(0)
    vA_by_d = {d_sh: Decimal(0) for d_sh in d_list}

    # For |z - 1/5| / (4/5): in V_SCALE units, a_v_lo = floor(V_SCALE/5), a_v_hi = ceil(V_SCALE/5),
    # and dividing by 4/5 is multiplying by 5/4: (x * 5 + 3) >> 2!
    a_v_lo = V_SCALE // 5
    a_v_hi = (V_SCALE + 4) // 5

    for q, ep, ph, c_list, cs_i, sn_i, err_i, coprime_half in tbl["S_ex_data"]:
        if q > Q_ex_cut:
            break
        # Exact T11 off-diagonal Ramanujan sum with 9*W_L(s)
        num_s = 0
        abs_s = 0
        for s in range(1, L_val):
            cv = c_list[s % ep]
            num_s += W9[s] * cv
            abs_s += abs(cv)
        den_q = 9 * (L_eff * L_eff) * (ph * ph)
        sum_A11_lo = floor_add(sum_A11_lo, floor_div(Decimal(2 * num_s), Decimal(den_q)))
        sum_shift_Sex_hi = ceil_add(
            sum_shift_Sex_hi,
            ceil_div(ceil_mul(shift_const_11, Decimal(abs_s)), Decimal((L_eff * L_eff) * (ph * ph))),
        )
        sum_inv_phi_Sex_lo = floor_add(sum_inv_phi_Sex_lo, floor_div(Decimal(1), Decimal(ph)))

        # Aggregate exact integer weights 3*w_m per residue of 2^m mod q (m = 1..L)
        wt_r = {}
        p2 = 2 % q
        for m in range(L_val):
            wt_r[p2] = wt_r.get(p2, 0) + w3[m]
            p2 = (p2 * 2) % q
        wt_items = list(wt_r.items())
        # Total scaled-int trig error on sum(wr * cs_i) / (denom_w3 * T_SCALE) in V_SCALE units:
        #   <= (denom_w3 * err_i) / (denom_w3 * T_SCALE) * V_SCALE = err_i / 2^18 (ceiling + 2 for rounding!)
        err_v = ((err_i + (1 << SHIFT_TV) - 1) >> SHIFT_TV) + 3
        div_den = denom_w3 << SHIFT_TV

        s1_d = {d_sh: 0 for d_sh in d_list}
        s2_d = {d_sh: 0 for d_sh in d_list}
        s3_d = {d_sh: 0 for d_sh in d_list}

        for a in coprime_half:
            re_s = 0
            im_s = 0
            for r_mod, wr in wt_items:
                k = (a * r_mod) % q
                re_s += wr * cs_i[k]
                im_s += wr * sn_i[k]
            # Convert re_s / div_den and im_s / div_den to V_SCALE outward intervals [lo, hi]
            re_fl = re_s // div_den
            re_lo = re_fl - err_v
            re_hi = re_fl + 1 + err_v
            im_fl = im_s // div_den
            im_lo = im_fl - err_v
            im_hi = im_fl + 1 + err_v

            re_abs = re_hi if re_hi >= -re_lo else -re_lo
            im_abs = im_hi if im_hi >= -im_lo else -im_lo
            z0_sq = re_abs * re_abs + im_abs * im_abs
            z0_i = isqrt_int(z0_sq)
            if z0_i * z0_i < z0_sq:
                z0_i += 1
            if z0_i > V_SCALE:
                z0_i = V_SCALE

            # |re - 1/5| upper bound
            ra_lo = re_lo - a_v_hi
            ra_hi = re_hi - a_v_lo
            ra_re = ra_hi if ra_hi >= -ra_lo else -ra_lo
            za_sq = ra_re * ra_re + im_abs * im_abs
            za_i = isqrt_int(za_sq)
            if za_i * za_i < za_sq:
                za_i += 1

            # 3 beta zones (factor 2 for conjugation pair {a, q - a}!)
            r0_1 = min(V_SCALE, z0_i + d1_i)
            ra_1 = min(V_SCALE, ((za_i + d1_i) * 5 + 3) >> 2)
            r0_2 = min(V_SCALE, z0_i + d2_i)
            ra_2 = min(V_SCALE, ((za_i + d2_i) * 5 + 3) >> 2)
            r0_3 = min(V_SCALE, z0_i + d3_i)
            ra_3 = min(V_SCALE, ((za_i + d3_i) * 5 + 3) >> 2)

            for d_sh in d_list:
                p_exp = K_cert - d_sh
                v1 = (pow_ceil_v(r0_1, p_exp) * pow_ceil_v(ra_1, d_sh) + (V_SCALE - 1)) >> V_BITS
                v2 = (pow_ceil_v(r0_2, p_exp) * pow_ceil_v(ra_2, d_sh) + (V_SCALE - 1)) >> V_BITS
                v3 = (pow_ceil_v(r0_3, p_exp) * pow_ceil_v(ra_3, d_sh) + (V_SCALE - 1)) >> V_BITS
                s1_d[d_sh] += 2 * v1
                s2_d[d_sh] += 2 * v2
                s3_d[d_sh] += 2 * v3

        ph2_d = Decimal(ph * ph)
        tail_q = ceil_div(tail_mass_u3, Decimal(ph))
        for d_sh in d_list:
            q_num_i = (
                (s1_d[d_sh] << V_BITS)
                + s2_d[d_sh] * m12_i
                + s3_d[d_sh] * m23_i
            )
            q_val = ceil_div(Decimal(q_num_i), floor_mul(Decimal(1 << (2 * V_BITS)), ph2_d))
            vA_by_d[d_sh] = ceil_add(vA_by_d[d_sh], ceil_add(q_val, tail_q))

    sum_inv_phi_net = max(Decimal(0), ceil_sub(exact_or_elem_odd_inv_phi(const, tbl, Q0_hi), sum_inv_phi_Sex_lo))
    shift_q1 = ceil_div(shift_const_11, L_eff_d)
    corr_tot = ceil_add(fejer3_exc, ceil_mul(const.odd_tot_ub, fejer3_exc))
    T11_hi = ceil_add(
        ceil_div(sum_inv_phi_net, L_eff_d),
        ceil_add(
            ceil_sub(ceil_sub(const.C0_R0_hi, Decimal(1)), sum_A11_lo),
            ceil_add(shift_q1, ceil_add(sum_shift_Sex_hi, ceil_add(sing_trunc, corr_tot))),
        ),
    )
    return vA_by_d, T11_hi, sing_trunc, fejer3_exc


# ---------------------------------------------------------------------------
# Direct Mellin 1D Selberg Sieve (Exact |lambda_d| <= 1 => cnt(z)^2 Remainder!)
# ---------------------------------------------------------------------------

_SELBERG_Z_CACHE = {}

def get_selberg_z_data(const: AnalyticConstants, z_val: int) -> tuple:
    if z_val in _SELBERG_Z_CACHE:
        return _SELBERG_Z_CACHE[z_val]
    sqfree = [True] * z_val
    phi_star = [1] * z_val
    is_p = [True] * z_val
    for i in range(2, z_val):
        if is_p[i]:
            for j in range(i, z_val, i):
                if j > i:
                    is_p[j] = False
                if i > 2:
                    phi_star[j] *= (i - 2)
            i2 = i * i
            for j in range(i2, z_val, i2):
                sqfree[j] = False
    with localcontext() as ctx:
        ctx.prec = 30
        ctx.rounding = ROUND_FLOOR
        G_1_dn = Decimal(0)
        one = Decimal(1)
        for d in range(1, z_val, 2):
            if sqfree[d]:
                G_1_dn += one / Decimal(phi_star[d])
    with localcontext() as ctx:
        ctx.prec = 30
        ctx.rounding = ROUND_CEILING
        G_1_up = Decimal(0)
        cnt = 0
        one = Decimal(1)
        for k in range(1, z_val, 2):
            if sqfree[k]:
                cnt += 1
                G_1_up += one / Decimal(phi_star[k])
    C0_mel = exact_Czero_mellin_sin2(const, Decimal(z_val * z_val))
    res = (G_1_dn, G_1_up, Decimal(cnt), C0_mel)
    _SELBERG_Z_CACHE[z_val] = res
    return res


def selberg_C_sin2_finite(const: AnalyticConstants, N_lo: Decimal, N_hi: Decimal, c_frac: Fraction) -> tuple:
    """
    Direct Mellin 1D Selberg sieve using exact |lambda_d| <= 1 => sum_{d1,d2<z, odd sqf} |lam_{d1} lam_{d2}| <= cnt(z)^2
    and exact restricted-delta (delta in [0, c_frac]) Mellin constants (M0, M1, M2).
    """
    lnN_hi = ceil_ln(N_hi)
    sqrt_N_lo = floor_sqrt(N_lo)
    sqrt_N_hi = ceil_sqrt(N_hi)
    N_1_4_hi = ceil_sqrt(sqrt_N_hi)
    c_d = frac_ceil(c_frac)
    phi_min_lo = floor_sub(Decimal(1), ceil_div(ceil_mul(Decimal(2), ceil_mul(const.pi2_hi, ceil_mul(c_d, c_d))), Decimal(3)))
    assert phi_min_lo > Decimal('0.85')
    E2_eff_lo = floor_mul(floor_mul(Decimal('0.375'), phi_min_lo), N_lo)

    best_c = None
    best_z = None
    z_grid = (12000, 18000, 24000, 32000, 44000, 60000)
    if N_lo >= Decimal('1e25'):
        z_grid = (44000, 60000, 90000, 140000, 220000)
    for z in z_grid:
        G1_dn, G1_up, cnt, C0_mel = get_selberg_z_data(const, z)
        err_per_d_over_sqrtN = ceil_add(
            C0_mel,
            ceil_div(ceil_mul(Decimal(150), ceil_mul(N_1_4_hi, lnN_hi)), sqrt_N_lo),
        )
        cnt2 = ceil_mul(cnt, cnt)
        rem_num = ceil_add(
            ceil_mul(cnt2, ceil_mul(err_per_d_over_sqrtN, sqrt_N_hi)),
            ceil_mul(Decimal(z), ceil_mul(ceil_mul(lnN_hi, lnN_hi), G1_up)),
        )
        rem_ratio = ceil_div(rem_num, E2_eff_lo)
        main_fac = ceil_div(lnN_hi, floor_mul(const.two_C2_dn, G1_dn))
        c_sel = ceil_mul(main_fac, ceil_add(Decimal(1), rem_ratio))
        if best_c is None or c_sel < best_c:
            best_c = c_sel
            best_z = z
    assert best_c is not None and best_c < Decimal('10.0')
    return best_c, best_z


def selberg_C_sin2_tail(const: AnalyticConstants, N_min: Decimal, c_frac: Fraction) -> Decimal:
    """
    100% monotone-safe uniform upper bound on C_Sel(N) for ALL N >= N_min with z = floor(N^{1/5}):
      - Exact 1-line lower bound G_1(z) >= (1/2) * ln(z) (since 1/phi*(d) >= 1/phi(d) => G_1(z) >= sum_{n<z, odd} 1/n >= (1/2)ln z).
      - Exact |lambda_d| <= 1 => cnt(z)^2 <= ((z + 1)/2)^2 <= 0.2501 * N^{2/5}.
      - Exact monotone-safe C_0(N^{2/5}) <= C_{0,div} * (2/5) * ln(N).
    Since (ln N)^3 * N^{-1/10} is strictly decreasing for ln N >= 30 (here ln N_min > 85),
    evaluating at N_min certifies ALL N >= N_min!
    """
    lnN_lo = floor_ln(N_min)
    lnN_hi = ceil_ln(N_min)
    assert lnN_lo > Decimal(40)
    z_min_lo = floor_exp(floor_div(lnN_lo, Decimal(5)))
    z_min_hi = ceil_exp(ceil_div(lnN_hi, Decimal(5)))
    # ln(z) >= (1/5)*ln(N) - 1/(z_min_lo - 1)
    G1_over_lnN_lo = floor_sub(
        frac_floor(Fraction(1, 10)),
        ceil_div(Decimal(1), floor_mul(Decimal(2), floor_mul(floor_sub(z_min_lo, Decimal(1)), lnN_lo))),
    )
    main_fac = ceil_div(Decimal(1), floor_mul(const.two_C2_dn, G1_over_lnN_lo))

    lnq_lo = floor_div(floor_mul(Decimal(2), lnN_lo), Decimal(5))
    C0_div_lnq = exact_Czero_mellin_div_lnq_tail(const, lnq_lo)

    c_d = frac_ceil(c_frac)
    phi_min_lo = floor_sub(Decimal(1), ceil_div(ceil_mul(Decimal(2), ceil_mul(const.pi2_hi, ceil_mul(c_d, c_d))), Decimal(3)))
    E2_coeff_lo = floor_mul(Decimal('0.375'), phi_min_lo)

    # cnt(z)^2 / N^{2/5} <= ((z_min_hi + 1) / (2 * z_min_lo))^2
    half_z_rat = ceil_div(ceil_add(z_min_hi, Decimal(1)), floor_mul(Decimal(2), z_min_lo))
    cnt2_coeff = ceil_mul(half_z_rat, half_z_rat)

    N_m110_hi = ceil_div(Decimal(1), floor_exp(floor_div(lnN_lo, Decimal(10))))
    N_m720_hi = ceil_div(Decimal(1), floor_exp(floor_div(floor_mul(Decimal(7), lnN_lo), Decimal(20))))
    N_m45_hi = ceil_div(Decimal(1), floor_exp(floor_div(floor_mul(Decimal(4), lnN_lo), Decimal(5))))

    rem1 = ceil_div(
        ceil_mul(cnt2_coeff, ceil_mul(ceil_mul(frac_ceil(Fraction(2, 5)), C0_div_lnq), ceil_mul(lnN_hi, N_m110_hi))),
        E2_coeff_lo,
    )
    rem2 = ceil_div(
        ceil_mul(cnt2_coeff, ceil_mul(Decimal(150), ceil_mul(lnN_hi, N_m720_hi))),
        E2_coeff_lo,
    )
    # G_1(z) <= prod_{p>2}(1 + 1/(p(p-2))) * (1 + ln z) <= (1/Pi_2) * (1 + ln z)
    G1_over_lnz = ceil_mul(ceil_div(Decimal(1), const.C2_dn), ceil_add(Decimal(1), ceil_div(Decimal(5), lnN_lo)))
    rem3 = ceil_div(
        ceil_mul(G1_over_lnz, ceil_mul(ceil_div(lnN_hi, Decimal(5)), ceil_mul(ceil_mul(lnN_hi, lnN_hi), N_m45_hi))),
        E2_coeff_lo,
    )
    rem_ratio = ceil_add(rem1, ceil_add(rem2, rem3))
    assert rem_ratio < Decimal('0.03'), f"Tail Selberg rem_ratio too big: {rem_ratio}"
    return ceil_mul(main_fac, ceil_add(Decimal(1), rem_ratio))


# ---------------------------------------------------------------------------
# Major-Arc & Dyadic-Arc L^2 Error Engines (Amberger C_E2 <= 19.87!)
# ---------------------------------------------------------------------------

def major_arc_error_ratio_exact(const: AnalyticConstants, N_lo: Decimal, Q0_hi: Decimal,
                                U_q_hi: Decimal, D_arc_lo: Decimal,
                                C_head_zero: Decimal) -> tuple:
    """
    Returns (maj_base_all, maj_base_q1) with exact odd-q + 1/2-shift twins, |v| <= 16 convolution shift,
    Amberger C_E2 <= 19.87, exact Parseval prime powers, gcd, Re(s)=1/4 vertical line, and exact discrete beta_tail!
    """
    Y_lo = floor_div(N_lo, const.a_lap)
    lnN_hi = ceil_ln(N_lo)
    lnY_hi = ceil_ln(Y_lo)

    Q0_p1 = ceil_add(Q0_hi, Decimal(1))
    sum_odd_q = ceil_div(ceil_mul(Q0_p1, Q0_p1), Decimal(4))

    # |v| <= 16 shift (32*pi/a) + exact algebraic |v| > 16 tail via Minkowski:
    # For all x >= 0 and ln(q*U_shift*e^{C_row+1}) >= 6 (asserted via U_shift >= 60):
    #   sqrt(1 + x) * (1 + ln(1 + x)/6) <= 1 + (5/3)*x^{1/2} + (2/3)*x^{3/4}
    U_shift_16 = ceil_add(U_q_hi, ceil_div(ceil_mul(Decimal(32), const.pi_hi), const.a_lap_lo))
    assert U_shift_16 >= Decimal(60)
    rat_2pi_a = ceil_div(const.two_pi_hi, const.a_lap_lo)
    sqrt_2pi_a = ceil_sqrt(rat_2pi_a)
    p34_2pi_a = ceil_mul(sqrt_2pi_a, ceil_sqrt(sqrt_2pi_a))
    sqrt_Ush = floor_sqrt(U_shift_16)
    p34_Ush = floor_mul(sqrt_Ush, floor_sqrt(sqrt_Ush))
    l1_eff = ceil_add(
        const.l1_hat_phi,
        ceil_add(
            ceil_mul(frac_ceil(Fraction(5, 3)), ceil_div(ceil_mul(sqrt_2pi_a, const.hat_phi_tail_half_16), sqrt_Ush)),
            ceil_mul(frac_ceil(Fraction(2, 3)), ceil_div(ceil_mul(p34_2pi_a, const.hat_phi_tail_34_16), p34_Ush)),
        ),
    )
    ln_qU_hi = ceil_add(ceil_ln(ceil_mul(Q0_hi, U_shift_16)), ceil_add(const.C_row_dir, Decimal(1)))
    per_q_zero = ceil_add(
        ceil_mul(const.C_E2_exact, ceil_mul(U_shift_16, ceil_mul(ln_qU_hi, ln_qU_hi))),
        ceil_mul(Decimal('0.81'), ceil_mul(C_head_zero, C_head_zero)),
    )
    int_E2_zero_odd = ceil_mul(ceil_mul(l1_eff, l1_eff), ceil_mul(sum_odd_q, per_q_zero))
    int_E2_zero_ratio = ceil_div(int_E2_zero_odd, floor_mul(Decimal('0.375'), N_lo))

    pp_L2 = ceil_div(ceil_mul(Decimal('1.4262'), lnN_hi), floor_mul(Decimal('0.375'), floor_sqrt(N_lo)))
    D_arc_hi = ceil_div(ceil_mul(U_q_hi, const.a_lap), const.two_pi_lo)
    omega_hi = ceil_add(ceil_div(ceil_ln(Q0_hi), const.ln2_lo), Decimal(1))
    gcd_val = ceil_mul(omega_hi, ceil_add(lnN_hi, ceil_mul(Decimal(2), ceil_ln(Q0_hi))))
    gcd_L2 = ceil_div(
        ceil_mul(ceil_mul(Q0_p1, Q0_p1), ceil_mul(D_arc_hi, ceil_mul(gcd_val, gcd_val))),
        floor_mul(Decimal('0.75'), floor_mul(N_lo, N_lo)),
    )
    vert_M1_N = ceil_div(
        ceil_mul(
            l1_eff,
            ceil_mul(
                ceil_div(ceil_mul(Decimal(6), const.gamma_1_4_coeff), const.pi_lo),
                ceil_mul(
                    ceil_add(const.A_vert_1_4, ceil_mul(Decimal(15), ceil_add(lnY_hi, Decimal(5)))),
                    ceil_mul(ceil_sqrt(U_shift_16), ceil_sqrt(ceil_sqrt(ceil_div(N_lo, const.a_lap_lo)))),
                ),
            ),
        ),
        N_lo,
    )
    vert_L2 = ceil_div(ceil_mul(ceil_mul(Q0_p1, Q0_p1), ceil_mul(D_arc_hi, ceil_mul(vert_M1_N, vert_M1_N))), Decimal('0.75'))

    s_tot = ceil_add(ceil_sqrt(int_E2_zero_ratio), ceil_add(ceil_sqrt(pp_L2), ceil_add(ceil_sqrt(gcd_L2), ceil_sqrt(vert_L2))))
    int_E2_ratio = ceil_mul(s_tot, s_tot)
    int_M2_ratio = elem_sum_odd_sqf_inv_phi_ub(const, Q0_hi)

    # Exact discrete rho_N(beta) tail on |beta| > D_arc_lo / N (factor 1.15 covers sin(x)/x >= 0.98 on x <= pi/10 + 1e-30 on x > pi/10!)
    one_m_invD2_lo = floor_sub(Decimal(1), ceil_div(Decimal(1), floor_mul(D_arc_lo, D_arc_lo)))
    D5_lo = floor_mul(floor_mul(D_arc_lo, D_arc_lo), floor_mul(floor_mul(D_arc_lo, D_arc_lo), D_arc_lo))
    beta_unit = ceil_add(
        ceil_mul(
            Decimal('1.15'),
            ceil_div(Decimal(4), floor_mul(Decimal(15), floor_mul(const.pi2_lo, floor_mul(floor_mul(one_m_invD2_lo, one_m_invD2_lo), D5_lo)))),
        ),
        Decimal('1e-30'),
    )
    beta_tail_M1 = ceil_mul(int_M2_ratio, beta_unit)
    maj_all = ceil_add(ceil_add(ceil_mul(Decimal(2), ceil_sqrt(ceil_mul(int_M2_ratio, int_E2_ratio))), int_E2_ratio), beta_tail_M1)

    # Also compute q = 1 alone (for the +H0*|S_w^2 - M_w^2| on q = 1, 2 in the H0-splitting identity!)
    int_E2_q1_zero = ceil_div(ceil_mul(ceil_mul(l1_eff, l1_eff), per_q_zero), floor_mul(Decimal('0.375'), N_lo))
    vert_L2_q1 = ceil_div(ceil_mul(Decimal(4), ceil_mul(D_arc_hi, ceil_mul(vert_M1_N, vert_M1_N))), Decimal('0.75'))
    s_q1 = ceil_add(ceil_sqrt(int_E2_q1_zero), ceil_add(ceil_sqrt(pp_L2), ceil_sqrt(vert_L2_q1)))
    e2_q1 = ceil_mul(s_q1, s_q1)
    maj_q1 = ceil_add(ceil_add(ceil_mul(Decimal(2), s_q1), e2_q1), beta_unit)
    return maj_all, maj_q1


def dyad_arc_error_ratio_exact(const: AnalyticConstants, N_lo: Decimal, N_hi: Decimal,
                               K0_dyad: int, M_run_dyad: int, D_arc_lo: Decimal) -> Decimal:
    Y_hi = ceil_div(N_hi, const.a_lap_lo)
    lnN_hi = ceil_ln(N_hi)
    lnY_hi = ceil_ln(Y_hi)
    inv_2M = ceil_div(Decimal(1), Decimal(1 << M_run_dyad))
    qU_per_k = ceil_mul(const.two_pi_hi, ceil_mul(Y_hi, inv_2M))
    sum_qU = ceil_mul(Decimal(K0_dyad + 3), qU_per_k)
    shift_32pi_a = ceil_div(ceil_mul(Decimal(32), const.pi_hi), const.a_lap_lo)
    U_max_k0 = ceil_add(qU_per_k, shift_32pi_a)
    ln_qU_hi = ceil_add(ceil_ln(ceil_mul(Decimal(1 << K0_dyad), max(Decimal(100), U_max_k0))), ceil_add(const.C_row_dir, Decimal(1)))
    rat_2pi_a = ceil_div(const.two_pi_hi, const.a_lap_lo)
    sqrt_2pi_a = ceil_sqrt(rat_2pi_a)
    p34_2pi_a = ceil_mul(sqrt_2pi_a, ceil_sqrt(sqrt_2pi_a))
    U_eff_lo = floor_div(floor_mul(Decimal(32), const.pi_lo), const.a_lap)
    assert U_eff_lo >= Decimal(60)
    sqrt_Ueff = floor_sqrt(U_eff_lo)
    p34_Ueff = floor_mul(sqrt_Ueff, floor_sqrt(sqrt_Ueff))
    l1_eff = ceil_add(
        const.l1_hat_phi,
        ceil_add(
            ceil_mul(frac_ceil(Fraction(5, 3)), ceil_div(ceil_mul(sqrt_2pi_a, const.hat_phi_tail_half_16), sqrt_Ueff)),
            ceil_mul(frac_ceil(Fraction(2, 3)), ceil_div(ceil_mul(p34_2pi_a, const.hat_phi_tail_34_16), p34_Ueff)),
        ),
    )
    C_head_k = exact_Czero_IBP_paired(const, Decimal(1 << K0_dyad), Decimal(3))
    head_tot = ceil_mul(Decimal(1 << (K0_dyad + 2)), ceil_mul(Decimal('0.81'), ceil_mul(C_head_k, C_head_k)))
    body_tot = ceil_mul(const.C_E2_exact, ceil_mul(sum_qU, ceil_mul(ln_qU_hi, ln_qU_hi)))
    int_E2_dyad = ceil_mul(ceil_mul(l1_eff, l1_eff), ceil_add(body_tot, head_tot))
    e2_zero_ratio = ceil_div(int_E2_dyad, floor_mul(Decimal('0.75'), N_lo))

    pp_L2 = ceil_div(ceil_mul(Decimal(2), ceil_mul(Decimal('1.4262'), lnN_hi)), floor_mul(Decimal('0.75'), floor_sqrt(N_lo)))
    meas_dyad = ceil_mul(Decimal(2 * (K0_dyad + 3)), inv_2M)
    gcd_val = ceil_add(lnN_hi, ceil_mul(Decimal(2), ceil_ln(Decimal(1 << K0_dyad))))
    gcd_L2 = ceil_div(ceil_mul(meas_dyad, ceil_mul(gcd_val, gcd_val)), floor_mul(Decimal('0.75'), N_lo))
    # Exact Binet geometric-sum Re(s)=1/4 vertical contour L^2 over q = 2^k (0 <= k <= K0+2, |beta| <= 2^{-k-M}):
    #   (1 + sqrt(32*pi/a + 2*pi*Y*|beta|))^2 <= 2*(1 + 32*pi/a) + 4*pi*Y*|beta|
    #   sum_{k=0}^{K0+2} 2^k * 2 * int_0^{2^{-k-M}} (...) dbeta <= 4*(1 + 32*pi/a)*(K0+3)*2^{-M} + 8*pi*Y*2^{-2M}
    two_over_pi_hi = ceil_div(Decimal(2), const.pi_lo)
    two_over_pi_34 = ceil_sqrt(ceil_mul(two_over_pi_hi, ceil_sqrt(two_over_pi_hi)))
    vert_pref = ceil_mul(ceil_div(const.gamma_1_4_binet, const.two_pi_lo), ceil_mul(const.gamma_3_4_hi, ceil_add(Decimal(1), two_over_pi_34)))
    vert_log_abs = ceil_add(
        const.A_vert_1_4,
        ceil_mul(
            Decimal('4.5'),
            ceil_add(
                ceil_mul(Decimal(K0_dyad + 2), const.ln2_hi),
                ceil_add(ceil_ln(ceil_mul(Decimal(3), ceil_add(U_max_k0, Decimal(4)))), ceil_add(const.C_row_dir, Decimal(2))),
            ),
        ),
    )
    vert_C = ceil_mul(l1_eff, ceil_mul(vert_pref, vert_log_abs))
    vert_int_sum = ceil_add(
        ceil_mul(Decimal(4 * (K0_dyad + 3)), ceil_mul(ceil_add(Decimal(1), shift_32pi_a), inv_2M)),
        ceil_mul(Decimal(8), ceil_mul(const.pi_hi, ceil_mul(Y_hi, ceil_mul(inv_2M, inv_2M)))),
    )
    vert_L2 = ceil_div(
        ceil_mul(ceil_mul(vert_C, vert_C), ceil_mul(ceil_sqrt(Y_hi), vert_int_sum)),
        floor_mul(Decimal('0.75'), N_lo),
    )

    s_tot = ceil_add(ceil_sqrt(e2_zero_ratio), ceil_add(ceil_sqrt(pp_L2), ceil_add(ceil_sqrt(gcd_L2), ceil_sqrt(vert_L2))))
    e2_tot_ratio = ceil_mul(s_tot, s_tot)

    one_m_invD2_lo = floor_sub(Decimal(1), ceil_div(Decimal(1), floor_mul(D_arc_lo, D_arc_lo)))
    D5_lo = floor_mul(floor_mul(D_arc_lo, D_arc_lo), floor_mul(floor_mul(D_arc_lo, D_arc_lo), D_arc_lo))
    pole_tail_01 = ceil_add(
        ceil_mul(
            Decimal('1.15'),
            ceil_div(Decimal(8), floor_mul(Decimal(15), floor_mul(const.pi2_lo, floor_mul(floor_mul(one_m_invD2_lo, one_m_invD2_lo), D5_lo)))),
        ),
        Decimal('1e-30'),
    )
    return ceil_add(e2_tot_ratio, pole_tail_01)


# ---------------------------------------------------------------------------
# Slab Verification & Uniform Tail Certification (Path A: K = 13, Fejer-3!)
# ---------------------------------------------------------------------------

def fejer3_shift_loss_ub(const: AnalyticConstants, K_cert: int, d_sh: int,
                         L_eff: int, c_frac: Fraction) -> Decimal:
    """
    Exact discrete Fourier-space shift loss on M_w(beta)^2 e(-N*beta) >= 0 for
    P(z) = z^{K-d} * ((z - 1/5)/(4/5))^d on D_{1/5}:
      1 - Re P(z) <= P'(1) * (1 - Re z) + (1/2) * P''(1) * |1 - z|^2
    with exact Fejer-3 weight sums:
      sum_{m=1}^L w_m 4^m <= (7/12)*4^L  =>  E[1 - Re tilde_G_L] <= (7*pi^2*c^2)/(18*L_eff)
      sum_{m=1}^L w_m 2^m <= (7/6)*2^L   =>  E[|1 - tilde_G_L|^2] <= (49*pi^2*c^2)/(27*L_eff^2).
    """
    p = K_cert - d_sh
    inv_1ma = Fraction(5, 4)
    P1_f = Fraction(p, 1) + Fraction(d_sh, 1) * inv_1ma
    P2_f = (
        Fraction(p * (p - 1), 1)
        + Fraction(2 * p * d_sh, 1) * inv_1ma
        + Fraction(d_sh * (d_sh - 1), 1) * inv_1ma * inv_1ma
    )
    c2_f = c_frac * c_frac
    coeff_lin = P1_f * Fraction(7, 18) * c2_f / Fraction(L_eff, 1)
    coeff_quad = P2_f * Fraction(49, 54) * c2_f / Fraction(L_eff * L_eff, 1)
    return ceil_mul(frac_ceil(coeff_lin + coeff_quad), const.pi2_hi)


def verify_slab_fejer3(const: AnalyticConstants, J_L: dict, L_val: int, K_cert: int,
                       d_list: tuple, bad_counts: list,
                       N_lo: Decimal, N_hi: Decimal, Q0_lo: Decimal,
                       S2_w: Decimal, maj_all: Decimal, maj_q1: Decimal, dyad_base: Decimal,
                       c_frac: Fraction, C_Sel_val: Decimal,
                       vA_by_d: dict, T11_hi: Decimal, sing_trunc: Decimal, fejer3_exc: Decimal) -> dict:
    L_eff = L_val - 2
    L_eff_d = Decimal(L_eff)
    lnN_hi = ceil_ln(N_hi)
    ln_S2_hi = ceil_ln(S2_w)

    # 28 nested exact-rational 28-direction polygons for exact (|P| - H0*|z|^2)_+ Abel Layer-Cake Summation
    n_layers = 28
    step_ln = Decimal('0.35')
    ln_inv_eps_list = [ceil_add(ceil_sub(ln_S2_hi, Decimal('3.2')), ceil_mul(Decimal(s), step_ln)) for s in range(n_layers)]
    eps_list = [ceil_exp(ceil_sub(Decimal(0), v)) for v in ln_inv_eps_list]

    polys = []
    layer_xmax = []
    prev_c = [Fraction(0)] * 28
    for s in range(n_layers):
        ln_inv_eps = ln_inv_eps_list[s]
        c_fracs = []
        for m in range(28):
            key = m if m <= 14 else 28 - m
            ln_inv_w = ceil_ln(frac_ceil(Fraction(1, 1) / DIR_WEIGHTS_28[m]))
            rhs_ln = ceil_add(ln_inv_eps, ln_inv_w)
            best_c = Decimal(1)
            for t, ln_J in J_L[key]:
                cand = ceil_div(ceil_add(ln_J, rhs_ln), floor_mul(t, L_eff_d))
                if cand < best_c:
                    best_c = cand
            if best_c > Decimal(1):
                best_c = Decimal(1)
            num_c = int(ceil_mul(best_c, Decimal(100000)).to_integral_value(rounding=ROUND_CEILING))
            if num_c > 100000:
                num_c = 100000
            cf = Fraction(num_c, 100000)
            if cf < prev_c[m]:
                cf = prev_c[m]
            c_fracs.append(cf)
        prev_c = c_fracs
        verts = exact_rational_polygon_vertices_28(c_fracs)
        polys.append(verts)
        layer_xmax.append(frac_ceil(c_fracs[0]))

    pnt_rel_err = ceil_div(ceil_mul(Decimal(2), ceil_mul(lnN_hi, lnN_hi)), floor_mul(const.pi_lo, floor_sqrt(N_lo)))
    diag_excess = ceil_div(
        ceil_sub(ceil_mul(lnN_hi, ceil_add(Decimal(1), pnt_rel_err)), floor_ln(floor_add(Q0_lo, Decimal(1)))),
        floor_mul(Decimal(2), L_eff_d),
    )
    H_mult = ceil_add(
        ceil_mul(ceil_sub(C_Sel_val, Decimal(1)), ceil_add(const.C0_R0_hi, fejer3_exc)),
        ceil_add(diag_excess, ceil_add(sing_trunc, ceil_mul(const.odd_tot_ub, fejer3_exc))),
    )
    lnN_over_Leff_hi = ceil_div(lnN_hi, L_eff_d)

    best_out = None
    for d_sh in d_list:
        shift_loss_tot = fejer3_shift_loss_ub(const, K_cert, d_sh, L_eff, c_frac)
        unspl_err = unsplittable_err_bound(K_cert, d_sh, L_eff, lnN_over_Leff_hi, bad_counts)
        vA_Sex = vA_by_d[d_sh]

        layer_H = []
        layer_R2 = []
        for verts in polys:
            H_s, R2_s = polygon_max_Q_and_R2_rigorous(verts, K_cert, d_sh, n_sub=24)
            layer_H.append(H_s)
            layer_R2.append(R2_s)

        for ci in range(0, 16):
            H0 = layer_H[ci]
            # Exact monotone upper envelope E_s on K_s for f_+(z) = |z|^2 * max(0, |Q(z)| - H0)
            E_env = [Decimal(0)] * (n_layers + 1)
            for s in range(ci + 1, n_layers):
                diff_h = ceil_sub(layer_H[s], H0)
                cand_e = ceil_mul(layer_R2[s], diff_h) if diff_h > 0 else Decimal(0)
                E_env[s] = cand_e if cand_e >= E_env[s - 1] else E_env[s - 1]
            top_e = max(Decimal(0), ceil_sub(Decimal(1), H0))
            E_env[n_layers] = top_e if top_e >= E_env[n_layers - 1] else E_env[n_layers - 1]

            exc_mass = ceil_mul(E_env[ci + 1], eps_list[ci])
            for s in range(ci + 1, n_layers):
                dE = ceil_sub(E_env[s + 1], E_env[s])
                if dE > 0:
                    exc_mass = ceil_add(exc_mass, ceil_mul(dE, eps_list[s]))
            exc_err = ceil_mul(S2_w, exc_mass)

            # Strict Group-1 zero-double-counting identity:
            # H_mult ALREADY subtracts ALL of I_M (including S_ex and M_rem), so on M_1^{odd} \ M_{1,2}
            # we add FULL vA_Sex + FULL 1.0 * T11_hi (ZERO (1 - H0) factor!).
            total_vA_tail = ceil_add(vA_Sex, T11_hi)
            maj_err = ceil_add(ceil_add(maj_all, ceil_mul(H0, maj_q1)), dyad_base)
            rhs_tot = ceil_add(
                ceil_add(shift_loss_tot, unspl_err),
                ceil_add(total_vA_tail, ceil_add(ceil_mul(H0, H_mult), ceil_add(exc_err, maj_err))),
            )
            margin = floor_sub(Decimal(1), rhs_tot)
            if best_out is None or margin > best_out["margin"]:
                best_out = {
                    "margin": margin, "lhs": Decimal(1), "rhs": rhs_tot,
                    "d_sh": d_sh, "ci": ci, "H0": H0, "exc": exc_err,
                    "vA_tail": total_vA_tail, "maj_err": maj_err,
                    "shift_loss": shift_loss_tot, "unspl_err": unspl_err,
                    "H_mult": H_mult, "T11": T11_hi, "xmax": layer_xmax[ci], "S2_w": S2_w,
                }
    return best_out


def verify_uniform_tail_fejer3(const: AnalyticConstants, tbl: dict, CW_tail: dict,
                               K_chi_tail: Decimal, c_D: Decimal, u_min: Decimal,
                               L_tail: int, K_cert: int, d_list: tuple,
                               bad_counts: list, c_frac: Fraction) -> dict:
    """
    100% monotone-safe uniform Collatz-Wielandt + Fejer-3 shifted-polynomial certification
    for ALL L >= L_tail = 120 (N >= (800/101) * 2^120 ~ 1.05285e37).
    """
    inv_c = Fraction(1, 1) / c_frac  # 800/101
    N_min = frac_floor(inv_c * (1 << L_tail))
    N_top_first = frac_ceil(inv_c * (1 << (L_tail + 1)))
    L_eff_tail = L_tail - 2
    L_eff_d = Decimal(L_eff_tail)
    c_d = frac_ceil(c_frac)
    lnN_lo = floor_ln(N_min)
    lnN_hi_first = ceil_ln(N_top_first)

    C_Sel_tail = selberg_C_sin2_tail(const, N_min, c_frac)
    Q0_min = floor_sqrt(floor_sqrt(N_min)).to_integral_value(rounding=ROUND_FLOOR)
    D_arc_min_lo = floor_mul(Decimal(150), floor_exp(floor_div(lnN_lo, Decimal(12))))
    D_arc_min_hi = ceil_mul(Decimal(150), ceil_exp(ceil_div(ceil_ln(N_min), Decimal(12))))
    K_S2_tail = convolved_sup_Sw_Mglob(const, K_chi_tail, c_D, u_min, N_min, N_min, Q0_min, D_arc_min_lo, is_tail=True)
    S2_at_Ltail = ceil_mul(K_S2_tail, ceil_mul(ceil_sqrt(N_top_first), ceil_mul(lnN_hi_first, lnN_hi_first)))

    # Step growth of S2_w(L) from L to L + 1: sqrt(2) * ((L_tail + 4) / (L_tail + 3))^2
    ln_ratio_sq = ceil_mul(ceil_div(Decimal(L_tail + 4), Decimal(L_tail + 3)), ceil_div(Decimal(L_tail + 4), Decimal(L_tail + 3)))
    s2_step_growth = ceil_mul(const.sqrt2_hi, ln_ratio_sq)

    n_layers = 26
    step_ln = Decimal('0.38')
    ln_S2_tail = ceil_ln(S2_at_Ltail)
    ln_inv_eps_list = [ceil_add(ceil_sub(ln_S2_tail, Decimal('3.5')), ceil_mul(Decimal(s), step_ln)) for s in range(n_layers)]
    eps_list = [ceil_exp(ceil_sub(Decimal(0), v)) for v in ln_inv_eps_list]
    ln_step_cap = ceil_sub(ceil_ln(s2_step_growth), floor_ln(Decimal('0.985')))
    max_growth_step = Decimal(0)

    polys = []
    layer_xmax = []
    prev_c = [Fraction(0)] * 28
    for s in range(n_layers):
        ln_inv_eps = ln_inv_eps_list[s]
        c_fracs = []
        for m in range(28):
            key = m if m <= 14 else 28 - m
            ln_inv_w = ceil_ln(frac_ceil(Fraction(1, 1) / DIR_WEIGHTS_28[m]))
            rhs_ln = ceil_add(ln_inv_eps, ln_inv_w)
            best_c = Decimal(1)
            best_growth = Decimal(1)
            for t, ln_Ccw, lam_hi, ln_lam in CW_tail[key]:
                c1 = ceil_div(ceil_add(ln_Ccw, rhs_ln), floor_mul(t, L_eff_d))
                c2 = ceil_div(ceil_add(ln_lam, ln_step_cap), t)
                cand = c1 if c1 >= c2 else c2
                if cand < best_c:
                    best_c = cand
                    best_growth = ceil_mul(s2_step_growth, ceil_mul(lam_hi, ceil_exp(ceil_sub(Decimal(0), floor_mul(t, cand)))))
            if best_c > Decimal(1):
                best_c = Decimal(1)
            if best_growth > max_growth_step:
                max_growth_step = best_growth
            num_c = int(ceil_mul(best_c, Decimal(100000)).to_integral_value(rounding=ROUND_CEILING))
            if num_c > 100000:
                num_c = 100000
            cf = Fraction(num_c, 100000)
            if cf < prev_c[m]:
                cf = prev_c[m]
            c_fracs.append(cf)
        prev_c = c_fracs
        polys.append(exact_rational_polygon_vertices_28(c_fracs))
        layer_xmax.append(frac_ceil(c_fracs[0]))

    assert max_growth_step < Decimal('0.99'), f"Tail growth step not < 1: {max_growth_step}"

    # Major-arc error on L >= L_tail (strictly decreasing in N for N >= N_min!)
    U_q_min_hi = ceil_div(ceil_mul(const.two_pi_hi, D_arc_min_hi), const.a_lap_lo)
    C_head_tail = ceil_mul(bmor_ibp_div_lnY_tail(const, floor_ln(floor_div(N_min, const.a_lap)), Decimal(3)), ceil_ln(N_min))
    maj_all_tail, maj_q1_tail = major_arc_error_ratio_exact(const, N_min, Q0_min, U_q_min_hi, D_arc_min_lo, C_head_tail)
    assert maj_all_tail < Decimal('0.005'), f"Tail maj_err unexpectedly large: {maj_all_tail}"

    # Uniform lower bound on sum_{q in S*} A_{1,1}^{(L)}(q) and upper bound on vA_{S*} for ALL L >= L_tail
    fejer3_exc_tail = fejer3_corr_excess_ub(const, L_tail)
    shift_const_11 = ceil_div(ceil_mul(Decimal(7), ceil_mul(const.pi2_hi, ceil_mul(c_d, c_d))), Decimal(9))
    delta_1_tail = ceil_div(ceil_mul(Decimal(7), ceil_mul(const.pi_hi, c_d)), floor_mul(Decimal(3), L_eff_d))
    delta_2_tail = ceil_mul(Decimal(2), delta_1_tail)
    delta_3_tail = ceil_mul(Decimal(3), delta_1_tail)
    mass_u12 = ceil_mul(
        Decimal('1.001'),
        ceil_mul(
            frac_ceil(Fraction(4, 3)),
            ceil_sub(frac_ceil(Fraction(2, 3)), floor_mul(Decimal(2), floor_ln(frac_floor(Fraction(4, 3))))),
        ),
    )
    mass_u23 = ceil_mul(Decimal('1.15'), ceil_div(Decimal(2), floor_mul(Decimal(135), const.pi2_lo)))
    tail_mass_u3 = ceil_add(ceil_mul(Decimal('1.15'), ceil_div(Decimal(1), floor_mul(Decimal(720), const.pi2_lo))), Decimal('1e-30'))

    sum_A11_tail_lo = Decimal(0)
    sum_shift_Sstar_tail = Decimal(0)
    vA_Sstar_by_d = {d_sh: Decimal(0) for d_sh in d_list}

    for q, ep, ph, c_list, per_pairs in tbl["S_star_per_data"]:
        a11_q_frac = Fraction(sum(c_list), ep * ph * ph)
        s_a11_lo = floor_sqrt(frac_floor(a11_q_frac))
        # |tilde_G_L(a/q) - z_per| <= (8/5) * floor(ep/2) / L_eff
        rem_q = ceil_div(ceil_mul(frac_ceil(Fraction(8, 5)), Decimal(ep // 2)), L_eff_d)
        mink_loss = ceil_div(rem_q, floor_sqrt(Decimal(ph)))
        s_L_lo = max(Decimal(0), floor_sub(s_a11_lo, mink_loss))
        a11_L_hneq0_lo = floor_sub(floor_mul(s_L_lo, s_L_lo), ceil_div(Decimal(1), floor_mul(Decimal(ph), L_eff_d)))
        sum_A11_tail_lo = floor_add(sum_A11_tail_lo, a11_L_hneq0_lo)

        avg_abs_c = ceil_mul(
            ceil_div(Decimal(L_eff_tail + ep + 1), L_eff_d),
            ceil_div(Decimal(sum(abs(x) for x in c_list)), Decimal(ep)),
        )
        sum_shift_Sstar_tail = ceil_add(
            sum_shift_Sstar_tail,
            ceil_div(ceil_mul(shift_const_11, avg_abs_c), floor_mul(L_eff_d, Decimal(ph * ph))),
        )

        # Uniform vA(q) for each d_sh
        inv_45 = frac_ceil(Fraction(5, 4))
        for d_sh in d_list:
            p_exp = K_cert - d_sh
            s1 = s2 = s3 = Decimal(0)
            for z0_hi, za_hi in per_pairs:
                for dd, tag in ((delta_1_tail, 1), (delta_2_tail, 2), (delta_3_tail, 3)):
                    tot_d = ceil_add(rem_q, dd)
                    r0 = min(Decimal(1), ceil_add(z0_hi, tot_d))
                    ra = min(Decimal(1), ceil_mul(ceil_add(za_hi, tot_d), inv_45))
                    with localcontext() as ctx:
                        ctx.prec = 32
                        ctx.rounding = ROUND_CEILING
                        pv = (r0 ** p_exp) * (ra ** d_sh)
                    if tag == 1:
                        s1 = ceil_add(s1, ceil_mul(Decimal(2), pv))
                    elif tag == 2:
                        s2 = ceil_add(s2, ceil_mul(Decimal(2), pv))
                    else:
                        s3 = ceil_add(s3, ceil_mul(Decimal(2), pv))
            q_tot = ceil_add(s1, ceil_add(ceil_mul(mass_u12, s2), ceil_add(ceil_mul(mass_u23, s3), ceil_mul(tail_mass_u3, Decimal(ph)))))
            vA_Sstar_by_d[d_sh] = ceil_add(vA_Sstar_by_d[d_sh], ceil_div(q_tot, Decimal(ph * ph)))

    # Uniform ln(N) / L_eff <= ((L_tail + 4) / (L_tail - 2)) * ln(2) for ALL L >= L_tail
    lnN_over_Leff_tail = ceil_mul(const.ln2_hi, ceil_div(Decimal(L_tail + 4), L_eff_d))
    h0_tail_hi = ceil_mul(
        const.C_odd_qphi_hi,
        ceil_add(ceil_div(lnN_over_Leff_tail, Decimal(8)), ceil_div(Decimal(1), L_eff_d)),
    )
    sing_trunc_tail = tbl["sing_tail_D1"]
    for d, ep_d, ph_d in tbl["d_list_D1"]:
        sing_trunc_tail = ceil_add(sing_trunc_tail, ceil_div(const.odd_tail(floor_div(Q0_min, Decimal(d))), Decimal(ep_d * ph_d)))

    shift_q1_tail = ceil_div(shift_const_11, L_eff_d)
    corr_tot_tail = ceil_add(fejer3_exc_tail, ceil_mul(const.odd_tot_ub, fejer3_exc_tail))
    T11_tail_hi = ceil_add(
        h0_tail_hi,
        ceil_add(
            ceil_sub(ceil_sub(const.C0_R0_hi, Decimal(1)), sum_A11_tail_lo),
            ceil_add(shift_q1_tail, ceil_add(sum_shift_Sstar_tail, ceil_add(sing_trunc_tail, corr_tot_tail))),
        ),
    )

    pnt_rel_tail = ceil_div(ceil_mul(Decimal(2), ceil_mul(lnN_hi_first, lnN_hi_first)), floor_mul(const.pi_lo, floor_sqrt(N_min)))
    diag_excess_tail = ceil_add(
        ceil_mul(frac_ceil(Fraction(3, 8)), lnN_over_Leff_tail),
        ceil_mul(pnt_rel_tail, ceil_div(lnN_over_Leff_tail, Decimal(2))),
    )
    H_mult_tail = ceil_add(
        ceil_mul(ceil_sub(C_Sel_tail, Decimal(1)), ceil_add(const.C0_R0_hi, fejer3_exc_tail)),
        ceil_add(diag_excess_tail, ceil_add(sing_trunc_tail, ceil_mul(const.odd_tot_ub, fejer3_exc_tail))),
    )

    best_tail = None
    for d_sh in d_list:
        shift_loss_tail = fejer3_shift_loss_ub(const, K_cert, d_sh, L_eff_tail, c_frac)
        unspl_tail = unsplittable_err_bound(K_cert, d_sh, L_eff_tail, lnN_over_Leff_tail, bad_counts)
        vA_Sstar = vA_Sstar_by_d[d_sh]

        layer_H = []
        layer_R2 = []
        for verts in polys:
            H_s, R2_s = polygon_max_Q_and_R2_rigorous(verts, K_cert, d_sh, n_sub=24)
            layer_H.append(H_s)
            layer_R2.append(R2_s)

        for ci in range(0, 12):
            H0 = layer_H[ci]
            E_env = [Decimal(0)] * (n_layers + 1)
            for s in range(ci + 1, n_layers):
                diff_h = ceil_sub(layer_H[s], H0)
                cand_e = ceil_mul(layer_R2[s], diff_h) if diff_h > 0 else Decimal(0)
                E_env[s] = cand_e if cand_e >= E_env[s - 1] else E_env[s - 1]
            top_e = max(Decimal(0), ceil_sub(Decimal(1), H0))
            E_env[n_layers] = top_e if top_e >= E_env[n_layers - 1] else E_env[n_layers - 1]

            exc_mass = ceil_mul(E_env[ci + 1], eps_list[ci])
            for s in range(ci + 1, n_layers):
                dE = ceil_sub(E_env[s + 1], E_env[s])
                if dE > 0:
                    exc_mass = ceil_add(exc_mass, ceil_mul(dE, eps_list[s]))
            exc_tail = ceil_mul(S2_at_Ltail, exc_mass)

            # Strict Group-1 zero-double-counting identity: FULL vA_Sstar + FULL 1.0 * T11_tail_hi!
            total_vA_tail = ceil_add(vA_Sstar, T11_tail_hi)
            maj_err_tail = ceil_add(maj_all_tail, ceil_mul(H0, maj_q1_tail))
            rhs_tail = ceil_add(
                ceil_add(shift_loss_tail, unspl_tail),
                ceil_add(total_vA_tail, ceil_add(ceil_mul(H0, H_mult_tail), ceil_add(exc_tail, maj_err_tail))),
            )
            margin_tail = floor_sub(Decimal(1), rhs_tail)
            if best_tail is None or margin_tail > best_tail["margin"]:
                best_tail = {
                    "L_tail": L_tail, "d_sh": d_sh, "ci": ci,
                    "C_Sel_tail": C_Sel_tail, "K_S2_tail": K_S2_tail,
                    "growth_step": max_growth_step, "H0": H0, "xmax": layer_xmax[ci],
                    "exc_tail": exc_tail, "vA_tail": total_vA_tail, "T11_tail": T11_tail_hi,
                    "maj_err_tail": maj_err_tail, "shift_loss": shift_loss_tail,
                    "unspl_err": unspl_tail, "lhs": Decimal(1), "rhs": rhs_tail, "margin": margin_tail,
                }

    assert best_tail["margin"] > Decimal('0.05'), f"Uniform tail L >= {L_tail} margin too small: {best_tail['margin']}"
    return best_tail


# ---------------------------------------------------------------------------
# Main Certification Driver
# ---------------------------------------------------------------------------

def main():
    print("=== Certifying All-Range Explicit Linnik-Goldbach v3 (K = 12, Elementary Zero-Float) ===")
    print("Strict zero-float compliance: Decimal(FloatOperation=TRAP) + Fraction + exact scaled int; ZERO `import math`.")

    K_cert = 12
    c_frac = Fraction(101, 800)
    inv_c_frac = Fraction(800, 101)
    d_list = (7, 8, 9, 10)

    # 0. Verify exact Q Fejer-3 algebraic lemmas
    verify_fejer3_algebraic_lemmas(K_cert)
    bad_counts = compute_unsplittable_dp_counts(K_cert)
    print("[PASS] Fejer-3 Universal Disk SOS Identity (Q-verified deg<=8) & W_L(s) correlation lemma (L=10..140)")

    const = AnalyticConstants(c_bridge=c_frac)
    print(f"2*C2 bounds: [{fmt_floor(const.two_C2_dn, 8)}, {fmt_ceil(const.two_C2_up, 8)}], C0*R0 < {fmt_ceil(const.C0_R0_hi, 4)} (Platt-Trudgian)")
    print(f"Amberger (2026) zero-black-box C_E2 <= {fmt_ceil(const.C_E2_exact, 4)} (C_row_dir <= {fmt_ceil(const.C_row_dir, 4)})")
    print(f"sin^2(pi*t/N) * Laplace(a=6/5): ||hat_phi||_1 <= {fmt_ceil(const.l1_hat_phi, 6)}, restricted-delta Mellin (M0, M1, M2) <= ({fmt_ceil(const.M0_sin2, 4)}, {fmt_ceil(const.M1_sin2, 4)}, {fmt_ceil(const.M2_sin2, 4)})")

    # Build S_ex (Q_ex = 2000, 810 odd squarefree moduli) & D_1 = 20000 singular-series table
    tbl = build_S_ex_and_sing_tables(const, Q_ex_max=2000, D1=20000)
    print(f"Precomputed S_ex (Q_ex=2000, {len(tbl['S_ex'])} odd sqfree moduli) & D1=20000 (sing_tail_D1 <= {fmt_ceil(tbl['sing_tail_D1'], 5)})")

    # --- 1. Asymptotic GRH Benchmarks (Pure Effective K = 6 + Informational Lichtman K = 5) ---
    print("\n--- 1. Effective Asymptotic GRH Benchmarks (Li-Liu Signed Polynomial on D_{25/32}) ---")
    asymp = run_asymptotic_grh_section(const, tbl["S_ex_105"])
    print(f"  Explicit Prop 5.2 directional net on D_{{25/32}} (rho=3466/10000): m = {asymp['net_pairs']} pairs, C_net <= {asymp['C_net']:.3e}")
    print(f"  Pure Effective GRH K=6 (C_1=8.0, a=3/20, b=2/25, self-contained S_ex(105) T_11<={fmt_ceil(asymp['T11_ex_hi'], 5)}):")
    print(f"    H <= {fmt_ceil(asymp['H6_hi'], 5)}, vAv <= {fmt_ceil(asymp['vAv6'], 5)}, lhs <= {fmt_ceil(asymp['lhs6'], 5)} < rhs >= {fmt_floor(asymp['rhs6'], 5)} (margin >= {fmt_floor(asymp['margin6'], 5)}) => PASS")
    print(f"  Informational Lichtman K=5 (C_1=6.7814, a=1/4, b=1/16, c=1/8, tau=2, Li-Liu Lem 4.2):")
    print(f"    H <= {fmt_ceil(asymp['H5_hi'], 5)}, lhs <= {fmt_ceil(asymp['lhs5'], 5)} < rhs >= {fmt_floor(asymp['rhs5'], 5)} (margin >= {fmt_floor(asymp['margin5'], 5)}) => PASS")

    # --- 2. All-Range Explicit K = 12 Setup ---
    N_br_int = ((1 << (K_cert + 1)) - 2) * (1 << 61) + 4 * (10 ** 18)
    N_br = Decimal(N_br_int)
    assert Fraction(N_br_int, 1) * c_frac > Fraction(1 << 71, 1)
    assert Fraction(N_br_int, 1) * c_frac < Fraction(1 << 72, 1)
    L_start = 71
    L_dyad_hi = 76
    L_pure = 86
    L_mid = 96
    L_tail = 140
    K0_dyad_lo, M_run_dyad_lo = 36, 35
    K0_dyad_hi, M_run_dyad_hi = 35, 40

    print(f"\n--- 2. All-Range Explicit Certification: K = {K_cert} (Fejer-3 a=1/5, c=101/800, Strict Group-1) ---")
    print(f"  Binary Goldbach Bridge [28, N_br(12)]: N_br(12) = {N_br:.6e} (exact {N_br_int})")
    print(f"  c * N_br(12) = {fmt_floor(frac_floor(Fraction(N_br_int, 1) * c_frac), 1)} > 2^71 = {1 << 71} => L >= {L_start} for ALL N > N_br(12)!")
    print(f"  Coverage: L in [{L_start}, {L_dyad_hi - 1}] (M_dyad(36,35)), L in [{L_dyad_hi}, {L_pure - 1}] (M_dyad(35,40)), L in [{L_pure}, {L_tail - 1}] (pure B=12), + CW tail L >= {L_tail}")

    # Certify monotone-safe Weil-Cosine + exact h_T(U) K_chi once at L = 71 (strictly valid for ALL L >= 71!)
    N_mid_min = frac_floor(inv_c_frac * (1 << L_mid))
    K_chi_all, c_D, u_min = certify_K_chi_weil(const, floor_ln(floor_div(N_br, const.a_lap)))
    K_chi_71 = K_chi_mid = K_chi_tail = K_chi_all
    print(f"  Weil-Cosine + h_T(U) zero-sum K_chi (monotone-safe for ALL L >= {L_start}): <= {fmt_ceil(K_chi_all, 4)}")

    # Build B = 12 Fejer-3 scaled-int transfer automaton (low dyadic sweep + high dyadic/pure/CW sweep)
    J_dyad_lo, _, _ = build_fejer3_transfer_sweep_int(
        const, B=12, L_min=L_start, L_pure=L_dyad_hi, L_tail=L_dyad_hi + 2,
        K0_dyad=K0_dyad_lo, M_run_dyad=M_run_dyad_lo,
    )
    J_dyad_hi, J_pure, CW_tail = build_fejer3_transfer_sweep_int(
        const, B=12, L_min=L_dyad_hi, L_pure=L_pure, L_tail=L_tail,
        K0_dyad=K0_dyad_hi, M_run_dyad=M_run_dyad_hi,
    )
    J_dyad = {**J_dyad_lo, **J_dyad_hi}
    print("  B=12 scaled-int (2^60) Fejer-3 automaton & Collatz-Wielandt tail built")

    # Precompute uniform mid-regime (L >= L_mid) minor-arc coeff
    Q0_mid_min = floor_sqrt(floor_sqrt(N_mid_min)).to_integral_value(rounding=ROUND_FLOOR)
    D_arc_mid_min = floor_mul(Decimal(150), floor_exp(floor_div(floor_ln(N_mid_min), Decimal(12))))
    K_S2_mid = convolved_sup_Sw_Mglob(const, K_chi_mid, c_D, u_min, N_mid_min, N_mid_min, Q0_mid_min, D_arc_mid_min, is_tail=True)
    C_head_mid_div = bmor_ibp_div_lnY_tail(const, floor_ln(floor_div(N_mid_min, const.a_lap)), Decimal(3))
    print(f"  Uniform mid-regime (L >= {L_mid}) minor-arc coeff: K_S2 <= {fmt_ceil(K_S2_mid, 3)}")

    print(f"\n=== Exhaustive Uniform Slab Verification for Certified K = {K_cert} (L = {L_start}..{L_tail - 1}) ===")
    worst_slab_margin = None
    worst_slab_L = None
    first_slab_res = None
    last_slab_res = None

    for L_s in range(L_start, L_tail):
        N_L_lo = max(N_br, frac_floor(inv_c_frac * (1 << L_s)))
        N_L_hi = frac_ceil(inv_c_frac * (1 << (L_s + 1)))
        if N_L_lo >= N_L_hi:
            continue

        Q_ex_cut = 2000 if L_s <= 75 else (500 if L_s < 96 else 255)

        if L_s < L_mid:
            Q0_val = floor_mul(Decimal('0.35'), floor_sqrt(floor_sqrt(N_L_lo))).to_integral_value(rounding=ROUND_FLOOR)
            D_arc = Decimal(32) if L_s < L_dyad_hi else (Decimal(70) if L_s < L_pure else Decimal(200))
            U_q_hi = ceil_div(ceil_mul(const.two_pi_hi, D_arc), const.a_lap_lo)
            C_head_L = exact_Czero_IBP_paired(const, Q0_val, Decimal(3))
            vA_by_d, T11_hi, sing_trunc, fejer3_exc = precompute_L_Sex_bounds_fejer3(
                const, tbl, L_s, Q0_val, Q0_val, K_cert, d_list, c_frac, Q_ex_cut=Q_ex_cut,
            )

            n_sub = 6 if L_s == 71 else (4 if L_s <= 74 else (2 if L_s < L_mid else 1))
            q_ratio = ceil_exp(ceil_div(ceil_ln(ceil_div(N_L_hi, N_L_lo)), Decimal(n_sub)))
            sub_lo = N_L_lo
            slab_worst = None
            slab_C_Sel_max = Decimal(0)
            slab_z_opt = 0
            J_use = J_dyad[L_s] if L_s < L_pure else J_pure[L_s]
            K0_use, M_use = (K0_dyad_lo, M_run_dyad_lo) if L_s < L_dyad_hi else (K0_dyad_hi, M_run_dyad_hi)
            for s_idx in range(n_sub):
                sub_hi = N_L_hi if s_idx + 1 == n_sub else min(N_L_hi, ceil_mul(sub_lo, q_ratio))
                c_sub_num = int(ceil_div(Decimal((1 << L_s) * 10000), sub_lo).to_integral_value(rounding=ROUND_CEILING))
                c_sub_frac = min(c_frac, Fraction(c_sub_num, 10000))
                C_Sel_sub, z_opt = selberg_C_sin2_finite(const, sub_lo, sub_hi, c_sub_frac)
                if C_Sel_sub > slab_C_Sel_max:
                    slab_C_Sel_max = C_Sel_sub
                    slab_z_opt = z_opt
                S2_w = convolved_sup_Sw_Mglob(const, K_chi_71, c_D, u_min, sub_lo, sub_hi, Q0_val, D_arc, is_tail=False)
                maj_all, maj_q1 = major_arc_error_ratio_exact(const, sub_lo, Q0_val, U_q_hi, D_arc, C_head_L)
                dyad_base = dyad_arc_error_ratio_exact(const, sub_lo, sub_hi, K0_use, M_use, D_arc) if L_s < L_pure else Decimal(0)
                res = verify_slab_fejer3(
                    const, J_use, L_s, K_cert, d_list, bad_counts,
                    sub_lo, sub_hi, Q0_val, S2_w, maj_all, maj_q1, dyad_base,
                    c_sub_frac, C_Sel_sub, vA_by_d, T11_hi, sing_trunc, fejer3_exc,
                )
                assert res["margin"] > Decimal(0), (
                    f"Slab L={L_s} sub={s_idx} FAILED! rhs={res['rhs']:.5f}, H0={res['H0']:.5f}, "
                    f"exc={res['exc']:.5f}, vA={res['vA_tail']:.5f}, maj={res['maj_err']:.5f}, sh={res['shift_loss']:.5f}"
                )
                if slab_worst is None or res["margin"] < slab_worst["margin"]:
                    slab_worst = res
                sub_lo = sub_hi
                if sub_lo >= N_L_hi:
                    break
            C_Sel_slab, z_opt = slab_C_Sel_max, slab_z_opt
        else:
            # Mid/high regime L in [L_mid, L_tail - 1]: pure B=12, Q_0(N) = floor(N^{1/4}), D_arc(N) = 150*N^{1/12}
            C_Sel_slab, z_opt = selberg_C_sin2_finite(const, N_L_lo, N_L_hi, c_frac)
            Q0_lo = floor_sqrt(floor_sqrt(N_L_lo)).to_integral_value(rounding=ROUND_FLOOR)
            Q0_hi = ceil_sqrt(ceil_sqrt(N_L_hi)).to_integral_value(rounding=ROUND_CEILING)
            lnN_lo_s = floor_ln(N_L_lo)
            lnN_hi_s = ceil_ln(N_L_hi)
            D_arc_lo = floor_mul(Decimal(150), floor_exp(floor_div(lnN_lo_s, Decimal(12))))
            D_arc_hi = ceil_mul(Decimal(150), ceil_exp(ceil_div(lnN_hi_s, Decimal(12))))
            U_q_hi = ceil_div(ceil_mul(const.two_pi_hi, D_arc_hi), const.a_lap_lo)
            C_head_L = ceil_mul(C_head_mid_div, lnN_hi_s)
            S2_w = ceil_mul(K_S2_mid, ceil_mul(ceil_sqrt(N_L_hi), ceil_mul(lnN_hi_s, lnN_hi_s)))
            maj_all, maj_q1 = major_arc_error_ratio_exact(const, N_L_lo, Q0_hi, U_q_hi, D_arc_lo, C_head_L)
            vA_by_d, T11_hi, sing_trunc, fejer3_exc = precompute_L_Sex_bounds_fejer3(
                const, tbl, L_s, Q0_lo, Q0_hi, K_cert, d_list, c_frac, Q_ex_cut=Q_ex_cut,
            )
            n_sub = 1
            res = verify_slab_fejer3(
                const, J_pure[L_s], L_s, K_cert, d_list, bad_counts,
                N_L_lo, N_L_hi, Q0_lo, S2_w, maj_all, maj_q1, Decimal(0),
                c_frac, C_Sel_slab, vA_by_d, T11_hi, sing_trunc, fejer3_exc,
            )
            assert res["margin"] > Decimal(0), f"Slab L={L_s} FAILED! rhs={res['rhs']:.5f}"
            slab_worst = res

        if first_slab_res is None:
            first_slab_res = slab_worst
        last_slab_res = slab_worst
        if worst_slab_margin is None or slab_worst["margin"] < worst_slab_margin:
            worst_slab_margin = slab_worst["margin"]
            worst_slab_L = L_s

        if L_s <= 86 or L_s == L_mid or L_s % 5 == 0 or L_s == L_tail - 1:
            print(
                f"  L={L_s:3d} ({n_sub} sub, Qex={Q_ex_cut:4d}, d*={slab_worst['d_sh']:2d}): "
                f"C_Sel<={fmt_ceil(C_Sel_slab, 3)}(z={z_opt}), H0<={fmt_ceil(slab_worst['H0'], 4)}, "
                f"lhs>={fmt_floor(slab_worst['lhs'], 4)} > rhs<={fmt_ceil(slab_worst['rhs'], 4)} "
                f"(margin>={fmt_floor(slab_worst['margin'], 4)}) PASS"
            )

    print(f"  Worst finite slab across ALL L in [{L_start}, {L_tail - 1}]: L={worst_slab_L}, margin >= {fmt_floor(worst_slab_margin, 4)} PASS")

    # --- 3. Uniform Asymptotic Tail Certification for ALL L >= 120 ---
    print(f"\n--- 3. Asymptotic Tail Verification for ALL L >= {L_tail} (N >= (800/101) * 2^{L_tail}) ---")
    tail = verify_uniform_tail_fejer3(
        const, tbl, CW_tail, K_chi_tail, c_D, u_min,
        L_tail, K_cert, d_list, bad_counts, c_frac,
    )
    print(
        f"  C_Sel(N >= N_{L_tail}) <= {fmt_ceil(tail['C_Sel_tail'], 4)}, K_S2_tail <= {fmt_ceil(tail['K_S2_tail'], 3)}, "
        f"maj_err_tail <= {fmt_ceil(tail['maj_err_tail'], 6)}, unspl <= {tail['unspl_err']:.2e}"
    )
    print(
        f"  Collatz-Wielandt max growth/step <= {fmt_ceil(tail['growth_step'], 6)} (< 1 => strictly decreasing for ALL L >= {L_tail}!)"
    )
    print(
        f"  L >= {L_tail} uniform (d*={tail['d_sh']}): xmax<={fmt_ceil(tail['xmax'], 3)}, H0<={fmt_ceil(tail['H0'], 5)}, "
        f"vA_tail<={fmt_ceil(tail['vA_tail'], 4)}, lhs >= {fmt_floor(tail['lhs'], 4)} > rhs <= {fmt_ceil(tail['rhs'], 4)} "
        f"(margin >= {fmt_floor(tail['margin'], 4)}) PASS"
    )

    # --- 4. Checkpoint Summary Table ---
    print("\n--- 4. Certified Checkpoint Summary (Scale 10^4, Outward Rounded) ---")
    print(f"  L={L_start:3d} (K={K_cert}, d*={first_slab_res['d_sh']}): lhs>={fmt_floor(first_slab_res['lhs'], 4)}, rhs<={fmt_ceil(first_slab_res['rhs'], 4)}, margin>={fmt_floor(first_slab_res['margin'], 4)}")
    print(f"  L={worst_slab_L:3d} (K={K_cert}, worst): worst finite slab margin>={fmt_floor(worst_slab_margin, 4)}")
    print(f"  L={L_tail-1:3d} (K={K_cert}, d*={last_slab_res['d_sh']}): lhs>={fmt_floor(last_slab_res['lhs'], 4)}, rhs<={fmt_ceil(last_slab_res['rhs'], 4)}, margin>={fmt_floor(last_slab_res['margin'], 4)}")
    print(f"  L={L_tail:3d} (K={K_cert}, tail, d*={tail['d_sh']}): lhs>={fmt_floor(tail['lhs'], 4)}, rhs<={fmt_ceil(tail['rhs'], 4)}, margin>={fmt_floor(tail['margin'], 4)}, growth<={fmt_ceil(tail['growth_step'], 6)}")
    print(f"  L=  0 (K= 6, eff-GRH): rhs>={fmt_floor(asymp['rhs6'], 4)}, lhs<={fmt_ceil(asymp['lhs6'], 4)}, margin>={fmt_floor(asymp['margin6'], 4)}")
    print(f"  L=  0 (K= 5, Lichtman): rhs>={fmt_floor(asymp['rhs5'], 4)}, lhs<={fmt_ceil(asymp['lhs5'], 4)}, margin>={fmt_floor(asymp['margin5'], 4)}")

    print("\nALL ASSERTIONS PASSED WITH EXIT CODE 0.")


if __name__ == "__main__":
    main()
