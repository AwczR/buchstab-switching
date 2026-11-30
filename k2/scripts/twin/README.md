# Twin-prime Chen ray under GRH (`p + 2 = P_2`): numerical certificates

Two independent certificates for: for all x >= x0, some prime p <= x has Omega(p + 2) <= 2
(positive switching balance). The positive weighted count grows like x/log^2 x, so this also gives
infinitely many such p.

## 1. `certify_twin_grh.py` (zero-float Decimal, mirrors `../certify_pure_grh_1p2.py`)

Run: `python3 certify_twin_grh.py [ray_cert_dir]`. Takes about 90 s, stdlib only. Writes
`data/certified_twin_grh_frontier.json`.

The model counts A = {p + 2 : p <= x} without weights, and B = {p1 p2 p3 - 2}.
The normalised inequality is the even-N one with N -> x. The density is g = 1/phi on odd
squarefree d. The singular series is exactly 2 C_2. The A-remainder explicit-formula
constants (k1_hat, k0_hat) are uniform in the reduced residue class, here -2 mod d. The LP
witnesses in `../data/` are reused. Twin thresholds (identical to the even-N model):

| regime | const 1-step | var-weight LP | 2-step quad |
|---|---|---|---|
| bochner_sqfree (c_mod 41/100) | 10^356 (L0 = 819.72) | 10^288 (663.14) | 10^287 (L0 = 660.84, loglog x0 = 6.494) |
| bochner | 10^372 | 10^303 | 10^301 |
| parzen delta=1/25 | 10^390 | 10^320 | 10^316 |
| polyspline | 10^608 | 10^480 | 10^478 |

ASSUMED, not derived for twins: rem_b = 9/500, the B-set dispersion remainder. The even-N proof
bounds character sums of chi(p1 p2 p3) times chi-bar(N). Twins replace chi-bar(N) with
chi-bar(2), which has the same modulus, but no twin Lean proof exists yet.

## 2. Float-interval ray: much smaller L0 (code in `twin-ray/` at the repository root)

This builds on the Shen-Li-style ray tools (toolkit `indep_ray_tools.tgz`, extracted to
/home/claude/indep). Weight: Lambda(n)(1 - n/x) on n <= x, sifted sequence n + 2, X = x/2.
`twin_patch.py` changes three things:
1. Ordinary side: unchanged. The GRH progression bound
   sqrt(x)(max(6.254, 0.5375 log d) + L/800) is uniform in the class (-2 mod d).
2. Switched principal mass: sum of primes P(T)/T^2 is replaced by
   TW(t, L) >= T^-2 sum_{p<=T} (T - p)(1 - log(T/p)/L). The bound comes from
   theta(x) = x + O(sqrt x log^2 x / 25) by partial summation (derivation in the docstring).
   It is checked against exact prime sums at t = 15..17.
3. Mellin factor: W(t) = (1 - t + 2/x)_+ (1 + log t / L) has W^(w) = c^{w+1}/(w(w+1)) [..].
   This decays like 1/tau^2 instead of the delta-smoothed sharp cut. J0 drops from 2.84 to
   0.54 and J1 from 12.9 to 0.96, so the switched remainder is about 5x smaller.

`certify_twin_grh.py` audits the chain JSON (contiguity, net > 0, a >= k) with Decimal parsing.
The ray numbers themselves come from numpy float64 interval arithmetic with 1e-15 per-op and
1e-12 transcendental widening (the toolkit's ival.py), not from this Decimal engine.

### Ray result

Coverage:
- L in [190, 318.43]: 25 hybrid range segments (`chain_190.jsonl`; P1=3000, HK0=4536, TLO=0.485,
  theta=0.45, y=0.31L, z=max(0.096L, 20.3)). The smallest net is +2.4e-5, at L1=194.80.
- L >= 310: G ray (`gray.jsonl`; theta=0.46, TLO=0.48), net +0.00074, min(a-k) = 1.13.

Certified: L0 = log x0 = 190, log log x0 = 5.247. The analogous even-N ray in these tools starts
at L = 200.

Below 190 the result is negative: about -0.0011 at 188 and -0.0045 at 185, because log z >= 20
forces z/L upward. Reproduce one segment with
`P1=3000 python3 twin_rc.py 190 0.45 0.31 3000 0.106842105 1.0025`, about 10 s.
