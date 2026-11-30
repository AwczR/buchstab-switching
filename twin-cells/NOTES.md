# Twin-prime port of the Our-Proof Section-4 cell verifier

Target: for every real x with 47.47 <= L = log x <= 158, under GRH,

    T(x) = #{2 < p <= x : p prime, p+2 squarefree, Omega(p+2) <= 2} >= c x / L^2,

with c = 0.0044 (which is also >= 0.004374 = 0.0059 S(2), the tail constant).

Source: Our-Proof `section-4/` (Li and Shen), clone at `/home/user/ourproof`
(same tree as `/home/claude/twcells/ext/op`). The analytic notes are
`section-4/analytic-bounds.tex`; equation numbers (1)-(30) and section labels
fin:1-fin:18 below refer to that file. Use was authorised by the user
(cooperation permission from the authors). The clone was never edited. Their 12
verifier files were copied to `code/` and patched there; every patch line
carries a `TWIN` comment. `orig/` (not shipped, identical to upstream) was
used for the reproduction runs. All Python was run as `python3 -I -B` through a
small runner, `run.py` or `tools/driver.py`, that puts only the named code directory on
`sys.path`.

## 0. Reproduction of the upstream tool (step 1)

Three even-N cells were rerun with the unchanged code and the exact
`commands.txt` arguments. The printed rows match `runs/*.log` byte for byte:

| cell | run | upstream net (log) | rerun |
|---|---|---|---|
| [43, 43.125], quadratic weight, mixed levels | 001 | 0.008942258 | identical (9 rows) |
| [60, 60.0078125], quadratic weight, mixed levels | 013 | 0.000487951 | identical (12 rows) |
| [151, 151.5], linear weight | 085 | 0.002704978 | identical (5 rows) |

Each cell takes 10-25 s in one process. Logs are in `repro/`.

## 1. Dictionary: shift role and length role

In the even-N problem the sieved sequence is m = N - t, with prime t < N and
weight a_t = w(t/N) Lambda(t) 1_{(t,N)=1}. In the twin problem it is m = p + 2,
with weight a_p = w(p/N) Lambda(p) 1_{p odd}. Here **N := x is real** and is
used only as the length. The shift N becomes the shift 2. We use the quadratic
weight w(u) = u(1-u) (fin:9) on the whole range, so X = N/6.

The Section-4 analysis uses the shift only through:

1. the local densities g_N(l) = 1_{l not dividing N}/(l-1);
2. the residue class of the progressions, N mod d;
3. coprimality to N;
4. the switched weight, which depends on where the prime sits.

For twin, every odd l has density 1/(l-1), because p = -2 mod l is one reduced
class. This is exactly the all-prime worst case that the code already uses
everywhere: `v_lo`, the gap recurrences and the support counts are all-prime,
by the remark after the recurrence in fin:2. Items 2 and 3 are checked in Section 3 below.
Item 4 is the only substantive change (Section 2).

## 2. Switched side: the twin weight, its mass and its Mellin transform

### 2.1 The majorant

A false positive is a triple m = qrs <= N+2 of distinct primes > z, with p = qrs - 2
prime. Put x = qrs/N and eps = 2/N. Its weight in the ordinary sum is

    w(p/N) log p = w(x - eps) * log(N(x - eps)).

For qrs <= N, both x - eps and x lie in [0,1], and |w'| <= 1 on [0,1], so
w(x-eps) <= w(x) + eps. Also log(N(x-eps)) <= L + log x = L(1 + log x / L), and
log x / L <= log x / b because log x <= 0 and L <= b. Hence

    weight <= L * [ g(x) + eps ],   g(x) = x(1-x)(1 + log(x)/b) on (0,1],  g = 0 elsewhere.

g is nonnegative on every actual product, since x >= 1/N >= e^{-b}. It is the
twin replacement for the even-N majorant W_J(x) = x(1-x)(1 - (1/b) sum_{j<=J} x^j/j),
which majorises x(1-x) log(N(1-x))/L. Both use the quadratic symmetry
w(1-x) = w(x). The only difference is whether the logarithm sits at x or at 1-x.

The shift remainders are charged to the endpoint term:

- the eps term gives L * (2/N) * pi(N) <= 2.52, since each prime p gives at most one sorted triple and the coefficients are <= 1;
- products N < qrs <= N+2 are at most 2 integers, of weight <= (2/N) L each.

The total is <= 4, i.e. **24 e^{-a}/v_lo in units X V(z)**.
`spectral.certificate` adds `exp_times(24/v, -a)` to the endpoint.

### 2.2 Principal mass (fin:4, fin:9)

For fixed q, r put U = N/(qr) = e^t. The quantity bounded is
U^{-1} sum_{p<=U} g(p/U), where all primes are included (as upstream). Writing
P_k(U) = sum p^k and Q_k(U) = sum p^k log p:

    U^{-1} sum_p g(p/U) = (1 - t/b) [P_1/U^2 - P_2/U^3] + (1/b) [Q_1/U^2 - Q_2/U^3].

- P_k: upstream `normalized_prime_power`, with bounds M_{k,6} - E_k <= P_k/v^{k+1} <= M_{k,8} + E_k for t >= 8 (fin:9).
- **Q_k, new.** Partial summation from V_0 = e^8 >= 2657 with |theta(u) - u| <= sqrt(u) log^2 u / 25 (the upstream input; implied by Schoenfeld's 1/(8 pi)) gives

      Q_k(v) - v^{k+1}/(k+1) = [Q_k(V_0) - V_0^k theta(V_0) + V_0^{k+1} k/(k+1)]
                               + v^k E(v) - k int_{V_0}^v u^{k-1} E(u) du.

  - The bracket has absolute value <= V_0^k theta(V_0) <= 1.05 V_0^{k+1} < 2 e^{8(k+1)}.
  - The E part is <= (1 + k/(k+1/2)) v^{k+1/2} t^2 / 25.

  Hence |Q_k(e^t)/e^{(k+1)t} - 1/(k+1)| <= (1 + 2k/(2k+1)) t^2 e^{-t/2}/25 + 2 e^{-(k+1)(t-8)}.
  Code: `smoothing.normalized_log_prime_power`.
- **Upper bound** `twin_moment_upper(t, b)`. It inserts the bounds in the right directions, using 1 - t/b >= 0 because t <= log N <= b.
  - It is **decreasing in t**. The first bracket is upstream's decreasing envelope (fin:9, J = 0), which is positive, and 1 - t/b is decreasing and nonnegative. The Q envelope 1/6 + F_1 + F_2 is decreasing for t >= 4.
  - So, as upstream, it is evaluated at the lower endpoint u_low of each (q, r) bin.
- **Prefix subtraction** `twin_prefix_lower(r, u_low, u_high, b)`. It bounds the part s <= R = e^{r_low} from below:

      (1 - t/b) sum_{s<=R}(s/U^2 - s^2/U^3) + (1/b) sum_{s<=R}(s/U^2 - s^2/U^3) log s.

  - Both sums are >= 0, since s <= U.
  - Use 1 - t/b >= 1 - u_high/b.
  - Each sum has the form x0^2 A - x0^3 B with x0 = R/U. It has no interior minimum on x0 > 0, so the minimum over the two endpoints of log U in the bin is taken, as in upstream `beta_prefix_lower`.
- **Size of the change.** To first order the log discount is -(5/36)/(b t) against the main term 1/(6t), i.e. a relative factor 1 - (5/6)/b. Upstream truncates at J = 4 and gets 1 - 0.75/b, so the twin mass is slightly smaller.

`tools/check_moment.py` compares both bounds with exact prime sums at t = 14, 16, 17 and 18, for three prefixes each. All directions hold.

The ramp strips, middle-ramp masses and repeated factors use the plain quadratic
moment (`beta_moment_upper(., ., 0)`) and the pointwise bound 1/4. These remain
valid because g(x) <= x(1-x) <= 1/4. They are unchanged.

### 2.3 Mellin transform (fin:9)

The Mellin transform of g is

    ghat(s) = K_0(s) [1 - R(s)/b],  K_0 = 1/((s+1)(s+2)),  R(s) = 1/(s+1) + 1/(s+2).

On Re s = 1/2, with a_1 = 1/(s+1) and a_2 = 1/(s+2):

- |a_1|^2 = (2/3) Re a_1 and |a_2|^2 = (2/5) Re a_2;
- so |R|^2 <= 2(|a_1|^2 + |a_2|^2) <= (4/3) Re R;
- so |1 - R/b|^2 = 1 - 2 Re R/b + |R|^2/b^2 <= 1 for b >= 2/3.

Hence |ghat(1/2+i tau)| <= |K_0(1/2+i tau)|. All upstream kernel moments (the
Chebyshev majorant P(v) and `beta_kernel_moments`) apply with relative factor
**1**, in place of upstream's 1 - (1 - C/2) sum_j R_j(1/2)/(bj), which is about
1 - 0.62/b. The patch is `twin_log_mellin_bound(b) = 1`, which replaces
`beta_log_mellin_bound` in the remainder normalisation. This makes the twin
remainder about 1.2% larger than the even-N one.

### 2.4 Volume ratio V(z_s)/V(z) (fin:4, fin:10)

The even-N code multiplies the principal term and the conductor bound by
`missing_factor`. This is the correction prod (l-1)/(l-2) over the primes l in
(z, z_s] that divide N, taken at its worst case: the longest run of consecutive
primes whose product is <= e^b. For twin, the shift 2 has no odd prime factor, so
V(z_s)/V(z) is exactly the all-prime ratio that `survival_upper` already
bounds, and W_E = 1. The patch sets `missing_factor = 1`.

This is the main reason the twin net exceeds the even-N net. At L = 50 the
upstream factor is 1.0776. In the sweep, the twin principal term is 0.1711
against even-N 0.1866, and the net is 0.0234 against 0.0080.

### 2.5 The switched sieve on qrs - 2

For odd d and (qrs, d) = 1,

    1_{d | qrs-2} = phi(d)^{-1} sum_{chi mod d} conj(chi)(2) chi(qrs).

When (qrs, d) > 1, the left side is 0 because d is odd, and so is the right side.
This is the even-N identity with conj(chi)(N) replaced by conj(chi)(2).

Every remainder bound in fin:5-fin:7, fin:10, fin:11 and fin:14 takes absolute
values character by character, so the factor |conj(chi)(2)| = 1 drops out:

- (13): Cauchy-Schwarz over characters;
- (14)/(17): the A_{v,u} grouping;
- (19)-(24): primitive mean squares;
- (29): large sieve.

The grouping (14) needs conj(chi)(shift) to be unchanged under extension from
conductor u to c. This holds whenever (shift, c) = 1. For N it needs
c | prod E; for 2 it holds for every odd c.

Code check: no verifier file uses N or a residue. `grep` shows N only in comments
and docstrings. The switched-side code (`spectral.py`, `conductor.py`,
`folded.py`) only handles masses, |A_f|, D(f), C(f) and spacing bounds. So the
bounds are uniform in the residue class by construction.

The endpoint term 6 b z_s^2/(e^{2a} v) (fin:9) is unchanged. Primes p = qrs - 2 <= z_s
have w(p/N) <= p/N, and each gives at most one triple. The triples need only
qrs - 2 >= 1, which always holds.

## 3. Ordinary side: unchanged numbers

The ordinary sieve budget with the twin sequence equals the even-N budget
computed by `ordinary.py`, term by term:

- **Progression estimates (1), (15), (16) and (30).** For any residue class a mod d with (a, d) = 1, orthogonality gives
  |A_d - X/phi(d)| <= phi(d)^{-1} sum_chi |T(chi) - 1_{chi_0} X|.
  So the bound is the character average and is uniform in the class: -2 mod d for twin, N mod d for even N. The twin T(chi) uses (n, 2 P_0) = 1 in place of (n, N P_0) = 1. The chain-removal cost (L/4)(omega(M) + omega(shift) + |P_0|) is smaller, since omega(2) = 1 <= omega(N). So the upstream constant 3L^2 + 30L + 50 remains an upper bound.
- **Local densities and the Rosser recurrences.** The code already uses the all-prime density 1/(l-1), which is exact for twin. The volume v_lo is a lower bound for V(z) = prod_{3<=l<=z} (l-2)/(l-1).
- **Chen inequality (3).**
  - Every m = p+2 is odd and <= N+2.
  - A patch asserts (z+3y)h - b >= 10^{-6}, which gives z y^3 >= e^b (1 + 10^{-6}) > N + 2, so the at-most-three-factors argument holds.
  - The square tail on odd multiples of q^2 with weight w((m-2)/N) is still <= N/(12 q^2) + 1/4, by unimodality.
  - Prime-power chains cost <= L/4 each. The case m = 1 cannot occur.
- **Real x.** Nothing in the analysis uses N being an integer. The only uses are N as a length and e^{-a/2} >= N^{-1/2}.

The term U_N (which is S(2) here) does not occur anywhere in Section 4: every
quantity is in units X V(z) and uses the all-prime v_lo. **S(2) enters only
through v_lo ~ S(2)/log z** in the conversion below. It is not substituted
anywhere in the code.

## 4. From a positive net to the constant c

The certified statement of a cell [a, b] is that, for every x with log x in [a, b],

    W(x) := sum_{p good} coef(p) w(p/x) log p >= net * X * V(z) >= net_lo * (x/6) * Vlo.

Here "good" means p odd prime, with p+2 squarefree, Omega(p+2) <= 2 and no prime factor <= z. Also:

- coef(p) is in [0, 1], since (3) gives 1 - (1/2)#{q | m, z < q <= y};
- w <= 1/4 and log p <= L;
- good p are counted by T(x).

Therefore T(x) >= (2/3) net_lo Vlo x / L, i.e.

    T(x) L^2 / x >= c_cell := (2/3) * net_lo * Vlo * a.

`verify_cells.py` evaluates c_cell exactly as a rational number. Vlo * L is
roughly S(2)/theta_z, about 7.9, so c = 0.0044 needs net of about 8.3e-4. A
merely positive net is **not** enough. Several even-N cells have net 1.2e-5 to 5e-4
around L = 59-62, which would give c of only 6e-5 to 3e-3. The adaptive cover
therefore accepts a cell only if net_lo > 0 **and** c_cell >= 0.0044.

## 5. Cell selection

- `tools/driver.py` runs `spectral.certificate` for one cell inside one process. The parameters depend on the left endpoint a:
  - for a < 106, the upstream `commands.txt` arguments of the run that contains a;
  - from a >= 68.5, the same arguments with theta extended upward by .40-.45. The upstream best level sat at the top of its grid there, because the twin principal term is smaller.
  - for a >= 106, our own quadratic set: z .094, y .339, theta .40-.48, double-smooth, fold 19. Upstream uses the linear weight there; the twin quadratic net at L = 130 and 158 is about 0.018-0.023.
- Any admissible parameter choice is valid on any cell. The asserts check admissibility.
- The greedy walk starts at width 1/8. It halves on failure, down to 1/1024, and doubles after 3 consecutive accepts, up to 4.
- Endpoints are dyadic rationals. Workers meet at shared rational endpoints.

## 6. What is rigorous and what is assumed

Rigorous, conditional on the items under "Assumed":

- all numbers come from the upstream outward-rounded integer arithmetic on the 10^-28 grid, with Decimal enclosures of exp and log;
- the new functions use the same `Interval` class and directed rounding;
- contiguity and positivity are checked with exact rationals.

Assumed:

1. GRH for Dirichlet L-functions, including RH.
2. The correctness of the upstream analytic notes and code for even N. This is shared with the Our-Proof certificate. Their internal review replayed it; an independent re-implementation covered [189, 4600] fully, and the quadratic range only partly.
3. The explicit inputs cited there:
   - Grenié-Molteni (GM), for (1), (15), (16) and (30);
   - Lee-Nosal, for the theta, Mertens and P_k bounds; we use the same theta bound for Q_k;
   - Montgomery-Vaughan, for the large sieve and Brun-Titchmarsh.
4. Our reduction (Sections 1-3) that each upstream bound depends on N only through the shift data. This was checked against the notes and by grepping the code. It is not a formal proof, and the analytic notes were not re-derived line by line.

Not adapted: the triangular (linear) weight path (fin:1-fin:8 with delta and W_*).
`spectral.py` refuses it in twin mode. The twin linear weight is not
symmetric: (1 - x) puts more mass where 1/log is larger. A rough estimate is +1/t
relative to the principal term, which is about the size of the even-N linear margin.

## 7. Provenance of `cells.jsonl`

- Cells in [47.4375, 68.5] come from greedy workers A and B (`logs/gA.out`, `logs/gB.out`).
  These were run before the theta extension. That extension only changes a >= 68.5, so the parameters are those of the current driver.
- Worker B also produced cells above 68.5. Those were discarded.
- [68.5, 86], [86, 106] and [106, 158] come from workers D, E and F, with the current driver.
- Rejected trial cells are in `logs/rejected_*.jsonl`.
- One cell, [59.125, 59.375], was rerun through the patched `spectral.py --cover` command line. It reproduces the driver's net_lo to the last printed digit (0.001044587).
- `tools/driver.py` reads the upstream `commands.txt` at `/home/user/ourproof/section-4/commands.txt`.
