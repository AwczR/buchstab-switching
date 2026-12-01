# ChenRay/GRay: the G ray (all even N with log N ≥ 350)

One certificate evaluated at `L1 = 350` covers every `L ≥ 350` (design doc §8, §8b, §8n).
This directory holds the parts of the G ray that do not depend on the ordinary/switched
assembly (`Errors/`, `Switched/`), and the certificate data.

## Files and public statements

| File | Statement |
|---|---|
| `Decay.lean` | `decay_le_one`: `0 ≤ k ≤ a`, `1 ≤ λ` ⇒ `exp (-a (λ-1)) · λ^k ≤ 1`; `term_le`: a term `E · g(λ)` with `0 ≤ g(λ) ≤ exp(-a(λ-1)) λ^k` is at most `E` |
| `MassPair.lean` | `MassPair δ ε Fu fl`: the inequalities a pair of bound functions must satisfy for the label induction (below); `massPair_classical`: the classical `F`, `f` (`LinearSieveFns A F f`, `3 ≤ A`, plus the classical facts `F ≥ 1` on `[3,∞)`, `f ≤ 1` on `[2,∞)`) give a `MassPair` with `Fu = F`, `fl = f` on `s ≥ 3`, `s ≥ 2` and `ε = A δ` |
| `LabelMass.lean` | `mass_bound`: for random-label Rosser weights with floor costs on a grid `Z` (`Good Z δ et L`: each label window `(e', e]` is cut into segments `[lo, hi]` with cost `c ≤ Z lo`, `c > Z e' - 1`, probability mass `e'(1/lo - 1/hi)`, and `Z e' δ ≥ 1`), `W(true,k) ≤ V · Fu(k/(Z et))` for `k > 0` and `V · fl(k/(Z et)) ≤ W(false,k)` for `k/(Z et) > 2 - δ` |
| `Scale.lean` | discrete G scale covariance on support moments `M` (`Support/Moments`): capacity monotonicity, cost coarsening `c ↦ ⌊c/R⌋`, weight growth `w' ≤ w·e^{γ(c+1)}` ⇒ `M' ≤ e^{γ(k + r)} M`, tail `M(L ++ T) ≤ M(L) · exp(Σ_T w)`, and the tail integral `∫_{c0/λ}^{c0} e^{βu} du/u ≤ e^{βc0} log λ` |
| `../scripts/gen_gray.py` | the G-ray certificate record (exact rationals): every term's value at `L1`, its rate `a` and exponent `k` |

## The mass induction (LabelMass)

Labels are normalised by `log x` (`x` the sifting limit). Item `i` (primes in decreasing order)
has window `(e_{i+1}, e_i]`, `e_{i+1} = e_i (1 - g_i)`, and the Shen–Li density `e_{i+1}/(g t²)`.
Its parts are the floor-cost cells of the window. Reading the items from the largest prime,

  `W⁺_i(k) = W⁺_{i+1}(k) − Σ_c m_c [3c < k] W⁻_{i+1}(k − c)`,
  `W⁻_i(k) = W⁻_{i+1}(k) − Σ_c m_c W⁺_{i+1}(k − c)`,

and with `a = k/(Z e_i)`, `b = k/(Z e_{i+1})` the claims `W⁺_i ≤ V_i Fu(a)`, `W⁻_i ≥ V_i fl(a)`
reduce, cell by cell (`v ↦ s/t` sends the cell to `[s/hi, s/lo]`, the masses telescope), to

  `ψ(B) − ψ(A) ≤ (B − A) fl(B − 1)` (`B > 3`),  `ψ(B) ≤ ψ(A)` (`B ≤ 3`),  `φ(B) − φ(A) ≥ (B − A) Fu(B − 1)`,

with `ψ(v) = v Fu(v)`, `φ(v) = v fl(v)`, plus `Fu ≥ 1 ≥ fl` (empty list) and monotonicity.
For the classical pair these are the delay equations `(sF)' = f(s−1)`, `(sf)' = F(s−1)`.
Floor costs make the test pass slightly more often; those extra cells read `W⁻` at an argument
`> 2 − 1/(Z e')`, which is why `fl` is extended to `(2 − δ, 2)` and `Fu` gets slope `−ε` on `(0, 3]`.
No integration over labels is needed: only the cell masses `e'(1/lo − 1/hi)`.

**Why the classical `F ≥ 1 ≥ f` is a premise.** The induction reaches arguments up to
`s / V(z) ≈ 7 log z`, so the bound pair must satisfy the inequalities for *all* arguments, with
`Fu ≥ 1 ≥ fl` at infinity. That system is critical: `S = P + Q` (`P = Fu − 1`, `Q = 1 − fl`)
satisfies `(vS)' ≤ −S(v−1)` and must stay `≥ |P − Q|` while `P − Q` follows the unstable equation
`(vD)' = D(v−1)`. Explicit tables (any rounding) drift: with step 1/200 the crosswise
recurrence gives `1 − fl < 0` from `v ≈ 5.2` on (`/tmp/claude-0/gray/cross.py`). Only the exact
pair with `A = 2e^γ` works, and `F ≥ 1 ≥ f` for it is the classical theorem (Iwaniec; it uses
`A = 2e^γ` through `F, f → 1`). We keep it as the explicit hypothesis `ClassicalBounds F f`.

## Certificate (L1 = 350)

`θ = 0.46`, `z = e^{0.096 L}`, `y = e^{0.31 L}`, lower level `0.48 L`, switching window
`1/128`, `F`, `f` from the step-1/200 tables: net `+0.00304` (`ray_check.certify`), 98 error
terms, all with `a ≥ k` (minimum margin `1.04`).
