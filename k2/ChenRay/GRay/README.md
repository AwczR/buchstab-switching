# ChenRay/GRay: the G ray (all even N with log N ≥ 350)

One certificate evaluated at `L1 = 350` covers every `L ≥ 350` (design doc §8, §8b, §8n).
This directory holds the parts of the G ray that do not depend on the ordinary/switched
assembly (`Errors/`, `Switched/`), and the certificate data.

## Files and public statements

| File | Statement |
|---|---|
| `Decay.lean` | `decay_le_one`: `0 ≤ k ≤ a`, `1 ≤ λ` ⇒ `exp (-a (λ-1)) · λ^k ≤ 1`; `term_le`, `sum_terms_le`: a sum of terms `E_j · g_j(λ)` with `0 ≤ g_j(λ) ≤ exp(-a_j(λ-1)) λ^{k_j}`, `k_j ≤ a_j`, is at most `Σ E_j` |
| `LabelMass.lean` | `MassPair δ ε Fu fl` (the inequalities the bound pair needs); `Good Z δ η et E L` (label lists: `nil`, `cons` of a floor-cost window, `skip` for deleted primes `p ∣ N`); `mass_bound`: `Good … et E L` ⇒ `W(true,k) ≤ V (Fu(k/(Z et)) + E)` for `k > 0` and `V (fl(k/(Z et)) − E) ≤ W(false,k)` for `k/(Z et) > 2 − δ`; `good_err`: `E = η((e'/eb)² − 1)` satisfies the `cons` error condition |
| `MassPair.lean` | `ClassicalBounds F f` (`F ≥ 1` on `[3,∞)`, `f ≤ 1` on `[2,∞)`); `massPair_classical`: `LinearSieveFns A F f`, `ClassicalBounds`, `3 ≤ A`, `0 < δ ≤ 1/2` ⇒ `MassPair δ (A/(1−δ)·δ/(2−δ)) (Fcl A F) (fcl A δ f)`; `mass_bound_classical`: the same with `F`, `f` for `s ≥ 1`, `s ≥ 2` |
| `LabelList.lean` | `labs Z e i m` (labels `e 0 > e 1 > …`, floor cells), `labsN Z e del i m` (indices in `del` skipped), `labs_good`, `labsN_good`, `V_labs`; `labs_mass` / `labsN_mass`: with `s = k/(Z e 0)`, `1 ≤ Z e n δ`, error `ε((e 0/e n)² − 1)`, `W⁺ ≤ V (F s + err)` (`s ≥ 1`), `V (f s − err) ≤ W⁻` (`s ≥ 2`) |
| `Scale.lean` | discrete G scale covariance on support moments `M`: `tilt_le` (weights `w e^{γc}`, costs sorted, ⇒ `M⁺ ≤ e^{γ max(k−1,0)} M⁺`, `M⁻ ≤ e^{γ max(k−1,cm)} M⁻`), `M_append_le`, `M_le_exp` (`M(T) ≤ exp(Σ_T g)`), `G_scale` (tilted list plus unconstrained tail), `sum_g_labs_le` (`Σ g ≤ log(e i/e(i+m))`, so the tail factor is `λ^{e^{βc0}}`) |
| `Data/gray350.json` | the certificate record (exact rationals, written by `../scripts/gen_gray.py`) |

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
`> 2 − 1/(Z e')`, which is why `fl` is extended to `(2 − δ, 2)` (where `fl ≥ −ε`); the loss is carried as an additive error `E` with `(2 − r)E' + (1 − r)η ≤ rE`, `r = e'/et`.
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

`scripts/gen_gray.py` runs `ray_check.certify` with the Lean `Data200` tables
(`gen_fftab.py 200 1050 40 0.5767 0.5777`), switching window `η = 1/128`, and rounds every
number outward to a multiple of `2^-40`. At `θ = 0.46`, `y = e^{0.31 L}`, lower level `0.48 L`,
`z = e^{0.096 L}`: main terms lower `0.99639`, half `0.72033`, switched `0.26740`
(sq `2.1e-11`); 98 error terms (1 lower error, the summed qbin error, 96 remainder terms)
totalling `0.006603`; **net `+0.0020475`**. Every term has `a ≥ k` (least margin `1.042`), so
by `sum_terms_le` each term at `L ≥ 350` is at most its value at `350`, and the main terms do
not decrease: the record covers all `L ≥ 350`. The largest terms are qbin `5.736e-3`
(`a = 5.140`, `k = 4.098`), remainder f1 s0.5 T1M `1.117e-4` (`a = 15.41`, `k = 4.448`) and
lower error `3.909e-5` (`a = 6.916`, `k = 4.098`).

## Open items

- Realisation: map the odd primes `< z` (with `p ∣ N` deleted) and their probability parts
  (cr-ordinary's `PItems`) onto `labsN`, i.e. choose `e i` from the prime endpoints and
  bound the floor-cell error.
- Moments: real moments → tilted bins → the G DP at `L1` (cost coarsening `c ↦ ⌊c/R⌋`,
  capacity monotonicity); not done.
- The `log d` support bound for labels.
- A Lean checker for `Data/gray350.json` (rational arithmetic in the kernel).
- The prime-bin (Lee–Nosal) premises for all `z`.
- `ClassicalBounds F f` is an explicit premise (see above).
