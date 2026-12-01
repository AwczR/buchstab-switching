# L5 `Switched/`: the switched side of a ray segment

## Target

For a segment `[L1, Λ L1]` (data `zl, yl, zsl, ks`) and even `N` with `L1 ≤ log N ≤ Λ L1`:

```
theorem switched_segment_bound (hGRH : CitedPremises.UpstreamGRHPremise) (data hypotheses) :
  switchedTripleSum .linear N Z Y ≤ (mainSw + remSw + endSw) * (modeVolumeX .linear N * sieveVolume N Z)
```

`Z = e^{log z}` and `Y = e^{log y}` are the segment's ordinary-side parameters. The bound feeds `chen_pointwise_weighted_ineq`
(`FiniteSlabs/OrdinaryBudget.lean:747`). The numerical model is `ray_check.py` (`# ---- switched`) and
`indep/switched.py`. The constants are the following.
* `endSw = (2 b / v) e^{zsl - a}` (`a = L1`, `b = Λ L1`, `v ≤ V_N(z)`): the endpoint `N - qrs ≤ z_s`.
* `mainSw = mass_tot · RV · corr · (1 + T_s)`: here `T_s` is the switched sieve's DP gap at level `ks`, `RV ≥ V_N(z_s)/V_N(z)`,
  and `mass_tot` is the principal triple mass (families with coefficients 1/4, 1/2, 1/6, majorant `W_*`).
* `remSw = Σ_fam coef · Σ_{σ∈{0,½,1}} pre · (T0 · C_σ + T1 · C_σ · INFL)`. `C_σ` is the switched moment `Σ|λ_d| d^{-σ}`,
  `INFL = (ks h + 0.51)·1.0005` bounds `log d` on the support, and `T0`, `T1` come from `mellin_J` and `best_zero_sum`.

## Chain (one file each)

| Step | Statement | Status |
|---|---|---|
| S1 `DivSieve` | the expanded Rosser weight of a `PItem` list is a k2 `FinDivSieve N` (`toSieve`): upper sieve property, primes, squarefree support; `Σ|wt d| d^{-k/2} ≤ M true k (L.map (scale (uw k)))`; `mainNotDvd q = W true k (L.map (scale (gq q)))`, `main = W true k (L.map (scale g1))`; `M_sublist` | done |
| S2 `Cover` | `switched_le_sieveSum`: `switchedTripleSum ≤ endSw·XV + sieveTripleSum N Z Y S` for any `UpperFor N z_s S`; `toSieve_upperFor` | done |
| S3 `Split` | `weighted_split` (exact, any triple set and weight `φ`), `sieveTripleSum_le_split`: for majorants `φ₁ ≥ w` on one-medium triples and `φ₀ ≥ w` on zero-medium triples, `sieveTripleSum ≤ ½(Σ φ₁·mainNotDvd q + ‖npSum φ₁‖) + (Σ φ₀·mainNotDvd q + ‖npSum φ₀‖)` | done |
| S4 `Principal` (choose `φ = W_*` family majorants) | `principal ≤ mass_tot · V_N(z_s)·(q-1)/(q-2) factors · (1+T_s)` from `toSieve_mainNotDvd` and the mass data; the mass `mass_tot` needs prime-sum bounds (`Pup`, harmonic tables; k2 `SwTripleMassSound*` / `CoarseSwitchedPrincipal` cover other ranges) | open |
| S5 `Remainder` | Mellin separation (`MellinSpectral.trilinear_mellin_factorization_crit`), `mixed_char_l2_bound` for the `q`, `r` sums, GRH trapezoid explicit formula (`norm_trapezoidPsiSum_le_of_grh`) for the `s` sum, times the moments of S1 | open |
| S6 `Segment` | assembly with the data hypotheses | open |

## Data the switched side needs (main thread)

The switched sieve is not the ordinary sieve. It uses `h = L1/1512`, `ks = ⌊1512 θ⌋`, `Zs = (ks-1)/3`,
`log z_s = Zs h ≈ 0.146 L1`, at level `ks h`. It needs its own packed data:
* **D1 mass**: `mass_bound_z` at `zf_s = (Zs + ½)/1512` (`Z_s = 3 Zs` cells), at level `ks`.
* **D2 moments**: `real_mom_bound` for `σ = 0, ½, 1` with the same `z_s`.
* **D3 range**: `LabelPremise`, `T0Premise` and `real_mom_le` up to `z ≤ e^54` (`log z_s` reaches 52.3).
* **D4 deletion**: the sieve must avoid the primes `p ∣ N` (`FinDivSieve` needs `(d, N) = 1`), and the main term removes `q`
  (`gq q`). The mass hypothesis is therefore needed for `W true k (L'.map (scale g))` with `L'` a sublist of the real items,
  or equivalently with densities lowered to `0`. The moments need nothing new (`M_sublist`). For the mass, a
  deletion-monotone version of `seg_mass_bound` is needed: zeroed items are identity steps, dominated by the packed step.
* **D5 support**: `log d ≤ INFL` on `{d : wt d ≠ 0}` (PLAN L3b "support log bound"). This is needed for the `T1·M` terms
  (k2's log-weighted moments).
