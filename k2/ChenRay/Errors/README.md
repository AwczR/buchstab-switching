# L4 `Errors/`: the ordinary side with random-label Rosser weights

Goal: lower bounds for `sievedVonMangoldt .linear N Zs` and upper bounds for
`sievedVonMangoldtDvd .linear N Zs q` (k2, `FiniteSlabs/OrdinaryBudget.lean`) when the sieve
weight is the ChenRay random-label Rosser weight on the items `L = realPItems z Z js`. These
replace k2's `rosser_lower_sieve_bound` / `rosser_upper_sieve_bound` in the final assembly.

## Primes dividing `N`

k2 sieves only by primes `r ∤ N` (`sievedVonMangoldt`, `sieveVolume N Zs`). We do the same:
the sieve weight is built on the sublist `LN = L.filter (¬ p ∣ N)`.

* Expansion. On `LN` every chosen modulus `d` is coprime to `N`, so `1/φ(q d) = (1/φ q) Π 1/(p-1)`
  and the AP remainder `progressionRem N (q d)` is in the range of the GRH bound.
* Masses. `LN.map (scale g)` is a sublist of `L.map (scale g)` (`g p = 1/(p-1)`). Adding an item
  only increases the exact DP tables (`Step x T ≥ T` for `T ≥ 0`), so the tables of the deleted
  list are at most the tables of the full list, which the packed DP bounds (`seg_tab_bound`, the
  table form of `seg_mass_bound`). `V(LN.map (scale g)) = sieveVolume N Zs`.
* Moments. Every configuration of `LN` is a configuration of `L`, so the count moment of `LN`
  is at most that of `L` (`Ea_sublist_le`); the moment data of `L` are used unchanged.
* `2 ∣ N` always, so the prime `2` is never sieved; the items use exactly the odd primes `< z`
  (`js` = odd primes `≤ 3000`, labels `3000 < p < z`). The k2 level is any real `Zs` with
  `r ≤ Zs ↔ r < z` on naturals (e.g. `Zs = ⌈z⌉₊ - 1`).

## Support bound

Costs are nonincreasing along `L` and at most `K` (the capacity). Then every configuration
reached by the expansion with capacity `K` has total cost `≤ K` (both signs). With
`log p ≤ a c + b(p)` per item and part (`a = zl / (Z (1-η))`, `b = 0` on labels by
`LabelPremise`, `b ≥ 0` on small primes) the modulus satisfies
`log d ≤ a K + Σ b =: R`. Hence on every reached configuration
`|progressionRem N (q d)| ≤ √N (max(3127/500, (43/80)(log q + R)) + log N/800)`.

## Final statements (`Errors/Ordinary.lean`)

With `L = realPItems z Z js`, `G := (L.map (scale g)).foldr Step 0` (exact tables),
`Mom ε K := M ε K (L.map (scale (uw 0)))` (the σ = 0 count moment, `real_mom_bound` shape),
`E(ℓ) := √N (max (3127/500) ((43/80) ℓ) + log N / 800)`:

1. `ord_lower`: `X · V_N · (1 - G false K) - E(R) · Mom false K ≤ sievedVonMangoldt .linear N Zs`.
2. `ord_upper`: for a prime `q ∤ N`, `Zs < q`, `log q ≤ lq`:
   `sievedVonMangoldtDvd .linear N Zs q ≤ X/φ(q) · V_N · (1 + G true K) + E(lq + R) · Mom true K`,
   and the sum over a finite set of such `q` (`ord_upper_sum`).
3. `seg_tab_bound`: `G ε K ≤ slot/2^s` from the packed run (same hypotheses as `seg_mass_bound`).

`X = modeVolumeX .linear N = N/2`, `V_N = sieveVolume N Zs`. GRH enters as
`CitedPremises.UpstreamGRHPremise`; the numerical side conditions are `4283/100 ≤ log N`,
`lq + R ≤ log N`.
