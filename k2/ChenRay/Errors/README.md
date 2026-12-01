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

## Final statements (namespace `ChenRay.Errors`)

Files: `Generic` (expansion facts), `Sieve` (generic item lists: `ItemHyp`, `CostHyp`,
`ord_lower_gen`, `ord_upper_gen`, `ord_upper_sum_gen`), `RealItems` (`itemHyp_real`,
`scale_real`, `costHyp_real`), `Ordinary` (segment form below).

Notation: `X = modeVolumeX .linear N = N/2`, `V_N = sieveVolume N Zs`,
`E(ℓ) = errC N ℓ = √N (max (3127/500) ((43/80) ℓ) + log N / 800)`,
`Mom ε = M ε K ((realPItems z Z js).map (scale (uw 0)))` (σ = 0 count moment, the left side of the
segment's `S..s0.real_mom_bound`), `Tab ε = (segItems (endpoint (gOf (primesDesc z))) Z
(primesDesc z).length js).foldr Step 0 ε K.toNat`.

`SegHyp z Z js zl t K R`: `e^20 ≤ z ≤ e^54`, `0 < Z`, `Z + 2 ≤ 3001`, `log z ≤ zl`,
`SmallJs js` (second components = odd primes `≤ 3000`, nodup), `List.IsChain (·.1 ≤ ·.1) js`,
`t ≤ endpoint … (primesDesc z).length` (from `t0_ge_chk`), `∀ jp ∈ js, (jp.1 - 1 : ℕ) ≤ t Z`,
`Z + 1 ≤ K`, `a K + smallSlack a js ≤ R` with `a = zl / (Z (1 - 1/2000))`,
`smallSlack a js = Σ_{(j,p) ∈ js} max 0 (log p - a j)`.

Common premises: `hGRH : UpstreamGRHPremise`, `hL : LabelPremise`, `Even N`,
`hZs : ∀ r : ℕ, (r : ℝ) ≤ Zs ↔ (r : ℝ) < z` (`Zs_ceil`: `Zs = ⌈z⌉₊ - 1` works),
`4283/100 ≤ log N`.

1. `ord_lower_real` (`R ≤ log N`, `Tab false ≤ Tm`):
   `X · V_N · (1 - Tm) - E(R) · Mom false ≤ sievedVonMangoldt .linear N Zs`.
2. `ord_upper_real` (`q` prime, `q ∤ N`, `Zs < q`, `log q ≤ lq`, `lq + R ≤ log N`, `Tab true ≤ Tp`):
   `sievedVonMangoldtDvd .linear N Zs q ≤ X/φ(q) · V_N · (1 + Tp) + E(lq + R) · Mom true`.
3. `ord_upper_sum_real`: for a finite set `Q` of such `q` with a common `lq`,
   `Σ_Q sievedVonMangoldtDvd ≤ (Σ_Q 1/φ q) · X · V_N · (1 + Tp) + |Q| · E(lq + R) · Mom true`.
4. `seg_tab_bound` (same hypotheses as `seg_mass_bound`): `Tab ε k ≤ slot/2^s` for `k < n`.

## The segment bound (`Segment`, `SegmentBound`, `SegmentFinal`)

`Bins`: `exp_lin_anti` (`e^{-rL}(c+sL)` nonincreasing for `L ≥ L1` when `0 ≤ c+sL1`,
`s ≤ r(c+sL1)`), `Sbin j L` (the GRH bound of `Σ 1/p` over `jL/1512 ≤ log p < (j+1)L/1512`,
from `sumInvPrimesIcc_le_th_real`), `Sbin_anti`, `bin_recip_le` (`Σ_B 1/(q-1) ≤
e^{a1}/(e^{a1}-1) Sbin j L1`, `a1 = j L1/1512 ≥ 8`), `bin_card_le` (`|B| ≤ e^{(j+1)L/1512} Sbin j L1`).
`Volume`: `sieveVolume_ge` (`t0 · vs ≤ V_N`).

`ord_segment_bound hGRH hL hP S (hS : S.Valid) heven (hN1 : L1 ≤ log N) (hN2 : log N ≤ Λ L1)
(hY : Y < exp (Yc log N / 1512))`:

  `X · V_N · (lowerMain - halfMain - sqT - endT - errOrd) ≤ ordinaryScore .linear N (S.Zs N) Y`

with `S.Zs N = ⌈exp (Z log N / 4536)⌉₊ - 1` and all terms explicit in the segment data
(`Segment.lean`). The q-bins are indexed by `idx (log N) q = ⌊1512 log q / log N⌋₊`;
`S.Valid` lists every obligation of the certificate.

## The ordinary certificate (`OrdCertValid`, `OrdCertNet`, `Ray/OrdCert/OC<NN>`)

`OSegQ` is rational segment data, `toSeg : OrdSeg`. `valid_of_chk` proves `toSeg.Valid` from
`basicChk aLo E` (arithmetic; small-prime slack via `E ≤ exp aLo`, `p ≤ E^j`), `List.IsChain` on
`js`, `js.map Prod.snd = oddP3000` (`SmallPrimesChk`, trial division), `t0Chk`, the segment's
`seg_tab_bound` with `tabChk`, and its `real_mom_bound` with `exp α ≤ rr` and `momChk`
(`rr^K · slot / 2^40 ≤ Mp`). `net_of_chk` proves `ordLo ≤ lowerMain - halfMain - sqT - endT - errOrd`
from `netChk pw ub ordLo` (`u = exp(-L1/3024) ≤ ub`, `u^m ≤ pw[m]`, every exponential a power of
`u`, `log((j+1)/j) ≤ 1/j - 1/(2j²) + 1/(3j³)` checked through `exp`), the bins walked with cursors.
`ordinary_of_cert`: `X · V_N · ordLo ≤ ordinaryScore .linear N Zs Y`.

The cost order of the real items: `CostAnti` only asks a later cost `c' ≤ 2c + 1` (enough for the
Rosser condition `3c < k`); the small primes need `j - 1 ≤ 2 t0 Z` and `j ≤ Z + 1` (`Valid.js_le`,
`js_Z`), since the last labels can be cheaper than the largest small primes.

`scripts/gen_ordcert.py NN --data <k2 with the segment data>` writes `Ray/OrdCert/OC<NN>.lean`.
