# L5 `Switched/`: the switched side of a ray segment

## Target

For a segment `[L1, Λ L1]` (data `zl, yl, zsl, ks`) and even `N` with `L1 ≤ log N ≤ Λ L1`:

```
theorem switched_segment_bound … :
  switchedTripleSum .linear N Z Y ≤
    ((2b/v) e^{log z_s - a} + (1+T)·(Z-1)/(Z-2)·RV·massTot + (2a e^{-a/2}/v)·Σ_w E_w/facDen_w)
      · (modeVolumeX .linear N · sieveVolume N Z)
```
(`Segment.lean`; `E_w = winE …` from `win_np_toSieve`). GRH enters only through the explicit premises below.

`Z = e^{log z}` and `Y = e^{log y}` are the segment's ordinary-side parameters. The bound feeds `chen_pointwise_weighted_ineq`
(`FiniteSlabs/OrdinaryBudget.lean:747`). The numerical model is `ray_check.py` (`# ---- switched`) and
`indep/switched.py`. The constants are the following.
* `endSw = (2 b / v) e^{zsl - a}` (`a = L1`, `b = Λ L1`, `v ≤ V_N(z)`): the endpoint `N - qrs ≤ z_s`.
* `mainSw = mass_tot · RV · corr · (1 + T_s)`: here `T_s` is the switched sieve's DP gap at level `ks`, `RV ≥ V_N(z_s)/V_N(z)`,
  and `mass_tot` is the principal triple mass (families with coefficients 1/4, 1/2, 1/6, majorant `W_*`).
* `remSw = Σ_fam coef · Σ_{σ∈{0,½,1}} pre · (T0 · C_σ + T1 · C_σ · INFL)`. `C_σ` is the switched moment `Σ|λ_d| d^{-σ}`,
  `INFL = (ks h + 0.51)·1.0005` bounds `log d` on the support, and `T0`, `T1` come from `mellin_J` and `best_zero_sum`.

## Chain

**Kernel:** k2's kernel is used (`logSmoothLinearKernelC (1/1000)`, `s`-ramps of width `1/100`).
`kernel_check.md` gives the per-segment nets; all 34 stay positive, and the smallest is `3.06e-5`.

| File | Statement | Status |
|---|---|---|
| `DivSieve` | **S1.** `toSieve`: the expanded Rosser weight as a k2 `FinDivSieve N`, with moments `toSieve_mom*`, `toSieve_mainNotDvd` (`W true k (L.map (scale (gq q)))`) and `M_sublist`. | done |
| `Cover`, `Split` | **S2/S3, first form** (over the exact triple sets): `switched_le_sieveSum`, `weighted_split`. These are superseded for the Mellin route by `Windows`, and kept. | done |
| `Principal` | **S4a.** `Vdel_eq` (`Vdel L q = Vall L · cq L q`), `cq_le`, `Vall_eq_sieveVolume`, `principal_le`. The hypothesis `DelMass L k T` is the **deletion-monotone mass shape (D4)**: `∀ q prime, W true k (L.map (scale (gq q))) ≤ Vdel L q · (1+T)`. D4 is owned by the ordinary-side agent (`feat/chenray-l4-ordinary`, `Errors/README.md`). | done |
| `Windows` | **S2'.** `switched_le_windows`: `switchedTripleSum ≤ endSw·XV + log N · coarseWindowTotalWeight`, for any window list with `WinCover`. This is k2's cover proof with real `a, b, v, z_s`. | done |
| `WinCover` | **S2'.** `famWindows pairs yU bU` (k2's families with free `q`-pieces) and `famWindows_cover`: `WinCover` holds when `log N + 10⁻⁵ ≤ bU/10⁵` and the pieces cover `(log z, min(log y, log B - 2 log y)]`. `chain_hpairs` handles consecutive pieces. | done |
| `WinMain` | **S3'/S4b.** `winTotal_le` (orthogonality split), `winPrincipal_le`: `principal ≤ (1+T) Vall (Z-1)/(Z-2) · coarseWindowMass`, and `logMom_le` (D5). | done |
| `WinL2` | **S5a.** `win_char_l2`: k2's character `L²` window bound from a hypothesis `Σ 1/p ≤ H` (no `log p ≥ 60`). | done |
| `WinRem` | **S5b.** `win_np_bound`: k2's `window_nonprincipal_bound` with the `q`/`r` `L²` inputs and the `s`-envelope `hEnv` as hypotheses. | done |
| `WinNP` | **S5c.** `win_np_toSieve`: `‖np_w‖ ≤ √N · winE HQ e^{qHi} HR e^{rHi} cE sE fE M0 MH M1 INFL`. | done |
| `Segment` | **S6.** `switched_segment_bound`, for any windows. | done |
| `SegmentFam` | **S6.** `switched_segment_fam`, with `famWindows` and `win_np_toSieve` filled in. Its remaining hypotheses are the premises listed below. | done |
| `SegmentGRH` | `switched_segment_grh`: `RV`, `HQ`/`HR` and `hEnv` discharged under GRH. | done |
| `MassCell`, `MassWin`, `MassS` | `mass_le`: `hmass` with `massTot = massL` (cells × `winH` × `cellG`), from `PSumUp`/`PSumLow` (`Premises`). | done |
| `MassEnv`, `FixPt`, `MassCert` | `cellG_env` (interval envelope `gEnv` over `L ∈ [L0, L1]`), its fixed-point bound `gN` (`gN_sound`), harmonic table `hN` (`hN_sound`). | done |
| `MassSpec`, `MassBound`, `Kron` | `WSpec`/`WinRel`; `spec_mass_le`, `coarseWindowMass_le_spec` (Kronecker `tri`, divide-and-conquer `packD`/`dotD`). | done |
| `MassSeg`, `MassCheck` | Scale-covariant windows `segWins y es L` (edges `⌈γ L 10⁵⌉`), `segRel`, `segSide`/`SumOK` (`segCheck`, `sumOK_of_vals`), `winCheck`, **`seg_mass_le`**: `log N · coarseWindowMass ≤ (MN/F³) · N/2` for all `log N ∈ [L0/F, L1/F]`. | done |
| `SegMass/S00`–`S44` | Kernel-checked (`decide +kernel`) certificates for the 45 segments 200 – 4260.06 (generator `SegMass/gen_segmass.py`, numerics in `kernel_check.md`). | done |
| `SegmentScaled` | **`switched_segment_scaled`**: `switched_segment_grh` with the per-`N` windows of a certificate; `hmass`, `hbU`, `hz19`, `hy`, `hzy`, `hpz`, `hpb`, `hpairs` discharged. | done |
| `MassChunk` | `chunkSpecs`/`segChunks`: `K × K`-cell blocks (`K = 1024`), `sumOK_of_chunks`; one declaration per block keeps each kernel run under 6.5 GB. `ordCheck` (the ordinary levels). | done |
| `SegmentCommon` | `switchedTripleSum_anti` (antitone in `Z`), **`switched_segment_common`**: the bound at any real `Zc` with `zU/10⁵ ≤ log Zc ≤ log z_s` and volume `V_N(Zc)`; `zU_le_log_ordZ`, `yU_lt_ord` (from `ordCheck`). | done |
| `RealData` | Item 3 for `LN = delN N (realPItems z Z js)`: `primeList_delN`, `hset_delN`, `hz_delN`, **D4** `delMass_delN` (zero items are identity steps, sublist of the full tables), **D2** `mom_delN`, **D5** `supp_delN` (`Ea_le_const` with `F = [Π S = d]`). | done |
| `SegmentReal`, `SegmentCert` | `SwSeg`/`SwSeg.Valid` (switched data obligations), `swHi`, **`switched_real`** / **`switched_cert`**: `switchedTripleSum N Zc Y_sw ≤ swHi · X · V_N(Zc)` with `Zc = D.toSeg.Zs N`, `v = D.toSeg.v` (the ordinary certificate's), and `Y_sw < exp(Yc log N/1512)`. Arithmetic side conditions in `swNumChk`, `jsChk`. | done |
| `Real/R<NN>` | Per segment: `SegW<NN>` tables (`seg_tab_bound`), `W<NN>s0/sh/s1` moments, `OC<NN>`, `SegMass/S<NN>` → `switched`. Capacity `K` = last moment level. Generator `Real/gen_real_sw.py`. | segments with data |

### Open analytic premises (explicit hypotheses, no axioms)

* **Prime-triple mass** `hmass`: discharged by `seg_mass_le` / `SegMass` (`massTot = MN/F³`), from the premises
  `PSumUp`/`PSumLow` (`Premises.lean`, GRH Schoenfeld-type prime sums for all `t ≥ 60`).
* **Window harmonic sums** `Σ_{q ∈ coarseWinQ} 1/q ≤ HQ` and `Σ_{r ∈ coarseWinR} 1/r ≤ HR`.
  * k2's `sum_inv_primes_Ioc_le_harmonicsHiU` needs `log p ≥ 60`, so it covers the `r`-windows (`log r > log y ≥ 64`) but not the `q`-windows (`log q > log z ≈ 20`).
  * For the `q`-windows, k2's `PrimeGridMidSound` gives unit bins with `u ≥ 19` (Schoenfeld under GRH).
* **`s`-envelope** `hEnv`: the GRH bound for `‖trapezoidPrimeSum‖` over every primitive `ψ ≠ 1`.
  * k2's `computeEnvAlpha1U_sound` proves it only for `log s ≥ 301`.
  * Its proof uses `a ≥ 301` only to absorb `e^{-lo/2}` tails into `1/SCALE`. Ours have `log s ≥ log y - 1/100 ≥ 63.99`, where `e^{-lo/2} ≤ 1.3e-14`, so the same argument should go through with `≥ 61`.
* **Ratio** `Vall L ≤ RV · V_N(z)`. Here `Vall L = V_N(z_s)` by `Vall_eq_sieveVolume`. k2's `sieveVolume_ratio_split` and `missing_factor_analytic_bound` give `RV`.
* **D4** `DelMass` and **D5** `log d ≤ INFL` on the support: closed (`RealData`), as are D2, `hv`, `hset`.

### Item 3: the per-segment combination (done for the segments with data)

`Real/R<NN>.switched` (from `switched_cert`) states, for every even `N` with `log N ∈ [L1, Λ L1]`:

  `switchedTripleSum .linear N Zc Y_sw ≤ swHi · (X · V_N(Zc))`  and  `Y_sw < exp(Yc log N/1512)`,

with `Zc = OC<NN>.D.toSeg.Zs N = ⌈exp(Z log N/4536)⌉₊ - 1`, the ordinary certificate's level. The ordinary side
gives `X · V_N(Zc) · ordLo ≤ ordinaryScore N Zc Y` (`OC<NN>.ordinary`) at the same `Zc`, so the segment's net is
`(ordLo - swHi) · X · V_N(Zc)`.

**The `Z` mismatch is resolved without loss.** `switchedTripleSum` is antitone in `Z` (a larger `Z` sieves more
and leaves fewer medium primes), so the bound proved at `Z' = exp(zU/10⁵)` holds at `Zc ≥ Z'`. The certificates
put the first edge `e0` below `Z/1512` by `2⁻²²` (`ordCheck`: `zU/10⁵ ≤ log Zc`), and the volume level is the
free `lzv = log Zc`. Only `(Z'-1)/(Z'-2)` stays at `Z'` (it is `1 + O(e^{-20})`). `massTot` is unchanged to 6 digits.

The switched sieve: `z = ⌊exp logZs⌋₊ + 1`, `logZs = Z_w L1/4536` (`Z_w = 3 Zs` of `SegW<NN>`), items
`delN N (realPItems z Z_w js)`; `RV = RVexpr (log Zc) logZs b`; `INFL = a K`, `a = zl/(Z_w (1 - 1/2000))`.

Still free in `switched`: the window envelope parameters `rS, ℓS, nbS` (`hbins`, any choice with
`1 ≤ rS + (nbS - 1) ℓS`). The numeric value of `swHi` (`RVexpr`, `winE`, exponentials) is the combination step.

## Data the switched side needs (main thread)

The switched sieve is not the ordinary sieve. It uses `h = L1/1512`, `ks = ⌊1512 θ⌋`, `Zs = (ks-1)/3`,
`log z_s = Zs h ≈ 0.146 L1`, at level `ks h`. It needs its own packed data:
* **D1 mass**: `mass_bound_z` at `zf_s = (Zs + ½)/1512` (`Z_s = 3 Zs` cells), at level `ks`.
* **D2 moments**: `real_mom_bound` for `σ = 0, ½, 1` with the same `z_s`.
* **D3 range**: `LabelPremise`, `T0Premise` and `real_mom_le` hold for all `z ≥ e^20` (no upper cap: above `e^54` by RH/Schoenfeld, see `Labels/PrimeWindows`; `log z_s` reaches 52.3 on 200–357).
* **D4 deletion**: the sieve must avoid the primes `p ∣ N` (`FinDivSieve` needs `(d, N) = 1`), and the main term removes `q`
  (`gq q`). The mass hypothesis is therefore needed for `W true k (L'.map (scale g))` with `L'` a sublist of the real items,
  or equivalently with densities lowered to `0`. The moments need nothing new (`M_sublist`). For the mass, a
  deletion-monotone version of `seg_mass_bound` is needed: zeroed items are identity steps, dominated by the packed step.
* **D5 support**: `log d ≤ INFL` on `{d : wt d ≠ 0}` (PLAN L3b "support log bound"). This is needed for the `T1·M` terms
  (k2's log-weighted moments).

## Build note

`Windows` imports k2's `CoarseSwitchedMass`; `WinRem` and `WinL2` import k2's `CoarseSwitchedRem`, which imports
`CoarseSwitchedPrep`. The `bs-main` build tree had no oleans for these three modules, so they were built from
`bs-main` source into `/tmp/claude-0/cr-sw`. A `lake build` of k2 builds them as usual.
