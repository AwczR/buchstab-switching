# Kernel check: k2's switched kernel on the DP-only chain

**Decision: adopt k2's kernel** (`logSmoothLinearKernelC` with `Δ = 1/1000` and trapezoid `s`-ramps of width
`1/100`, as in `coarseWinS` / `coarseWinWS`). On all 34 segments of `dponly_chain_200_357.jsonl` the net stays
positive. The smallest net is `3.06e-5`, at `L1 = 201.00125`.

## Method

* The scripts were copied to a scratch directory and the project code was not edited. The copy is
  `hyb_rc.py` with `switched.DELTA` and `switched.ETA` read from the environment.
* The runs used `F2=0 NOBASE=1 HK0=4536`, the settings that reproduce the chain's `sw`. The switched model is
  `raynet`'s patched one (`J = 0`, i.e. `log p ≤ log N`), the same majorant as `switched_le_windows`.
* Each segment was run twice:
  * with indep's kernel (`δ = 1/1024`, `η = 1/128`);
  * with k2's kernel (`δ = 1/1000`, `η = 1/100`).
* Both runs use indep's family pieces.
* The new net is `net_jsonl - Δ(main_sw + rem)`, where `Δ` is the change between the two runs.

## Results

The `sw+rem` and `Δ` columns measure only the switched change. The last two columns rerun the whole segment
with the current script. Their ordinary side (`half`, `err`) differs from the code that produced the jsonl, so
some baseline reruns are negative. That difference does not depend on the kernel (the two rerun columns differ
by exactly `Δ`). The certificate layer must evaluate the ordinary side with its own final code.

| L1 | Λ | jsonl net | sw+rem (indep δ=1/1024, η=1/128) | sw+rem (k2 Δ=1/1000, ramp 1/100) | Δ(sw+rem) | net with k2 kernel | baseline rerun net | k2 rerun net |
|---|---|---|---|---|---|---|---|---|
| 200 | 1.0025 | 0.000456 | 0.247856 | 0.247861 | +0.000005 | 0.000451 | 0.000353 | 0.000348 |
| 200.5 | 1.0025 | 0.000543 | 0.247744 | 0.247751 | +0.000007 | 0.000536 | 0.000440 | 0.000432 |
| 201.001 | 1.005 | 0.000034 | 0.248228 | 0.248231 | +0.000003 | 0.000031 | -0.000443 | -0.000446 |
| 202.006 | 1.005 | 0.000578 | 0.248307 | 0.248313 | +0.000006 | 0.000572 | 0.000116 | 0.000110 |
| 203.016 | 1.005 | 0.001133 | 0.248006 | 0.248016 | +0.000011 | 0.001122 | 0.000680 | 0.000669 |
| 204.031 | 1.005 | 0.001698 | 0.248101 | 0.248114 | +0.000013 | 0.001686 | 0.001256 | 0.001243 |
| 205.052 | 1.005002 | 0.002191 | 0.248192 | 0.248207 | +0.000015 | 0.002176 | 0.001754 | 0.001739 |
| 206.077 | 1.01 | 0.000072 | 0.248826 | 0.248835 | +0.000010 | 0.000062 | -0.001069 | -0.001078 |
| 208.138 | 1.010002 | 0.001053 | 0.248571 | 0.248588 | +0.000016 | 0.001037 | -0.000044 | -0.000060 |
| 210.219 | 1.01 | 0.001928 | 0.248358 | 0.248380 | +0.000022 | 0.001906 | 0.000883 | 0.000861 |
| 212.321 | 1.01 | 0.002422 | 0.248199 | 0.248226 | +0.000027 | 0.002395 | 0.001423 | 0.001396 |
| 214.444 | 1.01 | 0.002800 | 0.247805 | 0.247839 | +0.000034 | 0.002766 | 0.001827 | 0.001793 |
| 216.589 | 1.01 | 0.003510 | 0.247396 | 0.247436 | +0.000040 | 0.003470 | 0.002553 | 0.002513 |
| 218.755 | 1.01 | 0.004097 | 0.247055 | 0.247100 | +0.000045 | 0.004052 | 0.003158 | 0.003113 |
| 220.942 | 1.01 | 0.004584 | 0.246766 | 0.246816 | +0.000050 | 0.004535 | 0.003672 | 0.003622 |
| 223.152 | 1.01 | 0.005395 | 0.246442 | 0.246496 | +0.000054 | 0.005342 | 0.004514 | 0.004461 |
| 225.383 | 1.01 | 0.005452 | 0.246290 | 0.246347 | +0.000057 | 0.005395 | 0.004596 | 0.004539 |
| 227.637 | 1.01 | 0.006193 | 0.245998 | 0.246058 | +0.000060 | 0.006133 | 0.005350 | 0.005290 |
| 229.913 | 1.01 | 0.006513 | 0.245812 | 0.245874 | +0.000063 | 0.006451 | 0.005673 | 0.005611 |
| 232.212 | 1.01 | 0.006608 | 0.245693 | 0.245758 | +0.000065 | 0.006544 | 0.005778 | 0.005713 |
| 234.535 | 1.01 | 0.007019 | 0.245519 | 0.245586 | +0.000067 | 0.006952 | 0.006211 | 0.006145 |
| 236.88 | 1.010002 | 0.007111 | 0.245418 | 0.245486 | +0.000068 | 0.007043 | 0.006329 | 0.006261 |
| 239.249 | 1.01 | 0.007797 | 0.245218 | 0.245288 | +0.000070 | 0.007727 | 0.007030 | 0.006961 |
| 241.641 | 1.02 | 0.003630 | 0.245739 | 0.245807 | +0.000069 | 0.003561 | 0.001848 | 0.001779 |
| 246.474 | 1.02 | 0.004379 | 0.245538 | 0.245608 | +0.000071 | 0.004308 | 0.002637 | 0.002566 |
| 251.404 | 1.04 | 0.000560 | 0.243227 | 0.243250 | +0.000023 | 0.000537 | -0.003877 | -0.003900 |
| 261.46 | 1.04 | 0.002511 | 0.242078 | 0.242121 | +0.000043 | 0.002468 | -0.001516 | -0.001559 |
| 271.918 | 1.04 | 0.004041 | 0.241386 | 0.241440 | +0.000054 | 0.003987 | 0.000326 | 0.000272 |
| 282.795 | 1.04 | 0.005565 | 0.240950 | 0.241010 | +0.000060 | 0.005505 | 0.002084 | 0.002024 |
| 294.107 | 1.04 | 0.006807 | 0.240657 | 0.240719 | +0.000063 | 0.006745 | 0.003515 | 0.003452 |
| 305.871 | 1.04 | 0.007695 | 0.240544 | 0.240607 | +0.000064 | 0.007632 | 0.004565 | 0.004502 |
| 318.106 | 1.04 | 0.008985 | 0.240446 | 0.240509 | +0.000063 | 0.008922 | 0.006000 | 0.005937 |
| 330.83 | 1.04 | 0.009374 | 0.240499 | 0.240561 | +0.000062 | 0.009312 | 0.006516 | 0.006454 |
| 344.063 | 1.04 | 0.010211 | 0.240464 | 0.240524 | +0.000061 | 0.010151 | 0.007489 | 0.007429 |

The `+Δ` cost is between `3e-6` and `7.1e-5` per segment.

## Analytic prime sums vs `harm.py` (items 1–2)

**`RV` (`Ratio.lean`, `sieveVolume_ratio_le`).** The ratio is
`exp(-(log(ls/lz) - harmErrLo lz ls)) · exp((b/lz)/(Z-2))`. The second factor equals
`switched.py`'s `corr`, without the `(Z-1)/(Z-2)`, which `winPrincipal_le` carries.
`harmErrLo` (`HarmSharp.lean`) is built from three parts:
- the GRH Schoenfeld-scale `ψ` bound, giving `0.0398((3u+6)e^{-u/2} - (v+6)e^{-v/2}) + 6/(u e^u)`;
- the prime-power removal `0.148(e^{-u/2} - e^{-v/2}) + 2(10+v/3)e^{-u}`;
- k2's unit-step lemma, chained over unit steps.

`harm.py` instead uses `min(ρ(u)+ρ(v), err2)` with `ρ(u) = 0.12·u·e^{-u/2}`.

The columns below are:
- Δnet: the change in net when `harm.py`'s `H.lo` is replaced by the Lean bound in `RV`, computed by `rv_check.py`.
- net: the "net with k2 kernel" column above.
- "Schoenfeld err": the per-end error `(3u+4)/(8π)·e^{-u/2}` of Schoenfeld's RH Mertens bound (Cor. 2), for comparison.

Note: `harm.py`'s `ρ(u) = 3u e^{-u/2}/25` is smaller than Schoenfeld's `(3u+4)e^{-u/2}/(8π)` for
`u < 251`, so at `u ≈ 20` it is not implied by Schoenfeld's bound.

**Window harmonic sums (`WinHarm.lean`).** `winH u v = log(v/u) + min(harmErrHi, ρ(u)+ρ(v), err2)`.
The last two are k2's `sumInvPrimesIcc_le_ep_real` and `sumInvPrimesIcc_le_th_real`, the two
branches of `harm_analytic`, so `winH ≤ harm(u,v).hi`. The change is therefore Δ = 0 for every segment.

| L1 | log Z | log z_s | harm.py err | Schoenfeld err | Lean err | Δnet (vs harm.py) | net (k2 kernel) | Δnet/net |
|---|---|---|---|---|---|---|---|---|
| 200 | 20.238 | 29.233 | 9.946e-05 | 1.054e-04 | 1.124e-04 | -3.14e-06 | 4.51e-04 | 0.007 |
| 200.5 | 20.289 | 29.306 | 9.720e-05 | 1.030e-04 | 1.098e-04 | -3.07e-06 | 5.36e-04 | 0.006 |
| 201.001 | 20.206 | 29.379 | 1.008e-04 | 1.068e-04 | 1.140e-04 | -3.24e-06 | 3.10e-05 | 0.105 |
| 202.006 | 20.174 | 29.526 | 1.021e-04 | 1.083e-04 | 1.158e-04 | -3.34e-06 | 5.72e-04 | 0.006 |
| 203.016 | 20.275 | 29.674 | 9.756e-05 | 1.034e-04 | 1.106e-04 | -3.18e-06 | 1.12e-03 | 0.003 |
| 204.031 | 20.241 | 29.822 | 9.894e-05 | 1.049e-04 | 1.124e-04 | -3.28e-06 | 1.69e-03 | 0.002 |
| 205.052 | 20.207 | 29.971 | 1.004e-04 | 1.064e-04 | 1.142e-04 | -3.37e-06 | 2.18e-03 | 0.002 |
| 206.077 | 20.172 | 30.121 | 1.019e-04 | 1.080e-04 | 1.161e-04 | -3.47e-06 | 6.20e-05 | 0.056 |
| 208.138 | 20.236 | 30.422 | 9.890e-05 | 1.048e-04 | 1.128e-04 | -3.40e-06 | 1.04e-03 | 0.003 |
| 210.219 | 20.299 | 30.726 | 9.602e-05 | 1.018e-04 | 1.096e-04 | -3.33e-06 | 1.91e-03 | 0.002 |
| 212.321 | 20.361 | 31.034 | 9.327e-05 | 9.883e-05 | 1.065e-04 | -3.25e-06 | 2.39e-03 | 0.001 |
| 214.444 | 20.565 | 31.344 | 8.505e-05 | 9.007e-05 | 9.707e-05 | -2.95e-06 | 2.77e-03 | 0.001 |
| 216.589 | 20.771 | 31.657 | 7.748e-05 | 8.200e-05 | 8.835e-05 | -2.66e-06 | 3.47e-03 | 0.001 |
| 218.755 | 20.978 | 31.974 | 7.051e-05 | 7.458e-05 | 8.033e-05 | -2.41e-06 | 4.05e-03 | 0.001 |
| 220.942 | 21.188 | 32.294 | 6.410e-05 | 6.777e-05 | 7.296e-05 | -2.17e-06 | 4.53e-03 | 0.000 |
| 223.152 | 21.400 | 32.617 | 5.822e-05 | 6.151e-05 | 6.620e-05 | -1.96e-06 | 5.34e-03 | 0.000 |
| 225.383 | 21.614 | 32.943 | 5.282e-05 | 5.577e-05 | 6.001e-05 | -1.76e-06 | 5.39e-03 | 0.000 |
| 227.637 | 21.830 | 33.272 | 4.787e-05 | 5.052e-05 | 5.433e-05 | -1.58e-06 | 6.13e-03 | 0.000 |
| 229.913 | 22.049 | 33.605 | 4.333e-05 | 4.571e-05 | 4.914e-05 | -1.42e-06 | 6.45e-03 | 0.000 |
| 232.212 | 22.269 | 33.941 | 3.919e-05 | 4.131e-05 | 4.440e-05 | -1.28e-06 | 6.54e-03 | 0.000 |
| 234.535 | 22.492 | 34.281 | 3.540e-05 | 3.730e-05 | 4.007e-05 | -1.14e-06 | 6.95e-03 | 0.000 |
| 236.88 | 22.717 | 34.623 | 3.194e-05 | 3.364e-05 | 3.613e-05 | -1.02e-06 | 7.04e-03 | 0.000 |
| 239.249 | 22.944 | 34.970 | 2.879e-05 | 3.030e-05 | 3.253e-05 | -9.14e-07 | 7.73e-03 | 0.000 |
| 241.641 | 23.173 | 35.319 | 2.592e-05 | 2.727e-05 | 2.926e-05 | -8.18e-07 | 3.56e-03 | 0.000 |
| 246.474 | 23.637 | 36.026 | 2.096e-05 | 2.203e-05 | 2.362e-05 | -6.51e-07 | 4.31e-03 | 0.000 |
| 251.404 | 24.109 | 37.578 | 1.686e-05 | 1.770e-05 | 1.898e-05 | -5.11e-07 | 5.37e-04 | 0.001 |
| 261.46 | 25.074 | 39.081 | 1.082e-05 | 1.134e-05 | 1.214e-05 | -3.16e-07 | 2.47e-03 | 0.000 |
| 271.918 | 26.077 | 40.644 | 6.814e-06 | 7.124e-06 | 7.611e-06 | -1.92e-07 | 3.99e-03 | 0.000 |
| 282.795 | 27.120 | 42.270 | 4.205e-06 | 4.389e-06 | 4.679e-06 | -1.14e-07 | 5.51e-03 | 0.000 |
| 294.107 | 28.205 | 43.960 | 2.542e-06 | 2.648e-06 | 2.818e-06 | -6.62e-08 | 6.75e-03 | 0.000 |
| 305.871 | 29.333 | 45.719 | 1.504e-06 | 1.564e-06 | 1.661e-06 | -3.77e-08 | 7.63e-03 | 0.000 |
| 318.106 | 30.506 | 47.548 | 8.697e-07 | 9.029e-07 | 9.569e-07 | -2.09e-08 | 8.92e-03 | 0.000 |
| 330.83 | 31.726 | 49.449 | 4.914e-07 | 5.093e-07 | 5.387e-07 | -1.14e-08 | 9.31e-03 | 0.000 |
| 344.063 | 32.995 | 51.427 | 2.709e-07 | 2.804e-07 | 2.960e-07 | -6.02e-09 | 1.02e-02 | 0.000 |

max Δnet/net = 0.105

## s-envelope (item 3)

`env_bound` (`Env.lean`) and `win_hEnv` (`EnvWin.lean`) give
`cE = A·G₀.₇ + B + Ext` and `sE = fE = A`. `A` and `B` use `explicit.py`'s uniform zero bins
(`r0`, `ℓ`, `nb = 4096`) with `α = 0.7`:
- `G₀.₇ = 7.3212 ≥ clampedGAlpha(0.7)`, from k2's `clampedGAlphaHi18_sound`, evaluated by `decide +kernel`. explicit.py's `GC` is `8.516`.
- The bin terms use k2's `trapezoidFourierEnvelope`. It is `≤ min(m0, tv/x, K2/x²)`, and its `K2` equals explicit.py's.
- `Ext` is made of four terms:
  - the trivial zeros;
  - the omitted `p ∣ N` term, `bCell e^{-lo/2}/lo`;
  - the prime squares, `½ sqH(lo/2, hi/2)`, which are `harm.py`'s two branches;
  - `ppTail lo`, the `k ≥ 3` series of `ext_terms` with the 4/2⁵⁰ tail.

The table below reruns `hyb_rc_k.py` with the Lean envelope in place of `best_zero_sum`. The
certificate chooses `(r0, ℓ)` per window by the same score. Δnet is the change against the k2-kernel rerun (`k2.jsonl`).

| L1 | rem (explicit.py env) | rem (Lean env) | Δnet |
|---|---|---|---|
| 200 | 0.004346 | 0.004040 | +3.06e-04 |
| 200.5 | 0.004237 | 0.003939 | +2.98e-04 |
| 201.001 | 0.004425 | 0.004113 | +3.11e-04 |
| 202.006 | 0.004267 | 0.003967 | +3.00e-04 |
| 203.016 | 0.004046 | 0.003762 | +2.84e-04 |
| 204.031 | 0.003939 | 0.003663 | +2.76e-04 |
| 205.052 | 0.003832 | 0.003564 | +2.69e-04 |
| 206.077 | 0.004061 | 0.003777 | +2.84e-04 |
| 208.138 | 0.003721 | 0.003461 | +2.60e-04 |
| 210.219 | 0.003439 | 0.003199 | +2.39e-04 |
| 212.321 | 0.003159 | 0.002939 | +2.19e-04 |
| 214.444 | 0.002803 | 0.002609 | +1.94e-04 |
| 216.589 | 0.002504 | 0.002331 | +1.72e-04 |
| 218.755 | 0.002224 | 0.002071 | +1.53e-04 |
| 220.942 | 0.001964 | 0.001830 | +1.34e-04 |
| 223.152 | 0.001745 | 0.001627 | +1.19e-04 |
| 225.383 | 0.001561 | 0.001455 | +1.06e-04 |
| 227.637 | 0.001371 | 0.001279 | +9.26e-05 |
| 229.913 | 0.001212 | 0.001131 | +8.15e-05 |
| 232.212 | 0.001078 | 0.001006 | +7.22e-05 |
| 234.535 | 0.000953 | 0.000889 | +6.35e-05 |
| 236.88 | 0.000837 | 0.000781 | +5.56e-05 |
| 239.249 | 0.000739 | 0.000691 | +4.89e-05 |
| 241.641 | 0.000764 | 0.000714 | +5.02e-05 |
| 246.474 | 0.000589 | 0.000550 | +3.84e-05 |
| 251.404 | 0.002789 | 0.002615 | +1.74e-04 |
| 261.46 | 0.001719 | 0.001614 | +1.06e-04 |
| 271.918 | 0.001036 | 0.000974 | +6.25e-05 |
| 282.795 | 0.000617 | 0.000580 | +3.65e-05 |
| 294.107 | 0.000355 | 0.000334 | +2.06e-05 |
| 305.871 | 0.000202 | 0.000191 | +1.15e-05 |
| 318.106 | 0.000112 | 0.000106 | +6.27e-06 |
| 330.83 | 0.000061 | 0.000057 | +3.33e-06 |
| 344.063 | 0.000032 | 0.000030 | +1.72e-06 |

Δnet ranges over [+1.72e-06, +3.11e-04].

## Mass (`hmass`): Lean cell decomposition vs `mass_tot`

`mass_le` (MassWin.lean) bounds `log N · coarseWindowMass` by `massL wins cq cr (log N) · N/2`. It
uses the premises `PSumUp`/`PSumLow` (Premises.lean, `60 ≤ t ≤ 250`) and the GRH harmonic bounds
`winH`. Prototype: `/home/claude/scratch/sw_kernel/mass_proto.py`, with cell width `a/6000`.

| windows built at | evaluated at | `massL / py mass_tot` |
|---|---|---|
| `L₁ = L` (per-N windows), 18 grid points on [200, 227.6] | `L` | 0.9843 – 0.9864 |
| `L₁ = a` (fixed windows) | `L = b` of the next grid step | 0.9978 – 1.0388 |

Windows fixed at `a` do not hold at `b`, so the windows (and zU/yU/bU) are per-N fractions of
`log N` (decision (A)). Without the `Plow` lower cut the ratio is 1.0165, so the `PSumLow` premise is
needed. (The premises now hold for all `t ≥ 60`; see `scripts/psum_check.py`.)

### The certified `massTot` (`SegMass/S<NN>.lean`, all 45 segments, 200 – 4260.06)

`seg_mass_le` (MassCheck.lean): for every `N` with `log N ∈ [L0/F, L1/F]`,
`log N · coarseWindowMass N (segWins …) ≤ (MN/F³) · N/2`. The proof is an interval envelope over the whole
segment, not sampling. Cells lie on a lattice in units of `log N` (cell `i` is `(i h L, (i+1) h L + 2·10⁻⁵]`,
`h = hg/F`). Each pair cell is bounded by `gN` (MassCert: affine sup/inf in `L`, fixed point `F = 2⁶⁴`,
`exp` by 16 squarings). The harmonic factor `winH` is bounded by `hN`. The double sum is a Kronecker
convolution (`tri_eq_dotx`, divide-and-conquer `Kron.lean`). Each certificate proves `segSide d` and `SumOK d`
by `decide +kernel`. A step `hg = F/8192` takes about 40–100 s per segment. One evaluation of the whole sum peaked above 13 GB
for `hg ≤ F/16384`, and one specification per declaration still reached 6.2–6.7 GB. So every certificate
checks blocks of at most `1024 × 1024` lattice cells, one declaration each (`MassChunk.chunkSpecs`,
`sumOK_of_chunks`; 16–108 blocks per segment). Measured peaks: S00 4.8 GB, S36 5.5 GB, S39 (`hg = F/32768`,
108 blocks) 6.1 GB. The build keeps every process under 6.5 GB.

Columns:
- `py`: `switched.py`'s `mass + extras + rep` at `L = a`, in the chain's mode (raynet `F2=0`, `J=0`,
  `η = 1/100`, `δ = 1/1000`; `SegMass/pymass.py`).
- `Δsw`: `sw · (massTot/py - 1)`, the change of `main_sw`.
- `frac`: `Δsw / net`.

The `y` edge sits just below `Y/1512` (`y = ⌊Y F/1512⌋ - 2⁴¹`), so `yU/10⁵ < Y log N/1512`, as the ordinary side's `Y < exp(Yc log N/1512)` needs. The `z` edge sits below `Z/1512` (`⌊Z F/1512⌋ - 2⁴²`), so `zU/10⁵ ≤ log(⌈exp(3Z log N/4536)⌉₊ - 1)`, the ordinary sieve level (`ordCheck`, `SegmentCommon`). Neither shift changes `massTot` in its sixth digit. `hg` is the smallest power-of-two step with `frac ≤ 8%`. A coarse step costs first order in `h L`, because
the factor `e^{2 min(δ, x_s)}` varies on the absolute scale.

 0 [200.000,200.500] hg=F/4096 massTot=0.300084 py=0.301560 dsw=-1.19e-03 net=4.56e-04 frac=-2.611  
 1 [200.500,201.001] hg=F/4096 massTot=0.300066 py=0.301518 dsw=-1.17e-03 net=5.43e-04 frac=-2.160  
 2 [201.001,202.006] hg=F/4096 massTot=0.302726 py=0.303767 dsw=-8.35e-04 net=3.37e-05 frac=-24.822  
 3 [202.006,203.016] hg=F/4096 massTot=0.304267 py=0.305993 dsw=-1.38e-03 net=5.78e-04 frac=-2.380  
 4 [203.016,204.031] hg=F/4096 massTot=0.304231 py=0.305909 dsw=-1.34e-03 net=1.13e-03 frac=-1.181  
 5 [204.031,205.052] hg=F/4096 massTot=0.306716 py=0.308152 dsw=-1.14e-03 net=1.70e-03 frac=-0.670  
 6 [205.052,206.077] hg=F/4096 massTot=0.309317 py=0.310413 dsw=-8.62e-04 net=2.19e-03 frac=-0.393  
 7 [206.077,208.138] hg=F/4096 massTot=0.311917 py=0.312692 dsw=-6.06e-04 net=7.18e-05 frac=-8.440  
 8 [208.138,210.219] hg=F/4096 massTot=0.313554 py=0.314908 dsw=-1.05e-03 net=1.05e-03 frac=-0.999  
 9 [210.219,212.321] hg=F/4096 massTot=0.316102 py=0.317144 dsw=-8.04e-04 net=1.93e-03 frac=-0.417  
10 [212.321,214.444] hg=F/4096 massTot=0.318547 py=0.319401 dsw=-6.55e-04 net=2.42e-03 frac=-0.270  
11 [214.444,216.589] hg=F/4096 massTot=0.318483 py=0.319253 dsw=-5.91e-04 net=2.80e-03 frac=-0.211  
12 [216.589,218.755] hg=F/4096 massTot=0.318427 py=0.319118 dsw=-5.30e-04 net=3.51e-03 frac=-0.151  
13 [218.755,220.942] hg=F/4096 massTot=0.318377 py=0.318993 dsw=-4.72e-04 net=4.10e-03 frac=-0.115  
14 [220.942,223.152] hg=F/4096 massTot=0.318334 py=0.318877 dsw=-4.17e-04 net=4.58e-03 frac=-0.091  
15 [223.152,225.383] hg=F/4096 massTot=0.318297 py=0.318770 dsw=-3.63e-04 net=5.40e-03 frac=-0.067  
16 [225.383,227.637] hg=F/4096 massTot=0.318266 py=0.318672 dsw=-3.12e-04 net=5.45e-03 frac=-0.057  
17 [227.637,229.913] hg=F/4096 massTot=0.318239 py=0.318581 dsw=-2.63e-04 net=6.19e-03 frac=-0.042  
18 [229.913,232.212] hg=F/4096 massTot=0.318217 py=0.318497 dsw=-2.15e-04 net=6.51e-03 frac=-0.033  
19 [232.212,234.535] hg=F/4096 massTot=0.318199 py=0.318419 dsw=-1.70e-04 net=6.61e-03 frac=-0.026  
20 [234.535,236.880] hg=F/4096 massTot=0.318184 py=0.318347 dsw=-1.25e-04 net=7.02e-03 frac=-0.018  
21 [236.880,239.249] hg=F/4096 massTot=0.318173 py=0.318281 dsw=-8.28e-05 net=7.11e-03 frac=-0.012  
22 [239.249,241.641] hg=F/4096 massTot=0.318165 py=0.318219 dsw=-4.15e-05 net=7.80e-03 frac=-0.005  
23 [241.641,246.474] hg=F/4096 massTot=0.318319 py=0.318162 dsw=+1.21e-04 net=3.63e-03 frac=+0.033  
24 [246.474,251.404] hg=F/4096 massTot=0.318312 py=0.318059 dsw=+1.95e-04 net=4.38e-03 frac=+0.045  
25 [251.404,261.460] hg=F/8192 massTot=0.316723 py=0.317970 dsw=-9.42e-04 net=5.60e-04 frac=-1.683  
26 [261.460,271.918] hg=F/8192 massTot=0.316676 py=0.317824 dsw=-8.69e-04 net=2.51e-03 frac=-0.346  
27 [271.918,282.795] hg=F/8192 massTot=0.316663 py=0.317709 dsw=-7.91e-04 net=4.04e-03 frac=-0.196  
28 [282.795,294.107] hg=F/8192 massTot=0.316674 py=0.317615 dsw=-7.12e-04 net=5.56e-03 frac=-0.128  
29 [294.107,305.871] hg=F/8192 massTot=0.316699 py=0.317534 dsw=-6.32e-04 net=6.81e-03 frac=-0.093  
30 [305.871,318.106] hg=F/8192 massTot=0.316731 py=0.317463 dsw=-5.54e-04 net=7.70e-03 frac=-0.072  
31 [318.106,330.830] hg=F/8192 massTot=0.316768 py=0.317400 dsw=-4.78e-04 net=8.99e-03 frac=-0.053  
32 [330.830,344.063] hg=F/8192 massTot=0.316808 py=0.317341 dsw=-4.04e-04 net=9.37e-03 frac=-0.043  
33 [344.063,357.826] hg=F/8192 massTot=0.316845 py=0.317286 dsw=-3.34e-04 net=1.02e-02 frac=-0.033  
34 [357.826,390.030] hg=F/8192 massTot=0.359419 py=0.359243 dsw=+1.29e-04 net=3.45e-03 frac=+0.037  
35 [390.030,429.033] hg=F/8192 massTot=0.359536 py=0.359126 dsw=+3.03e-04 net=5.26e-03 frac=+0.058  
36 [429.033,480.517] hg=F/16384 massTot=0.358401 py=0.359008 dsw=-4.45e-04 net=3.33e-03 frac=-0.133  
37 [480.517,547.789] hg=F/16384 massTot=0.358500 py=0.358882 dsw=-2.80e-04 net=4.70e-03 frac=-0.060  
38 [547.789,646.391] hg=F/16384 massTot=0.358666 py=0.358753 dsw=-6.36e-05 net=2.15e-03 frac=-0.030  
39 [646.391,795.061] hg=F/32768 massTot=0.358605 py=0.358613 dsw=-5.64e-06 net=5.56e-04 frac=-0.010  
40 [795.061,1001.777] hg=F/16384 massTot=0.358763 py=0.358467 dsw=+2.16e-04 net=5.54e-03 frac=+0.039  
41 [1001.777,1352.399] hg=F/16384 massTot=0.358829 py=0.358337 dsw=+3.57e-04 net=4.98e-03 frac=+0.072  
42 [1352.399,1893.359] hg=F/16384 massTot=0.358748 py=0.358207 dsw=+3.88e-04 net=8.89e-03 frac=+0.044  
43 [1893.359,2840.038] hg=F/16384 massTot=0.358688 py=0.358102 dsw=+4.22e-04 net=1.51e-02 frac=+0.028  
44 [2840.038,4260.058] hg=F/8192 massTot=0.360079 py=0.358014 dsw=+1.47e-03 net=2.61e-02 frac=+0.056  

Every segment has `Δsw ≤ 0.08 · net`, and 36 of the 45 improve the net. The python mass is valid only at
`L = a`; `massTot` holds on the whole segment.

