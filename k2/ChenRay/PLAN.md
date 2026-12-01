# ChenRay: formalizing the cell-free analytic ray for log N ≥ 200

Goal: a Lean proof that every even `N` with `log N ≥ 200` is `p + m` with `p` prime, `1 < m`,
`Ω m ≤ 2`, under the same GRH premise as k2 (`DirichletLNonvanishingRightOfHalf`). It replaces
the k2 fine and coarse cells above `log N = 200` and the East Track above `57600`. Cells remain
only on `42.83 ≤ log N ≤ 200`.

The numerical argument is in `/mnt/project-files/ray-analysis/射线严格化设计.md` §8–8m, with
Python prototypes in `ray-analysis/code/` (`ray_check.py`, `gmom.py`, `fftab.py`, `chain3.py`).

## Ray certificate (what the Lean proof must reproduce)

There are 19 evaluations:
- **Range segments.** 18 segments `[L1, Λ·L1]` cover `240 ≤ L ≤ 328.2` (superseded: hybrid masses now start the chain at L = 200, see Status). Each uses the H range lemma (small-prime costs `J/Λ`).
- **G ray.** One evaluation at `L1 = 350` covers all `L ≥ 350` (net +0.0020 with the step-1/200 tables of L1). It uses the G scale-covariance lemma. It is the only place the classical `F`, `f` enter: the range segments on `[200, 357.8]` use the hybrid DP masses alone (34 segments, design doc §8n).

Every evaluation has the following form:
- **Main terms** are fixed fractions of `L`. They are nonincreasing in `L`, because every bin has log ≥ 20.
- **Error terms** are written as `E(L1) · g(λ)` with `g(λ) ≤ e^{-a(λ-1)} λ^k`. The check `a ≥ k` gives `g ≤ 1` on `λ ≥ 1`.
- **Conclusion.** `net(L) ≥ net(L1) > 0` throughout the segment.

## Layers (one directory each, files ≤ ~500 lines, one PR per layer)

Generated numeric data lives in separate `Data/` files that only `Certificate/` imports. A change of numbers therefore rebuilds only data and checker files, never the analytic layers.

| Layer | Directory | Content | Reuse |
|---|---|---|---|
| L0 | `Labels/` | Label coordinates `J`, window tiling, density `J/(gτ²)` integrates to 1, domination `g·ρ ≤ 1/τ`, last-coordinate identity | new |
| L1 | `SieveFunctions/` | `F`, `f` (delay-differential system) as hypotheses, monotone Riemann-sum soundness of integer grid tables, pointwise bounds; `T_n` recursion moves to L2 | new |
| L2 | `Rosser/` | Random-label Rosser weights: upper/lower sieve property, convexity of averaging, masses `≤ V·F(s)`, `≥ V·f(s)`, support `log d ≤ (log D + c)(1+η)`; hybrid weights (primes ≤ P1 with deterministic grid costs fixed at L1, labels above) with mass ≤ the outward-rounded gap-recurrence DP (design doc §8l) | k2 `Core` (primes, Ω, sifted sets) |
| L3 | `Support/` | Support-moment majorants `G`, `H` (DP), G scale covariance, H range lemma | new |
| L4 | `Errors/` | AP remainder via GRH progression bound × support moments; decay lemma `a ≥ k ⇒ e^{-a(λ-1)}λ^k ≤ 1` | k2 `External` (GRH, explicit formula) |
| L5 | `Switched/` | Chen switching with `zy³ > N` two families, Mellin separation, explicit-formula remainder | k2 `Sieve/ChenSwitching`, `FiniteSlabs/SwitchedAnalyticCore` |
| L6 | `Certificate/` | Rational certificate records, checker, soundness, 19 data files | k2 `RealToRatBridge` |
| L7 | `Assembly.lean` | `chen_above_240_pure_grh`; wiring into `AllEvenAssembly` | k2 |

## Conventions

- **Labels.** Indices run over primes in decreasing order, and labels are normalized by `log x`.
- **Axioms.** No `sorry` and no `native_decide`. Only the three standard axioms are allowed, the same audit as `AxiomsCheckK2.lean`.
- **Build target.** `ChenRay` is a separate `lean_lib`. It is not a default target until L7 lands.
- **Modularity.** Each file states its public theorems at the top. Downstream files import only those.

## Status

- L0 (`Labels/`): `Endpoints.lean` (coordinates, window tiling) and `Density.lean` (density integrates to 1, domination, last coordinate) compile on Lean v4.36.0; axioms propext, Classical.choice, Quot.sound.
- L1 (`SieveFunctions/`): `Defs` (the properties of `F`, `f` used, as a structure `LinearSieveFns A F f`; `A = 2e^γ` is a parameter), `Riemann` (one-step monotone Riemann bounds), `Arith`, `TableUpper` / `TableLower` (soundness of integer recurrence tables from local checks), `Data/Table200` (generated, step 1/200, scale 2^40, `K = 1050` i.e. `s ≤ 5.25`), `Data/Check200` (`decide +kernel`, about 12 s, no `native_decide`), `Bounds` (`F s ≤ Fh_⌊200s⌋/S`, `fl_⌊200s⌋/S ≤ f s` for `1 ≤ s ≤ 5.25`). `EulerGamma` proves `0.5767 < γ < 0.5777` (Mathlib's `eulerMascheroniSeq` at `n = 2048`, `H_2048` by the kernel), and `Bounds.F_le_std` / `f_ge_std` discharge `A = 2e^γ` with Taylor bounds for `exp`. Axioms propext, Classical.choice, Quot.sound.
- L2a (`Rosser/`, first part): `Weights` (mixed-cost Rosser weights; `V ≤ W(true)`, `W(false) ≤ V`, which with indicator `g` are the sieve properties), `Step` (exact one-item step of the bound pair, monotonicity), `Split` (a straddling label is dominated by two deterministic halves, so each cell's product is exactly the cell ratio; design doc §8o), `Symm` (Bonferroni, `e_r ≤ (Σg)^r/r!`), `GroupClosed` (closed form of a same-cost group), `GroupBound` (`stepsDet_le_GS`: the group step of `rosser.py`). Axioms propext, Classical.choice, Quot.sound. 
- L2b (`Pack/`, `Rosser/`): `GroupBound` generalised to coefficient sequences (`GSE`, `stepsDet_le_GSE`); `Thresholds` (`pass_iff`: checks pass iff `k ≥ thr ε r`); `Pack/*` (slot algebra of packed naturals: add, scale, shift, mask, `and`, ceiling, bound test); `PackedDP` (kernel-evaluable step, `s = 40`, `W = 96`, `b = 48`, double rounding, per-step side conditions `okStep`); `PackedSpec` (`stepP_spec`: the packed step is the slotwise step `⌈IP·⌈numS/2^s⌉/2^s⌉`); `PackedSound` (`run_sound`: if each step dominates its table map — `Dom`, at most `GSE` with `E r/2^s`, `P = 2^s/IP` — a successful run bounds the composed maps by the final slots / `2^s`). Kernel cost: a 707-step segment in 5 chunks of 1.5–3 s and about 0.6 GB each, with packed checkpoints between chunks. `PackedDom` (`dom_single`, `dom_cell`: deterministic singles and same-cost groups dominate their steps under Boolean data checks `singleOk`, `cellOk`; `GSE_extend`). `PackedData` (`ofChunks`, `StepMeta`, `metaOk`, `run_append`, `dom_of_meta`, `run_sound_zero`).
- L2c (`Ray/Packed/`, `scripts/gen_packed.py`): the packed DP data of the 34 segments, 146 chunks with checkpoints (22 MB); every chunk's `run … = some …` and `metaOk … = true` pass `decide +kernel` (878 s CPU in total, at most about 2.8 GB per module); `SegNN.run_all` composes the chunks. Root `ChenRay.Ray.Packed` (not imported by `ChenRay`, to keep the library build light). Next: hybrid assembly (the sieve's items realise each step's `MetaReal`).
- Numerics: DP-only chain (no classical `F`, `f`) covers `[200, 357.8]` in 34 segments, all positive, minimum net +3.4e-5; G ray from 350 with these tables: net +0.0020.
- L2d (`Rosser/Expand`): the weight as a sum over chosen primes. `PItem` attaches an item to a prime, parts are `(cost, probability)`. `Ex F` (signed) and `Ea F` (unsigned) expand over configurations; linear in `F`; `|Ex F| ≤ Ea |F|`; for multiplicative `F = Π g`, `Ex = Π g(acc) · W(scaled items)` and `Ea = Π g(acc) · M(scaled items)`. `sieve_property`: with `g = [p ∣ n]` the upper expansion is `≥ [n free of the primes]` and the lower one `≤`.
- L3a (`Support/Moments`): support moments `M` (unsigned analogue of `Wb`), exact table step `MStep` with `mbnd_cons`, monotonicity, closed form of a same-cost group (`mcf_eq`) and the group step `MGSE`/`MGS` (`msteps_le_MGS`).

## Remaining work (order)

1. **L2e realisation.** The concrete item list of a ray segment: deterministic primes `p ≤ P1` (one part `(j(p), 1)`), labelled primes `P1 < p ≤ z` (parts from the label window, `Labels/`). Straddling labels: for masses `Split`; for moments, a two-part item is dominated by the two deterministic halves (`MStep` of a two-part item ≤ the composed steps, all terms ≥ 0). Then `MetaReal` holds for every step of the packed data, so `run_sound_zero` bounds `T±` of the real weights.
2. **L3b moments data.** Packed moment DP (`σ = 0, ½, 1`) per segment, same packed format (`Pack/`), step soundness against `MStep`/`MGS`; support log bound `log d ≤ (ℓ + 0.51)·1.0005` on passing configurations (monotone costs ⇒ total cost `< k`; label inequality `A(η) ≤ 0.51`).
3. **L4 ordinary errors.** `Σ_{n ∈ A} Ex(F_n) = X · W(g-scaled) + Σ_S coeff · r_{d_S}` (by `Ex_sum` and `Ex_mul`, `F_n = Π [p ∣ n]`, counting `Σ_n Π_{p∈S}[p∣n] = #{n : d_S ∣ n}` for nodup prime lists), `|R| ≤ Ea |r|` ≤ count moment × GRH bound `√N (0.5375 log d + L/800)` (k2 `External`). Upper q-bins and lower sieve as in `ray_check.py`.
4. **L5 switched.** Reuse k2 `Sieve/ChenSwitching` and `FiniteSlabs/SwitchedAnalyticCore`: families, Mellin separation, remainder with moments `σ = 0, ½, 1` from L3b.
5. **L6 certificate.** 34 range records + G ray record, rational checker (`decide +kernel`), decay lemma `a ≥ k ⇒ e^{-a(λ-1)} λ^k ≤ 1`.
6. **L7 assembly.** `chen_above_200_pure_grh`; in k2, the finite range shrinks to `[4·10^18, e^204]` (chunks 1–14); delete chunks 15–18, Coarse*, East Track and the T1Hi/T1Lo/T2/T4 trajectories.
- L3b (`Rosser/PackedM`): packed moment step (`numerM` = mass numerator without its tail term), `stepM_spec`, `runM_sound`, `mdom_group`. Prototype (`/tmp/claude-0/momproto/proto.py`): the Lean-semantics moment DP (t-grid cells, cost `⌈tZ⌉` in units `L/4536`, cell factor `K_c = e^{(1-σ)c·h(ΛL1)/(1-η)}`, global `e^{(1-σ)A/(1-η)}`) is at or below `gmom.H_moments` (L1 = 200, θ = .44: log moment 76.28 vs 76.37 at σ = 0, 35.10 vs 35.11 at σ = ½, equal at σ = 1), so the existing certificates' error terms only shrink. Values reach `e^{140}` at L ≈ 358, so the data use a scaled table `T̃ = e^{-αk} T` with a separate clamp coefficient for `(false, k < j)` (next step).
