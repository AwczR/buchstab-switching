import ChenRay.Errors.Ordinary
import ChenRay.Errors.Bins
import ChenRay.Errors.Volume
import BuchstabSwitchingK2.FiniteSlabs.OrdinaryCertAudit

/-!
# The ordinary score of a ray segment

For every even `N` with `L = log N ∈ [L1, Λ L1]` and the segment's levels
`z = exp(Z L/4536)`, `Zs = ⌈z⌉₊ - 1`, `Y < exp(Yc L/1512)`:

  `X · V_N · (lowerMain - halfMain - sqT - endT - errOrd) ≤ ordinaryScore .linear N Zs Y`

(`ord_segment_bound`), `X = N/2`, `V_N = sieveVolume N Zs`, where every term is an explicit
function of the segment data (`OrdSeg`), not of `N`:

* `lowerMain = 1 - Tm` (lower sieve, capacity `Klo`, table bound `Tm`);
* `halfMain = ½ Σ_bins Hb(j, L1) (1 + Tp_b)` — the medium primes are split into the bins
  `j L/1512 ≤ log q < (j+1) L/1512`, `jlo ≤ j < Yc` (`3 jlo = Z`), each sieved by the upper
  sieve of capacity `K_b` with table bound `Tp_b`; `Hb(j, L1) = e^{a1}/(e^{a1}-1) Sbin(j, L1)`,
  `a1 = j L1/1512`, bounds `Σ_{bin} 1/(q-1)` for every `L ≥ L1` under GRH;
* `sqT = L1 / (2 v (e^{Z L1/4536} - 2))` (squares `q² ∣ N - p`, `q > Zs`);
* `endT = 6 L1 e^{-L1/2} / v` (prime powers, `√N` terms);
* `errOrd = Elo + ½ Σ_bins Ebin_b`, the GRH remainders times the `σ = 0` count moments
  (`Mlo`, `Mp_b`), evaluated at `L1` (each is `e^{-rL}(c + sL)`, nonincreasing in `L`);

with `v = t0 · vs ≤ V_N` (`sieveVolume_ge`).
-/

namespace ChenRay.Errors

open ChenRay.Rosser ChenRay.Rosser.Packed ChenRay.Support ChenRay.Labels ChenRay.Pack
  BuchstabSwitchingK2.FiniteSlabs Real

/-- One q-bin: index `j` (log q ∈ [j, j+1) · L/1512), capacity `K`, support level `R`,
table bound `Tp`, count-moment bound `Mp`. -/
structure OBin where
  j : ℕ
  K : ℤ
  R : ℝ
  Tp : ℝ
  Mp : ℝ

/-- The data of a segment for the ordinary side. -/
structure OrdSeg where
  L1 : ℝ
  Λ : ℝ
  Z : ℕ
  jlo : ℕ
  Yc : ℕ
  js : List (ℕ × ℕ)
  zl : ℚ
  t0 : ℚ
  vs : ℚ
  Klo : ℤ
  Rlo : ℝ
  Tm : ℝ
  Mlo : ℝ
  bins : List OBin

namespace OrdSeg

variable (S : OrdSeg)

/-- Cost-to-log factor `a = zl / (Z (1 - η))`. -/
noncomputable def a : ℝ := (S.zl : ℝ) / (S.Z * (1 - 1 / 2000))

/-- The exact DP tables of the segment's real items at level `z`. -/
noncomputable def Tab (z : ℝ) : Tab :=
  (segItems (endpoint (gOf (primesDesc z))) S.Z (primesDesc z).length S.js).foldr Step
    (fun _ _ => 0)

/-- The count moment (`σ = 0`) of the segment's real items at level `z`. -/
noncomputable def Mom (z : ℝ) (ε : Bool) (K : ℤ) : ℝ :=
  M ε K ((realPItems z S.Z S.js).map (scale (uw 0)))

noncomputable def v : ℝ := (S.t0 : ℝ) * S.vs

noncomputable def Hb (j : ℕ) : ℝ :=
  exp (j * S.L1 / 1512) / (exp (j * S.L1 / 1512) - 1) * Sbin j S.L1

noncomputable def Ebin (b : OBin) : ℝ :=
  2 * Sbin b.j S.L1 * b.Mp / S.v *
    (exp (-(1 / 2 - ((b.j : ℝ) + 1) / 1512) * S.L1) *
      (max (3127 / 500) (43 / 80 * b.R) + (43 / 80 * (((b.j : ℝ) + 1) / 1512) + 1 / 800) * S.L1))

noncomputable def Elo : ℝ :=
  2 * S.Mlo / S.v * (exp (-(1 / 2) * S.L1) * (max (3127 / 500) (43 / 80 * S.Rlo) + 1 / 800 * S.L1))

noncomputable def lowerMain : ℝ := 1 - S.Tm

noncomputable def halfMain : ℝ := 1 / 2 * (S.bins.map fun b => S.Hb b.j * (1 + b.Tp)).sum

noncomputable def sqT : ℝ := S.L1 / (2 * S.v * (exp (S.Z * S.L1 / 4536) - 2))

noncomputable def endT : ℝ := 6 * S.L1 / S.v * exp (-S.L1 / 2)

noncomputable def errOrd : ℝ := S.Elo + 1 / 2 * (S.bins.map S.Ebin).sum

/-- The sieve level `Zs = ⌈z⌉₊ - 1`, `z = exp(Z log N / 4536)`. -/
noncomputable def Zs (N : ℕ) : ℝ := ((⌈exp (S.Z * Real.log N / 4536)⌉₊ - 1 : ℕ) : ℝ)

/-- The hypotheses on the segment data shared by both certificate forms (none depends on `N`). -/
structure Base : Prop where
  Z_eq : S.Z = 3 * S.jlo
  Z_pos : 0 < S.Z
  Z_le : S.Z + 2 ≤ 3001
  js_small : SmallJs S.js
  js_sorted : List.IsChain (fun a b : ℕ × ℕ => a.1 ≤ b.1) S.js
  js_le : ∀ jp ∈ S.js, ((jp.1 - 1 : ℕ) : ℝ) ≤ 2 * (S.t0 * S.Z)
  js_Z : ∀ jp ∈ S.js, jp.1 ≤ S.Z + 1
  t0_ok : t0Chk (634 / 100000) S.t0 S.zl = true
  t0_pos : 0 < S.t0
  vs_pos : 0 < S.vs
  vs_le : S.vs ≤ (S.js.map fun jp => ((jp.2 : ℚ) - 2) / ((jp.2 : ℚ) - 1)).prod
  L1_ge : 4283 / 100 ≤ S.L1
  z_lo : 20 ≤ S.Z * S.L1 / 4536
  z_hi : S.Z * (S.Λ * S.L1) / 4536 ≤ S.zl
  Klo_ge : (S.Z : ℤ) + 1 ≤ S.Klo
  Tm_ok : ∀ z, exp 20 ≤ z → Real.log z ≤ S.zl → S.Tab z false S.Klo.toNat ≤ S.Tm
  bins_j : S.bins.map OBin.j = List.range' S.jlo (S.Yc - S.jlo)
  bin_K : ∀ b ∈ S.bins, (S.Z : ℤ) + 1 ≤ b.K
  bin_j : ∀ b ∈ S.bins, 3 * (b.j + 1) ≤ 1512
  bin_Tp : ∀ b ∈ S.bins, ∀ z, exp 20 ≤ z → Real.log z ≤ S.zl → S.Tab z true b.K.toNat ≤ b.Tp

/-- The hypotheses of the fixed-level certificate: support levels `R ≥ a K` with `a` at the top of
the segment, and moment bounds `Mom ≤ M` uniform over the segment. -/
structure Valid extends Base S : Prop where
  Rlo_ge : S.a * S.Klo + smallSlack S.a S.js ≤ S.Rlo
  Rlo_le : S.Rlo ≤ S.L1
  Mlo_ok : ∀ z, exp 20 ≤ z → Real.log z ≤ S.zl → S.Mom z false S.Klo ≤ S.Mlo
  bin_R : ∀ b ∈ S.bins, S.a * b.K + smallSlack S.a S.js ≤ b.R
  bin_RL : ∀ b ∈ S.bins, b.R ≤ S.L1 * (1 - ((b.j : ℝ) + 1) / 1512)
  bin_Mp : ∀ b ∈ S.bins, ∀ z, exp 20 ≤ z → Real.log z ≤ S.zl → S.Mom z true b.K ≤ b.Mp

end OrdSeg

/-! ## Normalisation of the GRH error -/

lemma errC_eq {N : ℕ} (hN : 0 < N) (ℓ : ℝ) :
    errC N ℓ = modeVolumeX .linear (N : ℝ) *
      (2 * exp (-Real.log N / 2) * (max (3127 / 500) (43 / 80 * ℓ) + Real.log N / 800)) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hsq : Real.sqrt N = N * exp (-Real.log N / 2) := by
    rw [Real.sqrt_eq_rpow, rpow_def_of_pos hNR,
      show (N : ℝ) * exp (-Real.log N / 2) = exp (Real.log N) * exp (-Real.log N / 2) by
        rw [exp_log hNR], ← exp_add]
    congr 1; ring
  unfold errC modeVolumeX modeNormConst
  rw [hsq]; ring

lemma max_add_le (A B C : ℝ) (hC : 0 ≤ C) : max A (B + C) ≤ max A B + C := by
  rcases le_total A (B + C) with h | h
  · rw [max_eq_right h]; linarith [le_max_right A B]
  · rw [max_eq_left h]; linarith [le_max_left A B]

end ChenRay.Errors
