import ChenRay.Switched.EnvPrimePow
import ChenRay.Switched.WinHarm

/-!
# GRH envelope of the ramped `s`-prime sum (premise `hEnv`), any `lo > 0`

For a primitive `ψ ≠ 1` mod `f`, the ramped prime sum `S(t) = Σ_s τ(log s) ψ(s) s^{-1/2-it}`
(plateau `[a, b]`, ramps `w`) satisfies under GRH

`‖S(t)‖ ≤ A·(log f + G + log(4 + |t|)) + B + Ext`,

with the zero sum cut into `nb` uniform bins `[r + n ℓ, r + (n+1) ℓ]` (as `explicit.py`'s
`zero_sum_linear`), `G ≥ clampedGAlpha α`, and

* `A = m0·c(r) + Σ_n 2 c(ℓ/2) env(r + nℓ) + tail`, `B = Σ_n 2 c(ℓ/2) env(r + nℓ) log(1 + (r+(n+½)ℓ)/4) + tail'`,
  `c(x) = (α² + x²)/(2α)`, `env` = k2's `trapezoidFourierEnvelope`, `m0` = `windowIntegral`;
* `Ext` = trivial zeros + omitted `p ∣ N` + prime squares (`½ winH(lo/2, hi/2)`) + `ppTail lo`.

This is k2's `computeEnvAlpha1U_sound` with the bins, `α` and `lo` threshold made parameters.
-/

namespace ChenRay.Switched

open BuchstabSwitchingK2 BuchstabSwitchingK2.FiniteSlabs BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open scoped BigOperators Classical
open Complex

/-- `c(x) = (α² + x²)/(2α)`. -/
noncomputable def cfac (α x : ℝ) : ℝ := (α ^ 2 + x ^ 2) / (2 * α)

/-- `K₂` (`second`) of the trapezoid window. -/
noncomputable def winK2 (a b w : ℝ) : ℝ :=
  ((1 / (a - w) + 1 / a) / w + (1 / b + 1 / (b + w)) / w) +
    ((a - w) * (1 / (a - w) ^ 2 - 1 / a ^ 2) / w + (1 / a ^ 2 - 1 / b ^ 2) +
      (b + w) * (1 / b ^ 2 - 1 / (b + w) ^ 2) / w)

/-- The uniform zero bins. -/
noncomputable def ubins (α r ℓ : ℝ) (nb : ℕ) : List (ℝ × ℝ × ℝ × ℝ) :=
  (List.range nb).map fun (n : ℕ) =>
    (r + n * ℓ, r + (n + 1) * ℓ, cfac α (ℓ / 2), Real.log (1 + (r + (n + 1 / 2) * ℓ) / 4))

noncomputable def envA (a b w α r ℓ : ℝ) (nb : ℕ) : ℝ :=
  windowIntegral a b w w * cfac α r +
    ((List.range nb).map fun (n : ℕ) => 2 * cfac α (ℓ / 2) * trapezoidFourierEnvelope a b w w (r + n * ℓ)).sum +
    (2 * cfac α (ℓ / 2) / ℓ) * winK2 a b w / (r + (nb - 1) * ℓ)

noncomputable def envB (a b w α r ℓ : ℝ) (nb : ℕ) : ℝ :=
  ((List.range nb).map fun (n : ℕ) => 2 * cfac α (ℓ / 2) * trapezoidFourierEnvelope a b w w (r + n * ℓ) *
      Real.log (1 + (r + (n + 1 / 2) * ℓ) / 4)).sum +
    (2 * cfac α (ℓ / 2) / ℓ) * winK2 a b w *
      ((Real.log (r + (nb - 1) * ℓ) + 1) / (r + (nb - 1) * ℓ) +
        (1 + ℓ / 2) / (2 * (r + (nb - 1) * ℓ) ^ 2))

/-- `Σ_{e^u ≤ p ≤ e^v} 1/p ≤ sqH u v` (`u ≥ 8`): the two `harm.py` branches. -/
noncomputable def sqH (u v : ℝ) : ℝ :=
  Real.log (v / u) + min ((3 / 25 : ℝ) * u * Real.exp (-u / 2) + (3 / 25 : ℝ) * v * Real.exp (-v / 2))
    ((1 / 25 : ℝ) * (u * Real.exp (-u / 2) + v * Real.exp (-v / 2) + (v - u) * (u + 1) * Real.exp (-u / 2)))

/-- Trivial zeros, omitted `p ∣ N`, prime squares and higher prime powers. -/
noncomputable def envExt (a b w bCell : ℝ) : ℝ :=
  windowIntegral a b w w * (Real.exp (-(a - w) / 2) / (1 - Real.exp (-2 * (a - w)))) +
    bCell * (Real.exp (-(a - w) / 2) / (a - w)) +
    (1 / 2 : ℝ) * sqH ((a - w) / 2) ((b + w) / 2) + ppTail (a - w)

lemma ubins_valid {α r ℓ : ℝ} (hr : 0 ≤ r) (hℓ : 0 < ℓ) (nb : ℕ) :
    ∀ b4 ∈ ubins α r ℓ nb, 0 ≤ b4.1 ∧ b4.1 ≤ b4.2.1 ∧
      ValidZeroIntervalCoeff α (b4.2.1 - b4.1) ((b4.1 + b4.2.1) / 2) b4.2.2.1 b4.2.2.2 := by
  intro b4 hb
  obtain ⟨n, -, rfl⟩ := List.mem_map.mp hb
  refine ⟨add_nonneg hr (mul_nonneg (Nat.cast_nonneg _) hℓ.le), by nlinarith, Or.inl ⟨le_of_eq ?_, le_of_eq ?_⟩⟩
  · unfold cfac; congr 3; ring
  · congr 2; ring

lemma ubins_cover {α r ℓ : ℝ} (_hr : 0 ≤ r) (hℓ : 0 < ℓ) (nb : ℕ) :
    ∀ ξ : ℝ, r < ξ → ξ < (r + (nb - 1) * ℓ) + ℓ →
      ∃ b4 ∈ ubins α r ℓ nb, b4.1 ≤ ξ ∧ ξ ≤ b4.2.1 := by
  intro ξ h1 h2
  set n := Nat.floor ((ξ - r) / ℓ)
  have hn1 : (n : ℝ) ≤ (ξ - r) / ℓ := Nat.floor_le (div_nonneg (by linarith) hℓ.le)
  have hn2 : (ξ - r) / ℓ < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlt : (ξ - r) / ℓ < nb := by
    rw [div_lt_iff₀ hℓ]; linarith
  have hn_lt : n < nb := by exact_mod_cast hn1.trans_lt hlt
  refine ⟨_, List.mem_map.mpr ⟨n, List.mem_range.mpr hn_lt, rfl⟩, ?_, ?_⟩
  · have := (le_div_iff₀ hℓ).mp hn1; dsimp only; linarith
  · have := (div_lt_iff₀ hℓ).mp hn2; dsimp only; linarith

theorem env_bound (hGRH : CitedPremises.UpstreamGRHPremise) {a b w bCell : ℝ} (hw : 0 < w)
    (hlo : 0 < a - w) (hab : a ≤ b) (hlo16 : 16 ≤ a - w) {N : ℕ} (hN_pos : 0 < N)
    (hlogN : Real.log (N : ℝ) ≤ bCell)
    {α r ℓ G : ℝ} {nb : ℕ} (hα1 : 1 / 2 < α) (hα2 : α ≤ 5 / 2) (hr : 0 ≤ r) (hℓ : 0 < ℓ)
    (hE : 1 ≤ r + (nb - 1) * ℓ) (hG : clampedGAlpha α ≤ G)
    {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1) (t : ℝ) :
    ‖trapezoidPrimeSum a b w w N ψ t‖ ≤
      (envA a b w α r ℓ nb * G + envB a b w α r ℓ nb + envExt a b w bCell) +
        envA a b w α r ℓ nb * Real.log (f : ℝ) + envA a b w α r ℓ nb * Real.log (4 + |t|) := by
  set E := r + (nb - 1) * ℓ
  have hpsi : ‖trapezoidPsiSum a b w w ψ t‖ ≤
      envA a b w α r ℓ nb * (Real.log (f : ℝ) + clampedGAlpha α + Real.log (4 + |t|)) +
        envB a b w α r ℓ nb +
        windowIntegral a b w w * (Real.exp (-(a - w) / 2) / (1 - Real.exp (-2 * (a - w)))) := by
    refine norm_trapezoidPsiSum_le_of_grh hGRH hw hw hlo hab ψ hprim hψ t _ fun S hS => ?_
    have hz := trapezoidZeroSum_le_of_binPartition hGRH ψ hprim hψ hw hw hlo hab
      (α := α) (r := r) (E := E) (w := ℓ) hα1 hα2 hr hE hℓ (ubins α r ℓ nb)
      (ubins_valid hr hℓ nb) (ubins_cover hr hℓ nb) t S hS
    refine hz.trans (le_of_eq ?_)
    have hm1 : ((ubins α r ℓ nb).map fun b4 => (2 * b4.2.2.1) * trapezoidFourierEnvelope a b w w b4.1) =
        (List.range nb).map fun (n : ℕ) => 2 * cfac α (ℓ / 2) * trapezoidFourierEnvelope a b w w (r + n * ℓ) := by
      simp [ubins, List.map_map]
    have hm2 : ((ubins α r ℓ nb).map fun b4 =>
          (2 * b4.2.2.1) * trapezoidFourierEnvelope a b w w b4.1 * b4.2.2.2) =
        (List.range nb).map fun (n : ℕ) => 2 * cfac α (ℓ / 2) * trapezoidFourierEnvelope a b w w (r + n * ℓ) *
          Real.log (1 + (r + (n + 1 / 2) * ℓ) / 4) := by
      simp [ubins, List.map_map]
    rw [hm1, hm2]
    unfold envA envB winK2 cfac
    ring
  have hsub := norm_trapezoidPrimeSum_sub_psi_le_gen hw hw hlo hab hN_pos hlogN ψ t
  simp only at hsub
  -- prime squares: the `Icc` prime sum over `[lo/2, hi/2]` is at most `winH`
  have hsq : (∑ p ∈ (Finset.Icc 2 (Nat.floor (Real.exp ((b + w) / 2)))).filter
      (fun p : ℕ => p.Prime ∧ (a - w) / 2 ≤ Real.log (p : ℝ)), (1 : ℝ) / (p : ℝ)) ≤
      sqH ((a - w) / 2) ((b + w) / 2) := by
    have hfilt : (Finset.Icc 2 (Nat.floor (Real.exp ((b + w) / 2)))).filter
        (fun p : ℕ => p.Prime ∧ (a - w) / 2 ≤ Real.log (p : ℝ)) =
        (Finset.Icc 2 (Nat.floor (Real.exp ((b + w) / 2)))).filter
        (fun p : ℕ => p.Prime ∧ Real.exp ((a - w) / 2) ≤ (p : ℝ)) := by
      refine Finset.filter_congr fun p hp => ?_
      have hp2 : 2 ≤ p := (Finset.mem_Icc.mp hp).1
      exact and_congr_right fun _ =>
        (Real.le_log_iff_exp_le (by exact_mod_cast (show 0 < p by omega)))
    rw [hfilt]
    have huv : (a - w) / 2 ≤ (b + w) / 2 := by linarith
    have h1 := sumInvPrimesIcc_le_ep_real hGRH (by linarith : (32 / 10 : ℝ) ≤ (a - w) / 2) huv
    have h2 := sumInvPrimesIcc_le_th_real hGRH (by linarith : (8 : ℝ) ≤ (a - w) / 2) huv
    unfold sumInvPrimesIcc at h1 h2
    unfold sqH
    rcases min_choice ((3 / 25 : ℝ) * ((a - w) / 2) * Real.exp (-((a - w) / 2) / 2) +
        (3 / 25 : ℝ) * ((b + w) / 2) * Real.exp (-((b + w) / 2) / 2))
      ((1 / 25 : ℝ) * ((a - w) / 2 * Real.exp (-((a - w) / 2) / 2) +
        (b + w) / 2 * Real.exp (-((b + w) / 2) / 2) +
        ((b + w) / 2 - (a - w) / 2) * ((a - w) / 2 + 1) * Real.exp (-((a - w) / 2) / 2))) with h | h <;>
      rw [h] <;> linarith
  have htri : ‖trapezoidPrimeSum a b w w N ψ t‖ ≤
      ‖trapezoidPsiSum a b w w ψ t‖ + ‖trapezoidPrimeSum a b w w N ψ t - trapezoidPsiSum a b w w ψ t‖ := by
    have h := norm_add_le (trapezoidPsiSum a b w w ψ t)
      (trapezoidPrimeSum a b w w N ψ t - trapezoidPsiSum a b w w ψ t)
    simpa [add_sub_cancel] using h
  have hK2 : 0 ≤ winK2 a b w := by
    have ha : 0 < a := by linarith
    have hb : 0 < b := by linarith
    have h1 : 1 / a ^ 2 ≤ 1 / (a - w) ^ 2 :=
      one_div_le_one_div_of_le (pow_pos hlo 2) (pow_le_pow_left₀ hlo.le (by linarith) 2)
    have h2 : 1 / b ^ 2 ≤ 1 / a ^ 2 :=
      one_div_le_one_div_of_le (pow_pos ha 2) (pow_le_pow_left₀ ha.le hab 2)
    have h3 : 1 / (b + w) ^ 2 ≤ 1 / b ^ 2 :=
      one_div_le_one_div_of_le (pow_pos hb 2) (pow_le_pow_left₀ hb.le (by linarith) 2)
    unfold winK2
    have t1 : 0 ≤ (1 / (a - w) + 1 / a) / w := by positivity
    have t2 : 0 ≤ (1 / b + 1 / (b + w)) / w := by positivity
    have t3 : 0 ≤ (a - w) * (1 / (a - w) ^ 2 - 1 / a ^ 2) / w :=
      div_nonneg (mul_nonneg hlo.le (by linarith)) hw.le
    have t5 : 0 ≤ (b + w) * (1 / b ^ 2 - 1 / (b + w) ^ 2) / w :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) hw.le
    linarith
  have hA_nn : 0 ≤ envA a b w α r ℓ nb := by
    have hα0 : 0 < α := by linarith
    unfold envA
    have h1 := windowIntegral_nonneg hw hw hlo hab (a := a) (b := b)
    have h2 : 0 ≤ ((List.range nb).map fun (n : ℕ) =>
        2 * cfac α (ℓ / 2) * trapezoidFourierEnvelope a b w w (r + n * ℓ)).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨n, -, rfl⟩ := List.mem_map.mp hx
        have := trapezoidFourierEnvelope_nonneg hw hw hlo hab (r + n * ℓ)
        unfold cfac; positivity
    have h3 : 0 ≤ (2 * cfac α (ℓ / 2) / ℓ) * winK2 a b w / (r + (nb - 1) * ℓ) := by
      unfold cfac; have := hK2; apply div_nonneg _ (by linarith); positivity
    have h4 : 0 ≤ windowIntegral a b w w * cfac α r := by unfold cfac; positivity
    linarith
  have hGm := mul_le_mul_of_nonneg_left hG hA_nn
  have hsq2 := mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [mul_add, mul_add] at hpsi
  unfold envExt
  linarith [htri, hpsi, hsub, hsq2, hGm]

end ChenRay.Switched
