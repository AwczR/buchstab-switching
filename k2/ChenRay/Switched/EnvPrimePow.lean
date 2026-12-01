import BuchstabSwitchingK2.FiniteSlabs.CoarseSwitchedPrep

/-!
# Prime-power part of the ramped `s`-prime sum, for any `lo > 0`

Adapted from k2's `norm_trapezoid_primePowers_le_large` / `norm_trapezoidPrimeSum_sub_psi_le_large`
(`CoarseSwitchedPrep`), which need `lo = a - wLo ≥ 300` to make the `k ≥ 3` prime powers
`< 1/(2·10¹⁰)`. Here the `k ≥ 3` part is the explicit `ppTail lo`:

`ppTail lo = Σ_{k=3}^{100} (1/k)(X_k^{-k/2} + X_k^{1-k/2}/(k/2-1)) + 4/2⁵⁰`, `X_k = max(2, e^{lo/k})`,

the same series as `explicit.py`'s `ext_terms` (`≈ (2/3)e^{-lo/6}` for `lo ≥ 60`).
-/

namespace ChenRay.Switched

open BuchstabSwitchingK2 BuchstabSwitchingK2.FiniteSlabs
open scoped BigOperators Classical
open Complex MeasureTheory Set

noncomputable def ppTerm (lo : ℝ) (k : ℕ) : ℝ :=
  (1 / (k : ℝ)) * (max 2 (Real.exp (lo / (k : ℝ))) ^ (-((k : ℝ) / 2)) +
    max 2 (Real.exp (lo / (k : ℝ))) ^ (1 - (k : ℝ) / 2) / ((k : ℝ) / 2 - 1))

noncomputable def ppTail (lo : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc (3 : ℕ) 100, ppTerm lo k + 4 / (2 : ℝ) ^ 50

private lemma sum_Icc_rpow_neg_le_integral_local {m₀ M : ℕ} {α : ℝ} (hm₀ : 1 ≤ m₀) (hα : 1 < α) :
    ∑ m ∈ Finset.Icc m₀ M, ((m : ℝ) ^ (-α)) ≤
      (m₀ : ℝ) ^ (-α) + (m₀ : ℝ) ^ (1 - α) / (α - 1) := by
  by_cases hle : m₀ ≤ M
  · have hstep : ∀ k : ℕ, 1 ≤ k →
        ((k + 1 : ℕ) : ℝ) ^ (-α) ≤ ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), x ^ (-α) := by
      intro k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hmono : ∀ x ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ),
          ((k + 1 : ℕ) : ℝ) ^ (-α) ≤ x ^ (-α) := by
        intro x hx
        rw [Set.uIcc_of_le (by push_cast; linarith)] at hx
        exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hk_pos hx.1) hx.2 (by linarith)
      have hint : IntervalIntegrable (fun x : ℝ => x ^ (-α)) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
        refine ContinuousOn.intervalIntegrable fun x hx => ?_
        rw [Set.uIcc_of_le (by push_cast; linarith)] at hx
        exact (Real.continuousAt_rpow_const x (-α) (Or.inl (lt_of_lt_of_le hk_pos hx.1).ne')).continuousWithinAt
      have hle_int := intervalIntegral.integral_mono_on (by push_cast; linarith)
        intervalIntegrable_const hint (fun x hx => hmono x (by
          rw [Set.uIcc_of_le (by push_cast; linarith)]; exact hx))
      simpa [intervalIntegral.integral_const] using hle_int
    have hsplit : ∑ m ∈ Finset.Icc m₀ M, (m : ℝ) ^ (-α) =
        (m₀ : ℝ) ^ (-α) + ∑ m ∈ Finset.Icc (m₀ + 1) M, (m : ℝ) ^ (-α) := by
      have hm₀_mem : m₀ ∈ Finset.Icc m₀ M := Finset.mem_Icc.mpr ⟨le_rfl, hle⟩
      rw [← Finset.add_sum_erase _ _ hm₀_mem]
      congr 1
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext m; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
    rw [hsplit]
    refine add_le_add le_rfl ?_
    have hsum_int :
        ∑ m ∈ Finset.Icc (m₀ + 1) M, (m : ℝ) ^ (-α) ≤ ∫ x in (m₀ : ℝ)..(M : ℝ), x ^ (-α) := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      clear hle hsplit
      induction d with
      | zero => simp
      | succ d' ihd =>
        have hI : Finset.Icc (m₀ + 1) (m₀ + (d' + 1)) =
            insert (m₀ + (d' + 1)) (Finset.Icc (m₀ + 1) (m₀ + d')) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hn : m₀ + (d' + 1) ∉ Finset.Icc (m₀ + 1) (m₀ + d') := by
          simp only [Finset.mem_Icc]; omega
        rw [hI, Finset.sum_insert hn]
        have hcast1 : ((m₀ + (d' + 1) : ℕ) : ℝ) = (((m₀ + d') + 1 : ℕ) : ℝ) := by push_cast; ring
        have hs1 := hstep (m₀ + d') (by omega)
        have hint1 : IntervalIntegrable (fun x : ℝ => x ^ (-α)) volume (m₀ : ℝ) ((m₀ + d' : ℕ) : ℝ) := by
          refine ContinuousOn.intervalIntegrable fun x hx => ?_
          rw [Set.uIcc_of_le (by exact_mod_cast (by omega : m₀ ≤ m₀ + d'))] at hx
          have hx0 : 0 < x := lt_of_lt_of_le (by exact_mod_cast hm₀ : (0 : ℝ) < (m₀ : ℝ)) hx.1
          exact (Real.continuousAt_rpow_const x (-α) (Or.inl hx0.ne')).continuousWithinAt
        have hint2 : IntervalIntegrable (fun x : ℝ => x ^ (-α)) volume ((m₀ + d' : ℕ) : ℝ) ((m₀ + (d' + 1) : ℕ) : ℝ) := by
          refine ContinuousOn.intervalIntegrable fun x hx => ?_
          rw [Set.uIcc_of_le (by exact_mod_cast (by omega : m₀ + d' ≤ m₀ + (d' + 1)))] at hx
          have hx0 : 0 < x := lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < m₀ + d') : (0 : ℝ) < ((m₀ + d' : ℕ) : ℝ)) hx.1
          exact (Real.continuousAt_rpow_const x (-α) (Or.inl hx0.ne')).continuousWithinAt
        rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
        rw [hcast1]
        linarith
    have hint_eval : ∫ x in (m₀ : ℝ)..(M : ℝ), x ^ (-α) ≤ (m₀ : ℝ) ^ (1 - α) / (α - 1) := by
      have hne : -α ≠ -1 := by linarith
      have h0not : (0 : ℝ) ∉ Set.uIcc (m₀ : ℝ) (M : ℝ) := by
        rw [Set.uIcc_of_le (by exact_mod_cast hle)]; intro h
        have : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast hm₀
        linarith [h.1]
      rw [integral_rpow (Or.inr ⟨hne, h0not⟩)]
      have hM_nn : 0 ≤ (M : ℝ) ^ (-α + 1) := Real.rpow_nonneg (Nat.cast_nonneg M) _
      have heq1 : -α + 1 = 1 - α := by ring
      have heq2 : ((M : ℝ) ^ (1 - α) - (m₀ : ℝ) ^ (1 - α)) / (1 - α) =
          (m₀ : ℝ) ^ (1 - α) / (α - 1) - (M : ℝ) ^ (1 - α) / (α - 1) := by
        have h1 : 1 - α = -(α - 1) := by ring
        rw [h1]; field_simp [(show α - 1 ≠ 0 by linarith)]; ring
      rw [heq1, heq2]
      have : 0 ≤ (M : ℝ) ^ (1 - α) / (α - 1) := div_nonneg (heq1 ▸ hM_nn) (by linarith)
      linarith
    exact hsum_int.trans hint_eval
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    have hm0_nn : 0 ≤ (m₀ : ℝ) := Nat.cast_nonneg _
    exact add_nonneg (Real.rpow_nonneg hm0_nn _) (div_nonneg (Real.rpow_nonneg hm0_nn _) (by linarith))

private lemma norm_trapezoid_primePowers_le_gen {a b wLo wHi : ℝ}
    (hlo : 0 < a - wLo)
    {f : ℕ} (ψ : DirichletCharacter ℂ f) (t : ℝ) :
    let lo := a - wLo
    let hi := b + wHi
    let M : ℕ := Nat.floor (Real.exp hi)
    let term : ℕ → ℂ := fun n =>
      (((ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) *
          trapezoidWindow a b wLo wHi (Real.log (n : ℝ)) : ℝ) : ℂ) *
        ψ (n : ZMod f) * (n : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))
    ‖∑ n ∈ (Finset.Icc 2 M).filter (fun n => ¬ n.Prime), term n‖ ≤
      (1 / 2 : ℝ) *
        (∑ p ∈ (Finset.Icc 2 (Nat.floor (Real.exp (hi / 2)))).filter
            (fun p : ℕ => p.Prime ∧ lo / 2 ≤ Real.log (p : ℝ)), (1 : ℝ) / (p : ℝ)) +
      ppTail lo := by
  intro lo hi M term
  have hlo_pos : 0 < lo := by linarith
  have hterm_norm : ∀ n : ℕ, 2 ≤ n →
      ‖term n‖ ≤ (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) *
        trapezoidWindow a b wLo wHi (Real.log (n : ℝ)) * ((n : ℝ) ^ (-(1 / 2 : ℝ))) := fun n hn => by
    have hn_pos : 0 < n := by omega
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hfac_nn : 0 ≤ (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) *
        trapezoidWindow a b wLo wHi (Real.log (n : ℝ)) :=
      mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hlog_pos.le)
        (trapezoidWindow_nonneg _ _ _ _ _)
    dsimp [term]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hfac_nn,
      Complex.norm_natCast_cpow_of_pos hn_pos]
    have hre : (-((1 / 2 : ℂ) + (t : ℂ) * I)).re = -(1 / 2 : ℝ) := by simp
    rw [hre]
    calc _ ≤ ((ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) *
                trapezoidWindow a b wLo wHi (Real.log (n : ℝ)) * 1) * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ψ.norm_le_one _) hfac_nn)
              (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      _ = _ := by ring
  let S_pp : Finset ℕ := (Finset.Icc 2 M).filter (fun n => IsPrimePow n ∧ ¬ n.Prime ∧ lo < Real.log (n : ℝ))
  have hsum_pp : ∑ n ∈ (Finset.Icc 2 M).filter (fun n => ¬ n.Prime), term n = ∑ n ∈ S_pp, term n := by
    symm
    refine Finset.sum_subset (fun n hn => by
      simp only [S_pp, Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.2.1⟩) fun n hn hnot => ?_
    obtain ⟨hnI, hnp⟩ := Finset.mem_filter.mp hn
    by_cases hpp_n : IsPrimePow n
    · have hle : Real.log (n : ℝ) ≤ lo := by
        by_contra hgt; exact hnot (Finset.mem_filter.mpr ⟨hnI, hpp_n, hnp, not_le.mp hgt⟩)
      dsimp [term]; rw [trapezoidWindow_eq_zero_of_le hle]; simp
    · dsimp [term]; rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp_n]; simp
  rw [hsum_pp]
  let Kmax : ℕ := max 101 M
  let pairSet : Finset (ℕ × ℕ) :=
    (Finset.Icc 2 M ×ˢ Finset.Icc 2 Kmax).filter fun pk => pk.1.Prime ∧ pk.1 ^ pk.2 ∈ S_pp
  have hbij : ∑ n ∈ S_pp, ‖term n‖ ≤ ∑ pk ∈ pairSet, (1 / (pk.2 : ℝ)) * ((pk.1 : ℝ) ^ (-((pk.2 : ℝ) / 2))) := by
    have hmap : S_pp ⊆ pairSet.image (fun pk => pk.1 ^ pk.2) := fun n hn => by
      obtain ⟨hnI, hpp_n, hnp, _⟩ := Finset.mem_filter.mp hn
      rcases (isPrimePow_nat_iff n).mp hpp_n with ⟨p, k, hp, hk0, rfl⟩
      have hk2 : 2 ≤ k := by
        by_contra h
        have hk1 : k = 1 := by omega
        subst hk1
        rw [pow_one] at hnp
        exact hnp hp
      have hpM : p ≤ M := (Nat.le_self_pow (by omega) p).trans (Finset.mem_Icc.mp hnI).2
      have hkM : k ≤ Kmax := le_trans (by
        have h1 : k < 2 ^ k := Nat.lt_two_pow_self
        have h2 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
        have h3 : p ^ k ≤ M := (Finset.mem_Icc.mp hnI).2
        omega) (le_max_right 101 M)
      exact Finset.mem_image.mpr ⟨(p, k), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hpM⟩, Finset.mem_Icc.mpr ⟨hk2, hkM⟩⟩, hp, hn⟩, rfl⟩
    have hinj : ∀ pk₁ ∈ pairSet, ∀ pk₂ ∈ pairSet, pk₁.1 ^ pk₁.2 = pk₂.1 ^ pk₂.2 → pk₁ = pk₂ := by
      intro ⟨p₁, k₁⟩ h1 ⟨p₂, k₂⟩ h2 heq
      have hp1 := (Finset.mem_filter.mp h1).2.1
      have hp2 := (Finset.mem_filter.mp h2).2.1
      have hk1 : 0 < k₁ := by have := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).2).1; omega
      have hk2 : 0 < k₂ := by have := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).2).1; omega
      have hp_eq : p₁ = p₂ := by
        have hdvd : p₁ ∣ p₂ ^ k₂ := heq ▸ dvd_pow_self p₁ hk1.ne'
        exact (Nat.prime_dvd_prime_iff_eq hp1 hp2).mp (hp1.dvd_of_dvd_pow hdvd)
      subst hp_eq
      have hk_eq : k₁ = k₂ := Nat.pow_right_injective hp1.two_le heq
      subst hk_eq; rfl
    have hterm_pk : ∀ pk ∈ pairSet, ‖term (pk.1 ^ pk.2)‖ ≤ (1 / (pk.2 : ℝ)) * ((pk.1 : ℝ) ^ (-((pk.2 : ℝ) / 2))) := by
      intro ⟨p, k⟩ hpk
      have hp := (Finset.mem_filter.mp hpk).2.1
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpk).1).2).1
      have hpk2 : 2 ≤ p ^ k := hp.two_le.trans (Nat.le_self_pow (by omega) p)
      refine (hterm_norm (p ^ k) hpk2).trans ?_
      have hlam : ArithmeticFunction.vonMangoldt (p ^ k) = Real.log (p : ℝ) := by
        rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega), ArithmeticFunction.vonMangoldt_apply_prime hp]
      have hlog_pk : Real.log ((p ^ k : ℕ) : ℝ) = (k : ℝ) * Real.log (p : ℝ) := by
        rw [Nat.cast_pow, Real.log_pow]
      have hlp_ne : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
      have hratio : Real.log (p : ℝ) / ((k : ℝ) * Real.log (p : ℝ)) = 1 / (k : ℝ) := by
        field_simp [hlp_ne]
      rw [hlam, hlog_pk, hratio]
      have hw1 := trapezoidWindow_le_one a b wLo wHi ((k : ℝ) * Real.log (p : ℝ))
      have hrpow : ((p ^ k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = (p : ℝ) ^ (-((k : ℝ) / 2)) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul (Nat.cast_nonneg p)]
        congr 1; ring
      rw [hrpow]
      have h1 : (1 / (k : ℝ)) * trapezoidWindow a b wLo wHi ((k : ℝ) * Real.log (p : ℝ)) ≤ 1 / (k : ℝ) :=
        mul_le_of_le_one_right (by positivity) hw1
      exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (Nat.cast_nonneg p) _)
    calc ∑ n ∈ S_pp, ‖term n‖
        ≤ ∑ n ∈ pairSet.image (fun pk => pk.1 ^ pk.2), ‖term n‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hmap (fun _ _ _ => norm_nonneg _)
      _ = ∑ pk ∈ pairSet, ‖term (pk.1 ^ pk.2)‖ := Finset.sum_image hinj
      _ ≤ ∑ pk ∈ pairSet, (1 / (pk.2 : ℝ)) * ((pk.1 : ℝ) ^ (-((pk.2 : ℝ) / 2))) := Finset.sum_le_sum hterm_pk
  have hpair_split :
      ∑ pk ∈ pairSet, (1 / (pk.2 : ℝ)) * ((pk.1 : ℝ) ^ (-((pk.2 : ℝ) / 2))) =
      (∑ pk ∈ pairSet.filter (fun pk => pk.2 = 2), (1 / (pk.2 : ℝ)) * ((pk.1 : ℝ) ^ (-((pk.2 : ℝ) / 2)))) +
      (∑ pk ∈ pairSet.filter (fun pk => pk.2 ≠ 2), (1 / (pk.2 : ℝ)) * ((pk.1 : ℝ) ^ (-((pk.2 : ℝ) / 2)))) :=
    (Finset.sum_filter_add_sum_filter_not pairSet (fun pk => pk.2 = 2) _).symm
  have hk2_bd :
      ∑ pk ∈ pairSet.filter (fun pk => pk.2 = 2), (1 / (pk.2 : ℝ)) * ((pk.1 : ℝ) ^ (-((pk.2 : ℝ) / 2))) ≤
        (1 / 2 : ℝ) *
          ∑ p ∈ (Finset.Icc 2 (Nat.floor (Real.exp (hi / 2)))).filter (fun p : ℕ => p.Prime ∧ lo / 2 ≤ Real.log (p : ℝ)),
            (1 : ℝ) / (p : ℝ) := by
    let P2 : Finset ℕ := (Finset.Icc 2 (Nat.floor (Real.exp (hi / 2)))).filter (fun p : ℕ => p.Prime ∧ lo / 2 ≤ Real.log (p : ℝ))
    have hsub2 : pairSet.filter (fun pk => pk.2 = 2) ⊆ P2.image (fun p => (p, 2)) := by
      intro ⟨p, k⟩ hpk
      obtain ⟨hpk', rfl⟩ := Finset.mem_filter.mp hpk
      obtain ⟨_, hp, hmemS⟩ := Finset.mem_filter.mp hpk'
      obtain ⟨hI, _, _, hlog_gt⟩ := Finset.mem_filter.mp hmemS
      have hp2_le : (p : ℝ) ^ 2 ≤ Real.exp hi :=
        (by exact_mod_cast (Finset.mem_Icc.mp hI).2 : ((p ^ 2 : ℕ) : ℝ) ≤ (M : ℝ)).trans (Nat.floor_le (Real.exp_pos _).le) |> fun h => by
          simpa [Nat.cast_pow] using h
      have hp_le : p ≤ Nat.floor (Real.exp (hi / 2)) := by
        refine Nat.le_floor ?_
        have hsq : (p : ℝ) ≤ Real.sqrt (Real.exp hi) := by
          rw [← Real.sqrt_sq (Nat.cast_nonneg p)]; exact Real.sqrt_le_sqrt hp2_le
        rwa [← Real.exp_half] at hsq
      have hlog_p : lo / 2 ≤ Real.log (p : ℝ) := by
        rw [Nat.cast_pow, Real.log_pow] at hlog_gt; push_cast at hlog_gt; linarith
      exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hp_le⟩, hp, hlog_p⟩, rfl⟩
    have hstep1 : ∑ pk ∈ pairSet.filter (fun pk => pk.2 = 2), (1 / (pk.2 : ℝ)) * ((pk.1 : ℝ) ^ (-((pk.2 : ℝ) / 2))) ≤
        ∑ pk ∈ P2.image (fun p => (p, (2 : ℕ))), (1 / (pk.2 : ℝ)) * ((pk.1 : ℝ) ^ (-((pk.2 : ℝ) / 2))) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun pk _ _ =>
        mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    have hstep2 : ∑ pk ∈ P2.image (fun p => (p, (2 : ℕ))), (1 / (pk.2 : ℝ)) * ((pk.1 : ℝ) ^ (-((pk.2 : ℝ) / 2))) =
        ∑ p ∈ P2, (1 / ((2 : ℕ) : ℝ)) * ((p : ℝ) ^ (-(((2 : ℕ) : ℝ) / 2))) :=
      Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1)
    have hstep3 : ∑ p ∈ P2, (1 / ((2 : ℕ) : ℝ)) * ((p : ℝ) ^ (-(((2 : ℕ) : ℝ) / 2))) =
        (1 / 2 : ℝ) * ∑ p ∈ P2, (1 : ℝ) / (p : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
      push_cast; norm_num; rw [Real.rpow_neg_one]
    exact hstep1.trans (hstep2.trans hstep3).le
  have hk3_bd :
      ∑ pk ∈ pairSet.filter (fun pk => pk.2 ≠ 2), (1 / (pk.2 : ℝ)) * ((pk.1 : ℝ) ^ (-((pk.2 : ℝ) / 2))) ≤
        ppTail lo := by
    have hgroup :
        ∑ pk ∈ pairSet.filter (fun pk => pk.2 ≠ 2), (1 / (pk.2 : ℝ)) * ((pk.1 : ℝ) ^ (-((pk.2 : ℝ) / 2))) ≤
        ∑ k ∈ Finset.Icc (3 : ℕ) Kmax,
          (1 / (k : ℝ)) * ∑ m ∈ Finset.Icc (max 2 (Nat.ceil (Real.exp (lo / (k : ℝ))))) M,
            (m : ℝ) ^ (-((k : ℝ) / 2)) := by
      have hsub : pairSet.filter (fun pk => pk.2 ≠ 2) ⊆
          (Finset.Icc (3 : ℕ) Kmax).biUnion (fun k => (Finset.Icc (max 2 (Nat.ceil (Real.exp (lo / (k : ℝ))))) M).image (fun m => (m, k))) := by
        intro ⟨p, k⟩ hpk
        obtain ⟨hpk', hne2⟩ := Finset.mem_filter.mp hpk
        obtain ⟨hprod, hp, hmemS⟩ := Finset.mem_filter.mp hpk'
        obtain ⟨hpI, hkI⟩ := Finset.mem_product.mp hprod
        have hk3 : 3 ≤ k := by have := (Finset.mem_Icc.mp hkI).1; omega
        have hkK : k ≤ Kmax := (Finset.mem_Icc.mp hkI).2
        have hlog_gt := (Finset.mem_filter.mp hmemS).2.2.2
        have hp_ge_exp : Real.exp (lo / (k : ℝ)) ≤ (p : ℝ) := by
          have h1 : lo < (k : ℝ) * Real.log (p : ℝ) := by
            rw [Nat.cast_pow, Real.log_pow] at hlog_gt; exact hlog_gt
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          have h2 : lo / (k : ℝ) ≤ Real.log (p : ℝ) := (div_le_iff₀ hk_pos).mpr (by linarith)
          have h3 := Real.exp_le_exp.mpr h2
          rwa [Real.exp_log (Nat.cast_pos.mpr hp.pos)] at h3
        have hp_ceil : Nat.ceil (Real.exp (lo / (k : ℝ))) ≤ p := Nat.ceil_le.mpr hp_ge_exp
        exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk3, hkK⟩,
          Finset.mem_image.mpr ⟨p, Finset.mem_Icc.mpr ⟨max_le hp.two_le hp_ceil, (Finset.mem_Icc.mp hpI).2⟩, rfl⟩⟩
      have hdisj : Set.PairwiseDisjoint (Finset.Icc (3 : ℕ) Kmax : Set ℕ)
          (fun k => (Finset.Icc (max 2 (Nat.ceil (Real.exp (lo / (k : ℝ))))) M).image (fun m => (m, k))) := by
        intro k₁ _ k₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro pk h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).2.symm
      calc ∑ pk ∈ pairSet.filter (fun pk => pk.2 ≠ 2), (1 / (pk.2 : ℝ)) * ((pk.1 : ℝ) ^ (-((pk.2 : ℝ) / 2)))
          ≤ ∑ pk ∈ (Finset.Icc (3 : ℕ) Kmax).biUnion (fun k => (Finset.Icc (max 2 (Nat.ceil (Real.exp (lo / (k : ℝ))))) M).image (fun m => (m, k))),
              (1 / (pk.2 : ℝ)) * ((pk.1 : ℝ) ^ (-((pk.2 : ℝ) / 2))) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ =>
              mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        _ = ∑ k ∈ Finset.Icc (3 : ℕ) Kmax,
              ∑ pk ∈ (Finset.Icc (max 2 (Nat.ceil (Real.exp (lo / (k : ℝ))))) M).image (fun m => (m, k)),
                (1 / (pk.2 : ℝ)) * ((pk.1 : ℝ) ^ (-((pk.2 : ℝ) / 2))) := Finset.sum_biUnion hdisj
        _ = ∑ k ∈ Finset.Icc (3 : ℕ) Kmax,
              (1 / (k : ℝ)) * ∑ m ∈ Finset.Icc (max 2 (Nat.ceil (Real.exp (lo / (k : ℝ))))) M,
                (m : ℝ) ^ (-((k : ℝ) / 2)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1), Finset.mul_sum]
    have hK_split : Finset.Icc (3 : ℕ) Kmax = Finset.Icc (3 : ℕ) 100 ∪ Finset.Icc (101 : ℕ) Kmax := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]
      have hK101 : 101 ≤ Kmax := le_max_left 101 M; omega
    have hK_disj : Disjoint (Finset.Icc (3 : ℕ) 100) (Finset.Icc (101 : ℕ) Kmax) := by
      rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    have hlow : ∑ k ∈ Finset.Icc (3 : ℕ) 100,
        (1 / (k : ℝ)) * ∑ m ∈ Finset.Icc (max 2 (Nat.ceil (Real.exp (lo / (k : ℝ))))) M, (m : ℝ) ^ (-((k : ℝ) / 2)) ≤
        ∑ k ∈ Finset.Icc (3 : ℕ) 100, ppTerm lo k := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk3R : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
      have hα : (1 : ℝ) < (k : ℝ) / 2 := by linarith
      set m₀ := max 2 (Nat.ceil (Real.exp (lo / (k : ℝ))))
      have hm0_1 : 1 ≤ m₀ := le_trans (by decide) (le_max_left _ _)
      set X := max 2 (Real.exp (lo / (k : ℝ)))
      have hX_pos : 0 < X := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      have hm0_ge : X ≤ (m₀ : ℝ) := by
        refine max_le ?_ ?_
        · exact_mod_cast le_max_left 2 _
        · exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
      have hint := sum_Icc_rpow_neg_le_integral_local (M := M) hm0_1 hα
      have h1 : (m₀ : ℝ) ^ (-((k : ℝ) / 2)) ≤ X ^ (-((k : ℝ) / 2)) :=
        Real.rpow_le_rpow_of_nonpos hX_pos hm0_ge (by linarith)
      have h2 : (m₀ : ℝ) ^ (1 - (k : ℝ) / 2) ≤ X ^ (1 - (k : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos hX_pos hm0_ge (by linarith)
      have h3 : (m₀ : ℝ) ^ (1 - (k : ℝ) / 2) / ((k : ℝ) / 2 - 1) ≤ X ^ (1 - (k : ℝ) / 2) / ((k : ℝ) / 2 - 1) :=
        div_le_div_of_nonneg_right h2 (by linarith)
      unfold ppTerm
      exact mul_le_mul_of_nonneg_left (hint.trans (by linarith)) (by positivity)
    have hhigh : ∑ k ∈ Finset.Icc (101 : ℕ) Kmax,
        (1 / (k : ℝ)) * ∑ m ∈ Finset.Icc (max 2 (Nat.ceil (Real.exp (lo / (k : ℝ))))) M, (m : ℝ) ^ (-((k : ℝ) / 2)) ≤
        4 / (2 : ℝ) ^ 50 := by
      set r : ℝ := (Real.sqrt 2)⁻¹
      have hr_pos : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
      have hr_le : r ≤ 3 / 4 := by
        dsimp [r]; rw [inv_le_comm₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
        have : (4 / 3 : ℝ) ^ 2 ≤ 2 := by norm_num
        calc (3 / 4 : ℝ)⁻¹ = 4 / 3 := by norm_num
          _ = Real.sqrt ((4 / 3 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt this
      have hpt : ∀ k ∈ Finset.Icc (101 : ℕ) Kmax,
          (1 / (k : ℝ)) * ∑ m ∈ Finset.Icc (max 2 (Nat.ceil (Real.exp (lo / (k : ℝ))))) M, (m : ℝ) ^ (-((k : ℝ) / 2)) ≤
            r ^ k := fun k hk => by
        have hk101 : 101 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkR : (101 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk101
        have hsub_m : Finset.Icc (max 2 (Nat.ceil (Real.exp (lo / (k : ℝ))))) M ⊆ Finset.Icc 2 M := fun m hm =>
          Finset.mem_Icc.mpr ⟨(le_max_left 2 _).trans (Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2⟩
        have h1 : (∑ m ∈ Finset.Icc (max 2 (Nat.ceil (Real.exp (lo / (k : ℝ))))) M, (m : ℝ) ^ (-((k : ℝ) / 2))) ≤
            ∑ m ∈ Finset.Icc 2 M, (m : ℝ) ^ (-((k : ℝ) / 2)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_m (fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
        have h2 := sum_Icc_rpow_neg_le_integral_local (m₀ := 2) (M := M) (α := (k : ℝ) / 2) (by decide) (by linarith)
        have hpow2 : ((2 : ℕ) : ℝ) ^ (-((k : ℝ) / 2)) = r ^ k := by
          push_cast; dsimp [r]
          rw [inv_pow, Real.rpow_neg (by norm_num), inv_inj,
            ← Real.rpow_natCast (Real.sqrt 2) k, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
          congr 1; ring
        have hpow2b : ((2 : ℕ) : ℝ) ^ (1 - (k : ℝ) / 2) = 2 * r ^ k := by
          rw [show 1 - (k : ℝ) / 2 = 1 + -((k : ℝ) / 2) by ring, Real.rpow_add (by norm_num),
            Real.rpow_one, hpow2]; push_cast; ring
        have hden : (1 : ℝ) ≤ (k : ℝ) / 2 - 1 := by linarith
        have hsum_le : ∑ m ∈ Finset.Icc 2 M, (m : ℝ) ^ (-((k : ℝ) / 2)) ≤ 3 * r ^ k := by
          rw [hpow2, hpow2b] at h2
          have : (2 * r ^ k) / ((k : ℝ) / 2 - 1) ≤ 2 * r ^ k := div_le_self (by positivity) hden
          linarith
        have h3k : (1 / (k : ℝ)) * (3 * r ^ k) ≤ r ^ k := by
          have hle1 : 3 / (k : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          calc (1 / (k : ℝ)) * (3 * r ^ k) = (3 / (k : ℝ)) * r ^ k := by ring
            _ ≤ 1 * r ^ k := mul_le_mul_of_nonneg_right hle1 (pow_nonneg hr_pos.le k)
            _ = r ^ k := one_mul _
        exact (mul_le_mul_of_nonneg_left (h1.trans hsum_le) (by positivity)).trans h3k
      have hgeom : ∑ k ∈ Finset.Icc (101 : ℕ) Kmax, r ^ k ≤ r ^ 100 / (1 - r) := by
        have hsub_r : Finset.Icc (101 : ℕ) Kmax ⊆ Finset.Ico 100 (Kmax + 1) := fun k hk => by
          simp only [Finset.mem_Icc, Finset.mem_Ico] at hk ⊢; omega
        have h1 : ∑ k ∈ Finset.Icc (101 : ℕ) Kmax, r ^ k ≤ ∑ k ∈ Finset.Ico 100 (Kmax + 1), r ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_r (fun k _ _ => pow_nonneg hr_pos.le k)
        have hK100 : 100 ≤ Kmax + 1 := by have := le_max_left 101 M; omega
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hK100
        rw [hd] at h1
        have hshift : ∑ k ∈ Finset.Ico 100 (100 + d), r ^ k = r ^ 100 * ∑ i ∈ Finset.range d, r ^ i := by
          rw [Finset.mul_sum]
          refine Finset.sum_nbij (fun k => k - 100) ?_ ?_ ?_ ?_
          · intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
          · intro a ha b hb hab; simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb; dsimp only at hab; omega
          · intro i hi; simp only [Finset.mem_coe, Finset.mem_range] at hi
            exact ⟨100 + i, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
          · intro k hk; simp only [Finset.mem_Ico] at hk
            rw [← pow_add, Nat.add_sub_cancel' hk.1]
        rw [hshift, geom_sum_eq (by linarith : r ≠ 1)] at h1
        have hfrac : (r ^ d - 1) / (r - 1) ≤ 1 / (1 - r) := by
          have heq : (r ^ d - 1) / (r - 1) = (1 - r ^ d) / (1 - r) := by
            have hne : 1 - r ≠ 0 := by linarith
            have hne' : r - 1 ≠ 0 := by linarith
            field_simp [hne, hne']; ring
          rw [heq]
          exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le d]) (by linarith)
        exact h1.trans (by
          calc r ^ 100 * ((r ^ d - 1) / (r - 1)) ≤ r ^ 100 * (1 / (1 - r)) :=
                mul_le_mul_of_nonneg_left hfrac (pow_nonneg hr_pos.le 100)
            _ = r ^ 100 / (1 - r) := by ring)
      have hr100 : r ^ 100 = 1 / (2 : ℝ) ^ 50 := by
        dsimp [r]; rw [inv_pow, one_div, inv_inj]
        rw [show (100 : ℕ) = 2 * 50 by decide, pow_mul, Real.sq_sqrt (by norm_num)]
      have hfin : r ^ 100 / (1 - r) ≤ 4 / (2 : ℝ) ^ 50 := by
        rw [hr100]
        calc (1 / (2 : ℝ) ^ 50) / (1 - r) ≤ (1 / (2 : ℝ) ^ 50) / (1 / 4 : ℝ) :=
              div_le_div₀ (by positivity) le_rfl (by norm_num) (by linarith)
          _ = 4 / (2 : ℝ) ^ 50 := by ring
      exact (Finset.sum_le_sum hpt).trans (hgeom.trans hfin)
    rw [hK_split, Finset.sum_union hK_disj] at hgroup
    unfold ppTail
    linarith only [hgroup, hlow, hhigh]
  exact (norm_sum_le _ _).trans (hbij.trans (by linarith only [hpair_split, hk2_bd, hk3_bd]))

/-- Prime sum minus `Λ/log` sum: omitted `p ∣ N`, squares of primes, and `ppTail lo`. -/
theorem norm_trapezoidPrimeSum_sub_psi_le_gen {a b wLo wHi bCell : ℝ}
    (hwLo : 0 < wLo) (hwHi : 0 < wHi) (hlo : 0 < a - wLo) (hab : a ≤ b)
    {N : ℕ} (hN_pos : 0 < N) (hlogN : Real.log (N : ℝ) ≤ bCell)
    {f : ℕ} (ψ : DirichletCharacter ℂ f) (t : ℝ) :
    let lo := a - wLo
    let hi := b + wHi
    ‖trapezoidPrimeSum a b wLo wHi N ψ t - trapezoidPsiSum a b wLo wHi ψ t‖ ≤
      bCell * (Real.exp (-lo / 2) / lo) +
      (1 / 2 : ℝ) *
        (∑ p ∈ (Finset.Icc 2 (Nat.floor (Real.exp (hi / 2)))).filter
            (fun p : ℕ => p.Prime ∧ lo / 2 ≤ Real.log (p : ℝ)), (1 : ℝ) / (p : ℝ)) +
      ppTail lo := by
  intro lo hi
  set M : ℕ := Nat.floor (Real.exp hi)
  have hlo_pos : 0 < lo := by linarith
  have hhi_ge_lo : lo ≤ hi := by dsimp [lo, hi]; linarith
  let term : ℕ → ℂ := fun n =>
    (((ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) *
        trapezoidWindow a b wLo wHi (Real.log (n : ℝ)) : ℝ) : ℂ) *
      ψ (n : ZMod f) * (n : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))
  have hprime_eq :
      trapezoidPrimeSum a b wLo wHi N ψ t =
      ∑ p ∈ (Finset.Icc 2 M).filter (fun p => p.Prime ∧ ¬ p ∣ N), term p := by
    unfold trapezoidPrimeSum
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2.1
    have hlog_ne : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp_pr.one_lt)).ne'
    dsimp [term]
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp_pr, div_self hlog_ne, one_mul]
  have hdiff_eq :
      trapezoidPsiSum a b wLo wHi ψ t - trapezoidPrimeSum a b wLo wHi N ψ t =
      (∑ p ∈ (Finset.Icc 2 M).filter (fun p => p.Prime ∧ p ∣ N), term p) +
      (∑ n ∈ (Finset.Icc 2 M).filter (fun n => ¬ n.Prime), term n) := by
    rw [hprime_eq]; unfold trapezoidPsiSum
    change (∑ n ∈ Finset.Icc 2 M, term n) - ∑ p ∈ (Finset.Icc 2 M).filter (fun p => p.Prime ∧ ¬ p ∣ N), term p = _
    have hsplit1 := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 2 M) (fun n => n.Prime) term).symm
    have hsplit2 := (Finset.sum_filter_add_sum_filter_not ((Finset.Icc 2 M).filter Nat.Prime) (fun p => ¬ p ∣ N) term).symm
    have hf1 : ((Finset.Icc 2 M).filter Nat.Prime).filter (fun p => ¬ p ∣ N) =
        (Finset.Icc 2 M).filter (fun p => p.Prime ∧ ¬ p ∣ N) := by ext p; simp [and_assoc]
    have hf2 : ((Finset.Icc 2 M).filter Nat.Prime).filter (fun p => ¬ ¬ p ∣ N) =
        (Finset.Icc 2 M).filter (fun p => p.Prime ∧ p ∣ N) := by ext p; simp [and_assoc]
    rw [hf1, hf2] at hsplit2; rw [hsplit1, hsplit2]; ring
  rw [norm_sub_rev, hdiff_eq]
  have hterm_norm : ∀ n : ℕ, 2 ≤ n →
      ‖term n‖ ≤ (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) *
        trapezoidWindow a b wLo wHi (Real.log (n : ℝ)) * ((n : ℝ) ^ (-(1 / 2 : ℝ))) := fun n hn => by
    have hn_pos : 0 < n := by omega
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hfac_nn : 0 ≤ (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) *
        trapezoidWindow a b wLo wHi (Real.log (n : ℝ)) :=
      mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hlog_pos.le)
        (trapezoidWindow_nonneg _ _ _ _ _)
    dsimp [term]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hfac_nn,
      Complex.norm_natCast_cpow_of_pos hn_pos]
    have hre : (-((1 / 2 : ℂ) + (t : ℂ) * I)).re = -(1 / 2 : ℝ) := by simp
    rw [hre]
    calc _ ≤ ((ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) *
                trapezoidWindow a b wLo wHi (Real.log (n : ℝ)) * 1) * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ψ.norm_le_one _) hfac_nn)
              (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      _ = _ := by ring
  -- Part 1: Omitted primes `p ∣ N`
  have homit : ‖∑ p ∈ (Finset.Icc 2 M).filter (fun p => p.Prime ∧ p ∣ N), term p‖ ≤
      bCell * (Real.exp (-lo / 2) / lo) := by
    set S_om := (Finset.Icc 2 M).filter (fun p => p.Prime ∧ p ∣ N ∧ lo < Real.log (p : ℝ))
    have hsum_eq : ∑ p ∈ (Finset.Icc 2 M).filter (fun p => p.Prime ∧ p ∣ N), term p = ∑ p ∈ S_om, term p := by
      symm
      refine Finset.sum_subset (fun p hp => by
        simp only [S_om, Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1, hp.2.2.1⟩) fun p hp hnot => ?_
      have hle : Real.log (p : ℝ) ≤ lo := by
        by_contra hgt
        exact hnot (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,
          (Finset.mem_filter.mp hp).2.1, (Finset.mem_filter.mp hp).2.2, not_le.mp hgt⟩)
      dsimp [term]; rw [trapezoidWindow_eq_zero_of_le hle]; simp
    rw [hsum_eq]
    have hprod_dvd : (∏ p ∈ S_om, p) ∣ N := by
      have haux : ∀ T : Finset ℕ, T ⊆ S_om → (∏ p ∈ T, p) ∣ N := by
        intro T hT
        induction T using Finset.induction_on with
        | empty => simp
        | @insert p T hpT ih =>
          rw [Finset.prod_insert hpT]
          have hpS := hT (Finset.mem_insert_self p T)
          have hT' : T ⊆ S_om := fun q hq => hT (Finset.mem_insert_of_mem hq)
          have hcop : Nat.Coprime p (∏ q ∈ T, q) :=
            Nat.Coprime.prod_right fun q hq =>
              (Nat.coprime_primes (Finset.mem_filter.mp hpS).2.1
                (Finset.mem_filter.mp (hT' hq)).2.1).mpr (fun h => hpT (h ▸ hq))
          exact hcop.mul_dvd_of_dvd_of_dvd (Finset.mem_filter.mp hpS).2.2.1 (ih hT')
      exact haux S_om (Finset.Subset.refl _)
    have hcard_om : (S_om.card : ℝ) ≤ bCell / lo := by
      rw [le_div_iff₀ hlo_pos]
      have hprod_le : ((∏ p ∈ S_om, p : ℕ) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast Nat.le_of_dvd hN_pos hprod_dvd
      have hexp_le : (Real.exp lo) ^ S_om.card ≤ ((∏ p ∈ S_om, p : ℕ) : ℝ) := by
        rw [Nat.cast_prod]
        have haux : ∀ T : Finset ℕ, (∀ p ∈ T, Real.exp lo ≤ (p : ℝ)) → (Real.exp lo) ^ T.card ≤ ∏ p ∈ T, (p : ℝ) := by
          intro T
          induction T using Finset.induction_on with
          | empty => intro _; simp
          | @insert p T hpT ih =>
            intro hall
            rw [Finset.card_insert_of_notMem hpT, pow_succ', Finset.prod_insert hpT]
            exact mul_le_mul (hall p (Finset.mem_insert_self p T))
              (ih fun q hq => hall q (Finset.mem_insert_of_mem hq))
              (pow_nonneg (Real.exp_pos lo).le _) (Nat.cast_nonneg p)
        refine haux S_om fun p hp => ?_
        have hlt := (Finset.mem_filter.mp hp).2.2.2
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Finset.mem_filter.mp hp).2.1.pos
        have := Real.exp_le_exp.mpr hlt.le
        rwa [Real.exp_log hp_pos] at this
      have hlog := Real.log_le_log (pow_pos (Real.exp_pos lo) S_om.card) (hexp_le.trans hprod_le)
      rw [Real.log_pow, Real.log_exp] at hlog; linarith
    calc ‖∑ p ∈ S_om, term p‖ ≤ ∑ p ∈ S_om, ‖term p‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ S_om, Real.exp (-lo / 2) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp_pr := (Finset.mem_filter.mp hp).2.1
          have hlog_gt := (Finset.mem_filter.mp hp).2.2.2
          have hlog_ne : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp_pr.one_lt)).ne'
          refine (hterm_norm p hp_pr.two_le).trans ?_
          rw [ArithmeticFunction.vonMangoldt_apply_prime hp_pr, div_self hlog_ne, one_mul]
          have hw1 := trapezoidWindow_le_one a b wLo wHi (Real.log (p : ℝ))
          have hp_rpow : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ Real.exp (-lo / 2) := by
            rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr hp_pr.pos)]
            exact Real.exp_le_exp.mpr (by linarith)
          exact (mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg p) _) hw1).trans hp_rpow
      _ = (S_om.card : ℝ) * Real.exp (-lo / 2) := by simp
      _ ≤ (bCell / lo) * Real.exp (-lo / 2) := mul_le_mul_of_nonneg_right hcard_om (Real.exp_pos _).le
      _ = bCell * (Real.exp (-lo / 2) / lo) := by ring
  have hpp := norm_trapezoid_primePowers_le_gen (b := b) (wHi := wHi) hlo ψ t
  exact (norm_add_le _ _).trans (by linarith only [homit, hpp])

end ChenRay.Switched
