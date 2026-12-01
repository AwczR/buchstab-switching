import BuchstabSwitchingK2.FiniteSlabs.CoarseSwitchedRem

/-!
# Character `L²` bound for a prime window, from a harmonic-sum bound

k2's `window_char_l2_bound` with its harmonic input (`harmonicsHiU`, valid for `log p ≥ 60`)
replaced by a hypothesis `Σ_{p ∈ P} 1/p ≤ H`. For odd squarefree `d`,

`√((1/φ(d)) Σ_{χ ≠ 1 mod d} |Σ_{p ∈ P} χ(p) p^{-1/2-it}|²) ≤ √H + √(H P₂ / 2) / √d`

when every `p ∈ P` is an odd prime `≤ P₂`. The proof is k2's (via `mixed_char_l2_bound` and
`odd_prime_2g_spacing_bound`).
-/

namespace ChenRay.Switched

open BuchstabSwitchingK2.FiniteSlabs
open scoped BigOperators Classical
open Complex MeasureTheory Set

private lemma totient_prod_primes_c (U : Finset ℕ) (hU : ∀ ℓ ∈ U, ℓ.Prime) :
    (Nat.totient (∏ ℓ ∈ U, ℓ) : ℝ) = ∏ ℓ ∈ U, ((ℓ : ℝ) - 1) := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    have hp_pr : p.Prime := hU p (Finset.mem_insert_self p s)
    have hs_pr : ∀ ℓ ∈ s, ℓ.Prime := fun ℓ hℓ => hU ℓ (Finset.mem_insert_of_mem hℓ)
    have hcop : Nat.Coprime p (∏ ℓ ∈ s, ℓ) :=
      Nat.Coprime.prod_right fun ℓ hℓ =>
        (Nat.coprime_primes hp_pr (hs_pr ℓ hℓ)).mpr (fun heq => hp (heq ▸ hℓ))
    rw [Finset.prod_insert hp, Nat.totient_mul hcop, Nat.totient_prime hp_pr,
      Nat.cast_mul, ih hs_pr, Finset.prod_insert hp, Nat.cast_sub hp_pr.one_le, Nat.cast_one]

theorem win_char_l2 {P : Finset ℕ} {d : ℕ} [NeZero d] {H P₂ : ℝ}
    (hd_odd : Odd d) (hd_sqf : Squarefree d)
    (hP_sub : ∀ p ∈ P, p.Prime ∧ 2 < p ∧ (p : ℝ) ≤ P₂) (hP2_pos : 0 < P₂)
    (hH : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ≤ H) (t : ℝ) :
    Real.sqrt ((1 / (Nat.totient d : ℝ)) *
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
        ‖∑ p ∈ P, χ (p : ZMod d) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ ^ 2) ≤
      Real.sqrt H + Real.sqrt (H * P₂ / 2) / Real.sqrt (d : ℝ) := by
  have hd_pos : 0 < d := NeZero.pos d
  set M_diag : ℝ := H
  set M_off : ℝ := M_diag * P₂ / 2
  have hMd_nn : 0 ≤ M_diag :=
    (Finset.sum_nonneg fun p hp => by have := (hP_sub p hp).1.pos; positivity).trans hH
  have hMo_nn : 0 ≤ M_off := by positivity
  set P' := P.filter (fun p => ¬ p ∣ d)
  have hP'_pos : ∀ p ∈ P', 0 < p := fun p hp => (hP_sub p (Finset.mem_filter.mp hp).1).1.pos
  have hP'_odd : ∀ p ∈ P', Odd p := fun p hp => by
    have h1 := hP_sub p (Finset.mem_filter.mp hp).1
    exact h1.1.odd_of_ne_two (by omega)
  have hP'_le : ∀ p ∈ P', (p : ℝ) ≤ P₂ := fun p hp => (hP_sub p (Finset.mem_filter.mp hp).1).2.2
  have hDt_pr : ∀ ℓ ∈ d.primeFactors, ℓ.Prime := fun ℓ hℓ => Nat.prime_of_mem_primeFactors hℓ
  have hDt3 : ∀ ℓ ∈ d.primeFactors, 3 ≤ ℓ := fun ℓ hℓ => by
    have hpr := Nat.prime_of_mem_primeFactors hℓ
    have hdvd := Nat.dvd_of_mem_primeFactors hℓ
    have hne2 : ℓ ≠ 2 := fun h2 => by
      subst h2; exact (Nat.not_even_iff_odd.mpr hd_odd) (even_iff_two_dvd.mpr hdvd)
    have := hpr.two_le; omega
  have hprod_Dt : ∏ ℓ ∈ d.primeFactors, ℓ = d := Nat.prod_primeFactors_of_squarefree hd_sqf
  have hP'_cop : ∀ p ∈ P', Nat.Coprime p ((∏ ℓ ∈ (∅ : Finset ℕ), ℓ) * (∏ ℓ ∈ d.primeFactors, ℓ)) := fun p hp => by
    rw [Finset.prod_empty, one_mul, hprod_Dt]
    exact (hP_sub p (Finset.mem_filter.mp hp).1).1.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hp).2
  have hdiag : ∑ p ∈ P', (1 : ℝ) ^ 2 / (p : ℝ) ≤ M_diag := by
    simp only [one_pow]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ => by
      have := (hP_sub p hp).1.pos; positivity).trans hH
  have hoff : ∀ G ∈ (∅ : Finset ℕ).powerset,
      ∑ p ∈ P', ∑ q ∈ P'.filter (fun q => q ≠ p ∧ ((∏ ℓ ∈ G, ℓ) * (∏ ℓ ∈ d.primeFactors, ℓ)) ∣ Int.natAbs ((p : ℤ) - (q : ℤ))),
          (1 : ℝ) * 1 / Real.sqrt ((p : ℝ) * (q : ℝ)) ≤
        M_off / ((∏ ℓ ∈ G, (ℓ : ℝ)) * (∏ ℓ ∈ d.primeFactors, (ℓ : ℝ))) := by
    intro G hG
    have hG_eq : G = ∅ := Finset.mem_powerset.mp hG |> Finset.subset_empty.mp
    subst hG_eq
    simp only [Finset.prod_empty, one_mul]
    rw [hprod_Dt]
    have hcast_prod : (∏ ℓ ∈ d.primeFactors, (ℓ : ℝ)) = (d : ℝ) := by
      rw [← Nat.cast_prod, hprod_Dt]
    rw [hcast_prod]
    have hsp := odd_prime_2g_spacing_bound P' (P₂ := P₂) (g := d) hd_pos hd_odd
      hP'_odd hP'_pos hP'_le (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) (fun _ _ => le_rfl)
    have hsp' :
        ∑ p ∈ P', ∑ q ∈ P'.filter (fun q => q ≠ p ∧ d ∣ Int.natAbs ((p : ℤ) - (q : ℤ))),
            (1 : ℝ) / Real.sqrt ((p : ℝ) * (q : ℝ)) ≤
          (1 / (d : ℝ)) * (2 * ∑ p ∈ P', (Real.sqrt (P₂ / (p : ℝ)) - 1)) := by
      simpa only [one_mul] using hsp
    refine hsp'.trans ?_
    rw [one_div_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg d)
    have hsum_pk : 2 * ∑ p ∈ P', (Real.sqrt (P₂ / (p : ℝ)) - 1) ≤ M_off := by
      have hle_sum : ∑ p ∈ P', (Real.sqrt (P₂ / (p : ℝ)) - 1) ≤ (P₂ / 4) * ∑ p ∈ P', (1 : ℝ) / (p : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun p hp => ?_
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (hP'_pos p hp)
        have hpk := spacing_peak_identity_and_bound hp_pos (hP'_le p hp)
        rw [hpk.1]
        calc (P₂ / (p : ℝ)) * (Real.exp ((Real.log (p : ℝ) - Real.log P₂) / 2) - Real.exp (Real.log (p : ℝ) - Real.log P₂))
            ≤ (P₂ / (p : ℝ)) * (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left hpk.2 (div_nonneg hP2_pos.le hp_pos.le)
          _ = (P₂ / 4) * (1 / (p : ℝ)) := by ring
      have hsum_inv : ∑ p ∈ P', (1 : ℝ) / (p : ℝ) ≤ M_diag := by simpa using hdiag
      calc 2 * ∑ p ∈ P', (Real.sqrt (P₂ / (p : ℝ)) - 1)
          ≤ 2 * ((P₂ / 4) * ∑ p ∈ P', (1 : ℝ) / (p : ℝ)) := mul_le_mul_of_nonneg_left hle_sum (by norm_num)
        _ ≤ 2 * ((P₂ / 4) * M_diag) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_inv (by positivity)) (by norm_num)
        _ = M_off := by dsimp [M_off]; ring
    exact hsum_pk
  -- Invoke `mixed_char_l2_bound (prim := false) (U_h := ∅) (D_t := d.primeFactors)`!
  have hmix := (mixed_char_l2_bound false ∅ d.primeFactors
    (fun _ h => by simp at h) (fun _ h => by simp at h)
    hDt_pr hDt3 (Finset.disjoint_empty_left _)
    P' hP'_pos hP'_cop (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
    M_diag M_off hMd_nn hMo_nn hdiag hoff t).2
  have htot_d : (Nat.totient d : ℝ) = ∏ ℓ ∈ d.primeFactors, ((ℓ : ℝ) - 1) := by
    have := totient_prod_primes_c d.primeFactors hDt_pr
    rwa [hprod_Dt] at this
  have hsum_P_eq : ∀ χ : DirichletCharacter ℂ d,
      (∑ p ∈ P, χ (p : ZMod d) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) =
      primeCharSum P' (fun _ => 1) χ t := fun χ => by
    unfold primeCharSum
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p hp => ?_
    by_cases hdvd : p ∣ d
    · have hnu : ¬ IsUnit (p : ZMod d) := by
        rw [ZMod.isUnit_iff_coprime]
        intro hcop
        have h1 := Nat.dvd_gcd (dvd_refl p) hdvd
        rw [hcop.gcd_eq_one] at h1
        exact (hP_sub p hp).1.ne_one (Nat.eq_one_of_dvd_one h1)
      simp [hdvd, MulChar.map_nonunit χ hnu]
    · simp [hdvd]
  have hprim1 : (1 : DirichletCharacter ℂ 1).IsPrimitive :=
    Nat.eq_one_of_dvd_one (1 : DirichletCharacter ℂ 1).conductor_dvd_level
  have h1_mem : (1 : DirichletCharacter ℂ 1) ∈
      (Finset.univ : Finset (DirichletCharacter ℂ 1)).filter (·.IsPrimitive) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprim1⟩
  have hchar_eq_1 : ∀ χ : DirichletCharacter ℂ (∏ ℓ ∈ d.primeFactors, ℓ),
      primeCharSum P' (fun _ => 1) (coprimeDirichletCharMul (1 : DirichletCharacter ℂ 1) χ) t =
      primeCharSum P' (fun _ => 1) χ t := fun χ => by
    unfold primeCharSum
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp1 : Nat.Coprime p 1 := Nat.coprime_one_right _
    have hpd1 : Nat.Coprime p (1 * ∏ ℓ ∈ d.primeFactors, ℓ) := by
      simpa only [Finset.prod_empty] using hP'_cop p hp
    have hev := coprimeDirichletCharMul_eval_nat (1 : DirichletCharacter ℂ 1) χ hpd1
    have h1ev : (1 : DirichletCharacter ℂ 1) (p : ZMod 1) = 1 := by
      rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime p 1).mpr hp1)]
    rw [hev, h1ev, one_mul]
  have havg_le_mix :
      (1 / (Nat.totient d : ℝ)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
          ‖∑ p ∈ P, χ (p : ZMod d) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ ^ 2 ≤
      (1 / ((∏ ℓ ∈ (∅ : Finset ℕ), ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ d.primeFactors, ((ℓ : ℝ) - 1)))) *
        ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ (∅ : Finset ℕ), ℓ))).filter (·.IsPrimitive),
          ∑ χ_t : DirichletCharacter ℂ (∏ ℓ ∈ d.primeFactors, ℓ),
            ‖primeCharSum P' (fun _ => 1) (coprimeDirichletCharMul ψ_h χ_t) t‖ ^ 2 := by
    have hsub_all :
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
          ‖∑ p ∈ P, χ (p : ZMod d) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ ^ 2 ≤
        ∑ χ : DirichletCharacter ℂ d, ‖primeCharSum P' (fun _ => 1) χ t‖ ^ 2 := by
      simp_rw [hsum_P_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
    have hinner_ge :
        ∑ χ_t : DirichletCharacter ℂ (∏ ℓ ∈ d.primeFactors, ℓ),
          ‖primeCharSum P' (fun _ => 1) χ_t t‖ ^ 2 ≤
        ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ 1)).filter (·.IsPrimitive),
          ∑ χ_t : DirichletCharacter ℂ (∏ ℓ ∈ d.primeFactors, ℓ),
            ‖primeCharSum P' (fun _ => 1) (coprimeDirichletCharMul ψ_h χ_t) t‖ ^ 2 := by
      have hsing := Finset.single_le_sum
        (f := fun ψ_h : DirichletCharacter ℂ 1 =>
          ∑ χ_t : DirichletCharacter ℂ (∏ ℓ ∈ d.primeFactors, ℓ),
            ‖primeCharSum P' (fun _ => 1) (coprimeDirichletCharMul ψ_h χ_t) t‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) h1_mem
      simpa only [hchar_eq_1] using hsing
    have hcast_sum :
        (∑ χ : DirichletCharacter ℂ d, ‖primeCharSum P' (fun _ => 1) χ t‖ ^ 2) =
        (∑ χ_t : DirichletCharacter ℂ (∏ ℓ ∈ d.primeFactors, ℓ), ‖primeCharSum P' (fun _ => 1) χ_t t‖ ^ 2) := by
      revert hprod_Dt
      generalize ∏ ℓ ∈ d.primeFactors, ℓ = d'
      intro heq; subst heq; rfl
    simp only [Finset.prod_empty, one_mul]
    rw [← htot_d]
    exact mul_le_mul_of_nonneg_left (hsub_all.trans (hcast_sum.le.trans hinner_ge)) (by positivity)
  have heffD : effDiagFactor false ∅ = 1 := by simp [effDiagFactor]
  have heffS : effSpaceFactor false ∅ = 1 := by simp [effSpaceFactor]
  calc Real.sqrt ((1 / (Nat.totient d : ℝ)) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
            ‖∑ p ∈ P, χ (p : ZMod d) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ ^ 2)
      ≤ Real.sqrt (effDiagFactor false ∅) * Real.sqrt M_diag +
        Real.sqrt (effSpaceFactor false ∅ / ((∏ ℓ ∈ d.primeFactors, ℓ : ℕ) : ℝ)) * Real.sqrt M_off :=
        (Real.sqrt_le_sqrt havg_le_mix).trans hmix
    _ = Real.sqrt H + Real.sqrt (H * P₂ / 2) / Real.sqrt (d : ℝ) := by
        rw [heffD, heffS, hprod_Dt, Real.sqrt_one, one_mul, Real.sqrt_div zero_le_one, Real.sqrt_one, one_div_mul_eq_div]

end ChenRay.Switched
