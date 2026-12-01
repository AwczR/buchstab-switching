import ChenRay.SieveFunctions.Riemann
import ChenRay.SieveFunctions.Arith

/-!
# Soundness of the upper grid tables

Tables are natural-number sequences read as `T k / S` at the grid point `t_k = k / M`.
`UpStep` is the local recurrence a table must satisfy at index `k`; it is pure natural-number
arithmetic, so a concrete table is checked by evaluation. `up_sound` turns the local checks into
the bounds `F(t_k) ≤ Fh_k / S`, `f(t_k) ≤ fh_k / S` and the running-integral bounds.

The recurrences are the monotone Riemann sums of the delay equations:
`IFh_k ≥ IFh_{k-1} + Fh_{k-1}/M` (`F` nonincreasing), `Ifh_k ≥ Ifh_{k-1} + fh_k/M` (`f`
nondecreasing), `Fh_k t_k ≥ Ahi + Ifh_{k-M}` and `fh_k t_k ≥ IFh_{k-M}`.
-/

namespace ChenRay.SieveFunctions

open MeasureTheory intervalIntegral Set

/-- Upper tables: `F`, its running integral from `1`, `f`, its running integral from `2`. -/
structure UpTab where
  Fh : ℕ → ℕ
  IFh : ℕ → ℕ
  fh : ℕ → ℕ
  Ifh : ℕ → ℕ

/-- The local checks at index `k`. -/
def UpStep (M Ahi : ℕ) (T : UpTab) (k : ℕ) : Prop :=
  (k ≤ 3 * M → Ahi * M ≤ T.Fh k * k) ∧
  (3 * M < k → M * (Ahi + T.Ifh (k - M)) ≤ T.Fh k * k) ∧
  (M < k → T.IFh (k - 1) * M + T.Fh (k - 1) ≤ T.IFh k * M) ∧
  (2 * M ≤ k → M * T.IFh (k - M) ≤ T.fh k * k) ∧
  (2 * M < k → T.Ifh (k - 1) * M + T.fh k ≤ T.Ifh k * M)

instance (M Ahi : ℕ) (T : UpTab) : DecidablePred (UpStep M Ahi T) := fun _ => by
  unfold UpStep; infer_instance

/-- The whole table check on `M ≤ k ≤ K`, as a boolean. -/
def upCheck (M Ahi K : ℕ) (T : UpTab) : Bool :=
  (List.range' M (K + 1 - M)).all fun k => decide (UpStep M Ahi T k)

lemma upStep_of_check {M Ahi K : ℕ} {T : UpTab} (h : upCheck M Ahi K T = true) :
    ∀ k, M ≤ k → k ≤ K → UpStep M Ahi T k := by
  intro k h1 h2
  have := List.all_eq_true.1 h k (List.mem_range'_1.2 ⟨h1, by omega⟩)
  simpa using this

theorem up_sound {A : ℝ} {F f : ℝ → ℝ} (hF : LinearSieveFns A F f) {M S Ahi K : ℕ}
    (hM : 0 < M) (hS : 0 < S) (hA : A ≤ (Ahi : ℝ) / S) (T : UpTab)
    (hT : ∀ k, M ≤ k → k ≤ K → UpStep M Ahi T k) :
    ∀ k, M ≤ k → k ≤ K →
      F ((k : ℝ) / M) ≤ T.Fh k / S ∧ f ((k : ℝ) / M) ≤ T.fh k / S ∧
      (∫ u in (1 : ℝ)..((k : ℝ) / M), F u) ≤ T.IFh k / S ∧
      (2 * M ≤ k → (∫ u in (2 : ℝ)..((k : ℝ) / M), f u) ≤ T.Ifh k / S) := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hMk hkK
  obtain ⟨s1, s2, s3, s4, s5⟩ := hT k hMk hkK
  have ht1 : (1 : ℝ) ≤ (k : ℝ) / M := one_le_grid hM hMk
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le hM hMk)
  have htne : (k : ℝ) / M ≠ 0 := by positivity
  -- F
  have hFk : F ((k : ℝ) / M) ≤ T.Fh k / S := by
    by_cases h3 : k ≤ 3 * M
    · have hFi := hF.F_init _ ht1 (by simpa using grid_le 3 hM h3)
      refine bound_div_up (Y := A) (B := Ahi) hkpos hMr hSr ?_ hA ?_
      · rw [hFi]; field_simp
      · have := s1 h3; rw [mul_comm]; exact_mod_cast this
    · have h3' : 3 * M < k := by omega
      have hEq := hF.F_eq _ (by simpa using le_grid 3 hM h3'.le)
      rw [grid_sub_one hM hMk] at hEq
      have ih4 := (ih (k - M) (by omega) (by omega) (by omega)).2.2.2 (by omega)
      refine bound_div_up (B := Ahi + T.Ifh (k - M)) hkpos hMr hSr hEq ?_ ?_
      · rw [add_div]; linarith
      · exact_mod_cast s2 h3'
  -- f
  have hfk : f ((k : ℝ) / M) ≤ T.fh k / S := by
    by_cases h2 : 2 * M ≤ k
    · have hEq := hF.f_eq _ (by simpa using le_grid 2 hM h2)
      rw [grid_sub_one hM hMk] at hEq
      have ih3 := (ih (k - M) (by omega) (by omega) (by omega)).2.2.1
      exact bound_div_up (B := T.IFh (k - M)) hkpos hMr hSr hEq ih3 (by exact_mod_cast s4 h2)
    · rw [hF.f_init _ (by simpa using grid_le 2 hM (by omega : k ≤ 2 * M))]; positivity
  refine ⟨hFk, hfk, ?_, ?_⟩
  -- ∫ F
  · by_cases hk : k = M
    · subst hk; rw [div_self hMr.ne', integral_same]; positivity
    · have hk' : M < k := by omega
      obtain ⟨ih1, -, ih3, -⟩ := ih (k - 1) (by omega) (by omega) (by omega)
      have ht'1 : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) / M := one_le_grid hM (by omega)
      have hst := grid_step hM (by omega : 1 ≤ k)
      have ht't : ((k - 1 : ℕ) : ℝ) / M ≤ (k : ℝ) / M := by linarith [one_div_pos.2 hMr]
      rw [← integral_add_adjacent_intervals (b := ((k - 1 : ℕ) : ℝ) / M)
        (anti_intervalIntegrable hF.F_anti le_rfl ht'1)
        (anti_intervalIntegrable hF.F_anti ht'1 ht't)]
      have hstep := antitone_integral_le hF.F_anti ht'1 ht't
      rw [hst] at hstep
      have hc : (T.IFh (k - 1) : ℝ) * M + T.Fh (k - 1) ≤ (T.IFh k : ℝ) * M := by
        exact_mod_cast s3 hk'
      have := step_up hSr hMr ih3 ih1 hc
      linarith
  -- ∫ f
  · intro h2M
    by_cases hk : k = 2 * M
    · subst hk
      rw [show ((2 * M : ℕ) : ℝ) / M = 2 by push_cast; field_simp, integral_same]; positivity
    · have hk' : 2 * M < k := by omega
      have ih4 := (ih (k - 1) (by omega) (by omega) (by omega)).2.2.2 (by omega)
      have ht'1 : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) / M := one_le_grid hM (by omega)
      have ht'2 : (2 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) / M := by
        simpa using le_grid 2 hM (by omega : 2 * M ≤ k - 1)
      have hst := grid_step hM (by omega : 1 ≤ k)
      have ht't : ((k - 1 : ℕ) : ℝ) / M ≤ (k : ℝ) / M := by linarith [one_div_pos.2 hMr]
      rw [← integral_add_adjacent_intervals (b := ((k - 1 : ℕ) : ℝ) / M)
        (mono_intervalIntegrable hF.f_mono one_le_two ht'2)
        (mono_intervalIntegrable hF.f_mono ht'1 ht't)]
      have hstep := monotone_integral_le hF.f_mono ht'1 ht't
      rw [hst] at hstep
      have hc : (T.Ifh (k - 1) : ℝ) * M + T.fh k ≤ (T.Ifh k : ℝ) * M := by
        exact_mod_cast s5 hk'
      have := step_up hSr hMr ih4 hfk hc
      linarith

end ChenRay.SieveFunctions
