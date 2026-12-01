import ChenRay.SieveFunctions.Riemann
import ChenRay.SieveFunctions.Arith

/-!
# Soundness of the lower grid tables

The mirror image of `TableUpper`: `IFl_k ≤ IFl_{k-1} + Fl_k/M` (`F` nonincreasing, so `F ≥ F(t_k)`
on `[t_{k-1}, t_k]`), `Ifl_k ≤ Ifl_{k-1} + fl_{k-1}/M` (`f` nondecreasing), `Fl_k t_k ≤ Alo + Ifl_{k-M}`,
`fl_k t_k ≤ IFl_{k-M}`, and the entries that must vanish (`fl_k = 0` for `k < 2M`, the integrals
at their left ends).
-/

namespace ChenRay.SieveFunctions

open MeasureTheory intervalIntegral Set

/-- Lower tables: `F`, its running integral from `1`, `f`, its running integral from `2`. -/
structure LoTab where
  Fl : ℕ → ℕ
  IFl : ℕ → ℕ
  fl : ℕ → ℕ
  Ifl : ℕ → ℕ

/-- The local checks at index `k`. -/
def LoStep (M Alo : ℕ) (T : LoTab) (k : ℕ) : Prop :=
  (k ≤ 3 * M → T.Fl k * k ≤ Alo * M) ∧
  (3 * M < k → T.Fl k * k ≤ M * (Alo + T.Ifl (k - M))) ∧
  (k = M → T.IFl k = 0) ∧
  (M < k → T.IFl k * M ≤ T.IFl (k - 1) * M + T.Fl k) ∧
  (k < 2 * M → T.fl k = 0) ∧
  (2 * M ≤ k → T.fl k * k ≤ M * T.IFl (k - M)) ∧
  (k = 2 * M → T.Ifl k = 0) ∧
  (2 * M < k → T.Ifl k * M ≤ T.Ifl (k - 1) * M + T.fl (k - 1))

instance (M Alo : ℕ) (T : LoTab) : DecidablePred (LoStep M Alo T) := fun _ => by
  unfold LoStep; infer_instance

/-- The whole table check on `M ≤ k ≤ K`, as a boolean. -/
def loCheck (M Alo K : ℕ) (T : LoTab) : Bool :=
  (List.range' M (K + 1 - M)).all fun k => decide (LoStep M Alo T k)

lemma loStep_of_check {M Alo K : ℕ} {T : LoTab} (h : loCheck M Alo K T = true) :
    ∀ k, M ≤ k → k ≤ K → LoStep M Alo T k := by
  intro k h1 h2
  have := List.all_eq_true.1 h k (List.mem_range'_1.2 ⟨h1, by omega⟩)
  simpa using this

theorem lo_sound {A : ℝ} {F f : ℝ → ℝ} (hF : LinearSieveFns A F f) {M S Alo K : ℕ}
    (hM : 0 < M) (hS : 0 < S) (hA : (Alo : ℝ) / S ≤ A) (T : LoTab)
    (hT : ∀ k, M ≤ k → k ≤ K → LoStep M Alo T k) :
    ∀ k, M ≤ k → k ≤ K →
      (T.Fl k : ℝ) / S ≤ F ((k : ℝ) / M) ∧ (T.fl k : ℝ) / S ≤ f ((k : ℝ) / M) ∧
      (T.IFl k : ℝ) / S ≤ ∫ u in (1 : ℝ)..((k : ℝ) / M), F u ∧
      (2 * M ≤ k → (T.Ifl k : ℝ) / S ≤ ∫ u in (2 : ℝ)..((k : ℝ) / M), f u) := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hMk hkK
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := hT k hMk hkK
  have ht1 : (1 : ℝ) ≤ (k : ℝ) / M := one_le_grid hM hMk
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le hM hMk)
  -- F
  have hFk : (T.Fl k : ℝ) / S ≤ F ((k : ℝ) / M) := by
    by_cases h3 : k ≤ 3 * M
    · have hFi := hF.F_init _ ht1 (by simpa using grid_le 3 hM h3)
      refine bound_div_lo (Y := A) (B := Alo) hkpos hMr hSr ?_ hA ?_
      · rw [hFi]; field_simp
      · have := s1 h3; rw [mul_comm (M : ℝ)]; exact_mod_cast this
    · have h3' : 3 * M < k := by omega
      have hEq := hF.F_eq _ (by simpa using le_grid 3 hM h3'.le)
      rw [grid_sub_one hM hMk] at hEq
      have ih4 := (ih (k - M) (by omega) (by omega) (by omega)).2.2.2 (by omega)
      refine bound_div_lo (B := Alo + T.Ifl (k - M)) hkpos hMr hSr hEq ?_ ?_
      · rw [add_div]; linarith
      · exact_mod_cast s2 h3'
  -- f
  have hfk : (T.fl k : ℝ) / S ≤ f ((k : ℝ) / M) := by
    by_cases h2 : 2 * M ≤ k
    · have hEq := hF.f_eq _ (by simpa using le_grid 2 hM h2)
      rw [grid_sub_one hM hMk] at hEq
      have ih3 := (ih (k - M) (by omega) (by omega) (by omega)).2.2.1
      exact bound_div_lo (B := T.IFl (k - M)) hkpos hMr hSr hEq ih3 (by exact_mod_cast s6 h2)
    · rw [hF.f_init _ (by simpa using grid_le 2 hM (by omega : k ≤ 2 * M)), s5 (by omega)]
      simp
  refine ⟨hFk, hfk, ?_, ?_⟩
  -- ∫ F
  · by_cases hk : k = M
    · rw [s3 hk]; subst hk; rw [div_self hMr.ne', integral_same]; simp
    · have hk' : M < k := by omega
      have ih3 := (ih (k - 1) (by omega) (by omega) (by omega)).2.2.1
      have ht'1 : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) / M := one_le_grid hM (by omega)
      have hst := grid_step hM (by omega : 1 ≤ k)
      have ht't : ((k - 1 : ℕ) : ℝ) / M ≤ (k : ℝ) / M := by linarith [one_div_pos.2 hMr]
      rw [← integral_add_adjacent_intervals (b := ((k - 1 : ℕ) : ℝ) / M)
        (anti_intervalIntegrable hF.F_anti le_rfl ht'1)
        (anti_intervalIntegrable hF.F_anti ht'1 ht't)]
      have hstep := antitone_le_integral hF.F_anti ht'1 ht't
      rw [hst] at hstep
      have hc : (T.IFl k : ℝ) * M ≤ (T.IFl (k - 1) : ℝ) * M + T.Fl k := by
        exact_mod_cast s4 hk'
      have := step_lo hSr hMr ih3 hFk hc
      linarith
  -- ∫ f
  · intro h2M
    by_cases hk : k = 2 * M
    · rw [s7 hk]; subst hk
      rw [show ((2 * M : ℕ) : ℝ) / M = 2 by push_cast; field_simp, integral_same]; simp
    · have hk' : 2 * M < k := by omega
      obtain ⟨-, ih2, -, ih4⟩ := ih (k - 1) (by omega) (by omega) (by omega)
      have ih4 := ih4 (by omega)
      have ht'1 : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) / M := one_le_grid hM (by omega)
      have ht'2 : (2 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) / M := by
        simpa using le_grid 2 hM (by omega : 2 * M ≤ k - 1)
      have hst := grid_step hM (by omega : 1 ≤ k)
      have ht't : ((k - 1 : ℕ) : ℝ) / M ≤ (k : ℝ) / M := by linarith [one_div_pos.2 hMr]
      rw [← integral_add_adjacent_intervals (b := ((k - 1 : ℕ) : ℝ) / M)
        (mono_intervalIntegrable hF.f_mono one_le_two ht'2)
        (mono_intervalIntegrable hF.f_mono ht'1 ht't)]
      have hstep := monotone_le_integral hF.f_mono ht'1 ht't
      rw [hst] at hstep
      have hc : (T.Ifl k : ℝ) * M ≤ (T.Ifl (k - 1) : ℝ) * M + T.fl (k - 1) := by
        exact_mod_cast s8 hk'
      have := step_lo hSr hMr ih4 ih2 hc
      linarith

end ChenRay.SieveFunctions
