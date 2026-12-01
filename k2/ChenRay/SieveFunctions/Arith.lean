import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Real-arithmetic steps for the integer grid tables

Table entries are natural numbers `T k` read as `T k / S`; grid points are `t_k = k / M`.
-/

namespace ChenRay.SieveFunctions

lemma bound_div_up {X Y B k M S Fh : ℝ} (hk : 0 < k) (hM : 0 < M) (hS : 0 < S)
    (h : k / M * X = Y) (hY : Y ≤ B / S) (hB : M * B ≤ Fh * k) : X ≤ Fh / S := by
  have hX : X = Y * M / k := by field_simp at h ⊢; linarith
  rw [hX, div_le_div_iff₀ hk hS]
  have h1 : Y * S ≤ B := by rwa [le_div_iff₀ hS] at hY
  nlinarith

lemma bound_div_lo {X Y B k M S Fl : ℝ} (hk : 0 < k) (hM : 0 < M) (hS : 0 < S)
    (h : k / M * X = Y) (hY : B / S ≤ Y) (hB : Fl * k ≤ M * B) : Fl / S ≤ X := by
  have hX : X = Y * M / k := by field_simp at h ⊢; linarith
  rw [hX, div_le_div_iff₀ hS hk]
  have h1 : B ≤ Y * S := by rwa [div_le_iff₀ hS] at hY
  nlinarith

lemma step_up {I0 c J0 J1 Fv S M : ℝ} (hS : 0 < S) (hM : 0 < M)
    (hI : I0 ≤ J0 / S) (hc : c ≤ Fv / S) (hJ : J0 * M + Fv ≤ J1 * M) :
    I0 + 1 / M * c ≤ J1 / S := by
  have e : J0 / S + 1 / M * (Fv / S) ≤ J1 / S := by
    rw [show J0 / S + 1 / M * (Fv / S) = (J0 * M + Fv) / (S * M) by field_simp,
      div_le_div_iff₀ (by positivity) hS]
    nlinarith
  have : 1 / M * c ≤ 1 / M * (Fv / S) := mul_le_mul_of_nonneg_left hc (by positivity)
  linarith

lemma step_lo {I0 c J0 J1 Fv S M : ℝ} (hS : 0 < S) (hM : 0 < M)
    (hI : J0 / S ≤ I0) (hc : Fv / S ≤ c) (hJ : J1 * M ≤ J0 * M + Fv) :
    J1 / S ≤ I0 + 1 / M * c := by
  have e : J1 / S ≤ J0 / S + 1 / M * (Fv / S) := by
    rw [show J0 / S + 1 / M * (Fv / S) = (J0 * M + Fv) / (S * M) by field_simp,
      div_le_div_iff₀ hS (by positivity)]
    nlinarith
  have : 1 / M * (Fv / S) ≤ 1 / M * c := mul_le_mul_of_nonneg_left hc (by positivity)
  linarith

/-- Grid-point bookkeeping: `k / M - 1 = (k - M) / M`. -/
lemma grid_sub_one {k M : ℕ} (hM : 0 < M) (hk : M ≤ k) :
    (k : ℝ) / M - 1 = ((k - M : ℕ) : ℝ) / M := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [Nat.cast_sub hk]; field_simp

lemma grid_step {k M : ℕ} (hM : 0 < M) (hk : 1 ≤ k) :
    (k : ℝ) / M - ((k - 1 : ℕ) : ℝ) / M = 1 / M := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [Nat.cast_sub hk]; field_simp; push_cast; ring

lemma one_le_grid {k M : ℕ} (hM : 0 < M) (hk : M ≤ k) : (1 : ℝ) ≤ (k : ℝ) / M := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [le_div_iff₀ hM']; simpa using (show (M : ℝ) ≤ k by exact_mod_cast hk)

lemma grid_le {k M : ℕ} (c : ℕ) (hM : 0 < M) (hk : k ≤ c * M) : (k : ℝ) / M ≤ c := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [div_le_iff₀ hM']; exact_mod_cast hk

lemma le_grid {k M : ℕ} (c : ℕ) (hM : 0 < M) (hk : c * M ≤ k) : (c : ℝ) ≤ (k : ℝ) / M := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [le_div_iff₀ hM']; exact_mod_cast hk

end ChenRay.SieveFunctions
