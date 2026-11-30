import ChenRay.SieveFunctions.Data.Check200
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Pointwise bounds on `F` and `f` from the checked step-1/200 tables

For `1 ≤ s` with `k = ⌊200 s⌋ ≤ K`: `F(s) ≤ Fh_k / S` and `fl_k / S ≤ f(s)`, by monotonicity
from the grid point `t_k = k / 200 ≤ s`. These are the only forms the G ray uses.
-/

namespace ChenRay.SieveFunctions.Data200

open ChenRay.SieveFunctions

lemma grid_floor_le {s : ℝ} (hs : 0 ≤ s) : ((⌊s * M⌋₊ : ℕ) : ℝ) / M ≤ s := by
  have hM : (0 : ℝ) < M := by norm_num [M]
  rw [div_le_iff₀ hM]; exact Nat.floor_le (by positivity)

lemma M_le_floor {s : ℝ} (hs : 1 ≤ s) : M ≤ ⌊s * M⌋₊ := by
  apply Nat.le_floor; nlinarith [show (0 : ℝ) ≤ M by positivity]

theorem F_le {A : ℝ} {F f : ℝ → ℝ} (hF : LinearSieveFns A F f) (hA : A ≤ (Ahi : ℝ) / S)
    {s : ℝ} (hs : 1 ≤ s) (hK : ⌊s * M⌋₊ ≤ K) : F s ≤ (up.Fh ⌊s * M⌋₊ : ℝ) / S := by
  have hM : 0 < M := by norm_num [M]
  have hS : 0 < S := by norm_num [S]
  have hk := M_le_floor hs
  have h := (up_sound hF hM hS hA up (upStep_of_check up_ok) _ hk hK).1
  refine le_trans (hF.F_anti (Set.mem_Ici.2 (one_le_grid hM hk)) (Set.mem_Ici.2 hs)
    (grid_floor_le (by linarith))) h

theorem f_ge {A : ℝ} {F f : ℝ → ℝ} (hF : LinearSieveFns A F f) (hA : (Alo : ℝ) / S ≤ A)
    {s : ℝ} (hs : 1 ≤ s) (hK : ⌊s * M⌋₊ ≤ K) : (lo.fl ⌊s * M⌋₊ : ℝ) / S ≤ f s := by
  have hM : 0 < M := by norm_num [M]
  have hS : 0 < S := by norm_num [S]
  have hk := M_le_floor hs
  have h := (lo_sound hF hM hS hA lo (loStep_of_check lo_ok) _ hk hK).2.1
  exact le_trans h (hF.f_mono (Set.mem_Ici.2 (one_le_grid hM hk)) (Set.mem_Ici.2 hs)
    (grid_floor_le (by linarith)))

end ChenRay.SieveFunctions.Data200
