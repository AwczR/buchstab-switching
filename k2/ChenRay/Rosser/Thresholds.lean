import ChenRay.Rosser.GroupClosed
import Mathlib.Tactic.Ring

/-!
# Thresholds of the pass predicate

`r ≥ 1` consecutive choices of cost `j` from capacity `k` pass their checks exactly when
`k ≥ thr ε r`, with `thr true r = (2⌊(r-1)/2⌋ + 3) j + 1` and, for `r ≥ 2`,
`thr false r = (2⌊r/2⌋ + 2) j + 1` (`thr false 1 = 0`). These are `thr_up`, `thr_lo` of
`rosser.py`; the packed checker builds its masks from them.
-/

namespace ChenRay.Rosser

/-- The threshold capacity. -/
def thr (j : ℕ) : Bool → ℕ → ℕ
  | _, 0 => 0
  | true, r + 1 => (2 * (r / 2) + 3) * j + 1
  | false, 1 => 0
  | false, r + 2 => (2 * ((r + 2) / 2) + 2) * j + 1

lemma thr_true_succ (j r : ℕ) : thr j true (r + 1) = (2 * (r / 2) + 3) * j + 1 := rfl

lemma thr_false_succ (j r : ℕ) (hr : 1 ≤ r) :
    thr j false (r + 1) = (2 * ((r + 1) / 2) + 2) * j + 1 := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  rfl

lemma le_sub_iff {t j k : ℕ} (ht : 1 ≤ t) : t ≤ k - j ↔ t + j ≤ k := by omega

theorem pass_iff (j : ℕ) : ∀ (r : ℕ) (ε : Bool) (k : ℕ), pass j ε r k = true ↔ thr j ε r ≤ k
  | 0, ε, k => by cases ε <;> simp [pass, thr]
  | 1, true, k => by
    have hp : pass j true 1 k = (decide (3 * j < k) && pass j false 0 (k - j)) := rfl
    rw [hp, thr_true_succ]
    have h0 : pass j false 0 (k - j) = true := rfl
    simp only [h0, Bool.and_true, decide_eq_true_eq]
    omega
  | 1, false, k => by simp [pass, thr]
  | r + 2, true, k => by
    have hp : pass j true (r + 2) k = (decide (3 * j < k) && pass j false (r + 1) (k - j)) := rfl
    rw [hp, Bool.and_eq_true, decide_eq_true_eq, pass_iff j (r + 1) false (k - j), thr_true_succ]
    rcases r with _ | r
    · have : thr j false 1 = 0 := rfl
      rw [this]; simp only [Nat.zero_le, and_true]; omega
    · rw [thr_false_succ j (r + 1) (by omega), le_sub_iff (by omega)]
      have key : (2 * ((r + 1 + 1) / 2) + 2) * j + 1 + j = (2 * ((r + 1 + 1) / 2) + 3) * j + 1 := by
        ring
      rw [key]
      constructor
      · exact fun h => h.2
      · intro h; refine ⟨?_, h⟩
        have : 3 * j ≤ (2 * ((r + 1 + 1) / 2) + 3) * j := Nat.mul_le_mul_right _ (by omega)
        omega
  | r + 2, false, k => by
    have hp : pass j false (r + 2) k = pass j true (r + 1) (k - j) := rfl
    rw [hp, pass_iff j (r + 1) true (k - j), thr_true_succ, le_sub_iff (by omega),
      thr_false_succ j (r + 1) (by omega)]
    have e : (r + 1 + 1) / 2 = r / 2 + 1 := by omega
    rw [e]
    constructor <;> intro h <;> nlinarith

end ChenRay.Rosser
