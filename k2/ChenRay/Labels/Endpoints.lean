import Mathlib.Basic.Real.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Label coordinates for the random-label Rosser weights

Primes below the sifting level `x` are indexed `i = 0, 1, 2, …` in decreasing order, with sieve
densities `g i ∈ (0, 1)`. Dividing all labels by `log x`, the label coordinate of index `i` is
the partial product

  `endpoint g i = ∏_{j < i} (1 - g j)`,

so `endpoint g 0 = 1` and `endpoint g (i + 1) = endpoint g i * (1 - g i)`. The label of index `i`
ranges over the window `(endpoint g (i + 1), endpoint g i]`. Consecutive windows meet end to end,
so the windows of indices `< n` tile `(endpoint g n, 1]` without overlap.

This is the layer `ChenRay.Labels` of the ray formalization; see `ChenRay/PLAN.md`.
-/

namespace ChenRay.Labels

/-- The label coordinate (normalized by `log x`) at prime index `i`. -/
def endpoint (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | i + 1 => endpoint g i * (1 - g i)

@[simp] theorem endpoint_zero (g : ℕ → ℝ) : endpoint g 0 = 1 := rfl

@[simp] theorem endpoint_succ (g : ℕ → ℝ) (i : ℕ) :
    endpoint g (i + 1) = endpoint g i * (1 - g i) := rfl

/-- Admissible densities: `0 < g i < 1` for every index. -/
structure Admissible (g : ℕ → ℝ) : Prop where
  pos : ∀ i, 0 < g i
  lt_one : ∀ i, g i < 1

variable {g : ℕ → ℝ}

theorem endpoint_pos (hg : Admissible g) (i : ℕ) : 0 < endpoint g i := by
  induction i with
  | zero => simp
  | succ i ih => simpa using mul_pos ih (sub_pos.mpr (hg.lt_one i))

theorem endpoint_le_one (hg : Admissible g) (i : ℕ) : endpoint g i ≤ 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 : 1 - g i ≤ 1 := by linarith [hg.pos i]
    have h0 : 0 ≤ 1 - g i := by linarith [hg.lt_one i]
    calc endpoint g (i + 1) = endpoint g i * (1 - g i) := rfl
      _ ≤ 1 * 1 := mul_le_mul ih h1 h0 zero_le_one
      _ = 1 := by norm_num

theorem endpoint_succ_lt (hg : Admissible g) (i : ℕ) : endpoint g (i + 1) < endpoint g i := by
  have hp := endpoint_pos hg i
  have := hg.pos i
  simp only [endpoint_succ]
  nlinarith

theorem endpoint_strictAnti (hg : Admissible g) : StrictAnti (endpoint g) :=
  strictAnti_nat_of_succ_lt (endpoint_succ_lt hg)

theorem endpoint_antitone (hg : Admissible g) : Antitone (endpoint g) :=
  (endpoint_strictAnti hg).antitone

/-- The window of labels for index `i`. -/
def window (g : ℕ → ℝ) (i : ℕ) : Set ℝ :=
  Set.Ioc (endpoint g (i + 1)) (endpoint g i)

/-- Windows of distinct indices are disjoint. -/
theorem window_disjoint (hg : Admissible g) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (window g i) (window g j) := by
  rw [Set.disjoint_left]
  intro t hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · -- `i < j`: then `endpoint g j ≤ endpoint g (i + 1) < t`.
    have := endpoint_antitone hg (Nat.succ_le_of_lt h)
    exact absurd (hj.2.trans this) (not_le.mpr hi.1)
  · have := endpoint_antitone hg (Nat.succ_le_of_lt h)
    exact absurd (hi.2.trans this) (not_le.mpr hj.1)

/-- The windows of indices `< n` tile `(endpoint g n, 1]`. -/
theorem iUnion_window_lt (hg : Admissible g) (n : ℕ) :
    (⋃ i ∈ Finset.range n, window g i) = Set.Ioc (endpoint g n) 1 := by
  induction n with
  | zero => simp [window]
  | succ n ih =>
    rw [Finset.range_add_one, Finset.set_biUnion_insert, ih]
    ext t
    simp only [window, Set.mem_union, Set.mem_Ioc]
    have h1 := endpoint_succ_lt hg n
    have h2 := endpoint_le_one hg n
    constructor
    · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
      · exact ⟨ha, hb.trans h2⟩
      · exact ⟨h1.trans ha, hb⟩
    · rintro ⟨ha, hb⟩
      by_cases ht : t ≤ endpoint g n
      · exact Or.inl ⟨ha, ht⟩
      · exact Or.inr ⟨lt_of_not_ge ht, hb⟩

/-- Every label in `(endpoint g n, 1]` lies in exactly one window of index `< n`. -/
theorem exists_unique_window (hg : Admissible g) {n : ℕ} {t : ℝ}
    (ht : t ∈ Set.Ioc (endpoint g n) 1) :
    ∃! i, i < n ∧ t ∈ window g i := by
  rw [← iUnion_window_lt hg n] at ht
  simp only [Set.mem_iUnion, Finset.mem_range, exists_prop] at ht
  obtain ⟨i, hi, hti⟩ := ht
  refine ⟨i, ⟨hi, hti⟩, ?_⟩
  rintro j ⟨_, htj⟩
  by_contra hji
  exact Set.disjoint_left.mp (window_disjoint hg hji) htj hti

end ChenRay.Labels
