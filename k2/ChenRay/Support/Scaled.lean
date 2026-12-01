import ChenRay.Rosser.PackedM
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Scaled moment tables

Support moments grow like `e^{α k}` in the capacity, so the packed data hold the scaled table
`T̃(k) = e^{-α k} T(k)`. For a deterministic item `(j, u)` the scaled step uses the weight
`u e^{-α j}`, except at the unchecked depth with capacity `k < j`, where the unscaled table reads
its entry at `0`; there the scaled step uses the weight `u` itself (`MStepS`).

* `rel_mstep_det`: `T ≤ e^{αk} T̃` is preserved by a step (`Rel`).
* `msteps_scaled_le`: a group of deterministic items of one cost is bounded by the group step
  with scaled coefficients and a separate clamp coefficient `Ec ≥ Σ u` (`MGSEc`).
-/

namespace ChenRay.Support

open Finset ChenRay.Rosser Real

/-- `T ≤ e^{α k} T̃` slotwise. -/
def Rel (α : ℝ) (T T' : Tab) : Prop := ∀ ε k, T ε k ≤ exp (α * k) * T' ε k

/-- The scaled step of a deterministic item. -/
noncomputable def MStepS (α : ℝ) (j : ℕ) (u : ℝ) (T : Tab) : Tab
  | true, k => T true k + u * exp (-α * j) * (if 3 * j < k then T false (k - j) else 0)
  | false, k => T false k + (if j ≤ k then u * exp (-α * j) * T true (k - j) else u * T true 0)

theorem rel_mstep_det {α : ℝ} (hα : 0 ≤ α) {j : ℕ} {u : ℝ} (hu : 0 ≤ u) {T T' : Tab}
    (hT' : ∀ ε k, 0 ≤ T' ε k) (h : Rel α T T') :
    Rel α (MStep (det j u) T) (MStepS α j u T') := by
  intro ε k
  have hexp : ∀ a b : ℝ, exp (α * a) * (u * exp (-α * b) * T' ε k) = u * exp (α * (a - b)) * T' ε k := by
    intro a b; rw [show α * (a - b) = α * a + -α * b by ring, exp_add]; ring
  cases ε
  · simp only [MStep, det, psum_cons, psum_nil, add_zero, MStepS]
    rw [mul_add]
    refine add_le_add (h false k) ?_
    by_cases hj : j ≤ k
    · simp only [hj, ↓reduceIte]
      have := h true (k - j)
      rw [Nat.cast_sub hj] at this
      have e : exp (α * k) * (u * exp (-α * j) * T' true (k - j)) =
          u * (exp (α * (k - j)) * T' true (k - j)) := by
        rw [show α * ((k : ℝ) - j) = α * k + -α * j by ring, exp_add]; ring
      rw [e]; exact mul_le_mul_of_nonneg_left this hu
    · simp only [hj, ↓reduceIte]
      have h0 : k - j = 0 := by omega
      rw [h0]
      have := h true 0
      simp only [Nat.cast_zero, mul_zero, exp_zero, one_mul] at this
      have h1 : 1 ≤ exp (α * k) := one_le_exp (by positivity)
      calc u * T true 0 ≤ u * T' true 0 := mul_le_mul_of_nonneg_left this hu
        _ ≤ exp (α * k) * (u * T' true 0) := by
          have := mul_nonneg hu (hT' true 0); nlinarith
  · simp only [MStep, det, psum_cons, psum_nil, add_zero, MStepS]
    rw [mul_add]
    refine add_le_add (h true k) ?_
    by_cases hc : 3 * j < k
    · simp only [hc, ↓reduceIte]
      have hj : j ≤ k := by omega
      have := h false (k - j)
      rw [Nat.cast_sub hj] at this
      have e : exp (α * k) * (u * exp (-α * j) * T' false (k - j)) =
          u * (exp (α * (k - j)) * T' false (k - j)) := by
        rw [show α * ((k : ℝ) - j) = α * k + -α * j by ring, exp_add]; ring
      rw [e]; exact mul_le_mul_of_nonneg_left this hu
    · simp [hc]

lemma mstepS_nonneg {α : ℝ} {j : ℕ} {u : ℝ} (hu : 0 ≤ u) {T : Tab} (hT : ∀ ε k, 0 ≤ T ε k) :
    ∀ ε k, 0 ≤ MStepS α j u T ε k := by
  intro ε k
  cases ε
  · simp only [MStepS]
    refine add_nonneg (hT _ _) ?_
    split_ifs
    · exact mul_nonneg (mul_nonneg hu (exp_pos _).le) (hT _ _)
    · exact mul_nonneg hu (hT _ _)
  · simp only [MStepS]
    refine add_nonneg (hT _ _) (mul_nonneg (mul_nonneg hu (exp_pos _).le) ?_)
    split_ifs
    · exact hT _ _
    · exact le_rfl

/-- A group of deterministic items of one cost, scaled. -/
noncomputable def MstepsDetS (α : ℝ) (j : ℕ) : List ℝ → Tab → Tab
  | [], T => T
  | u :: us, T => MStepS α j u (MstepsDetS α j us T)

theorem rel_msteps {α : ℝ} (hα : 0 ≤ α) (j : ℕ) : ∀ {us : List ℝ}, (∀ u ∈ us, 0 ≤ u) →
    ∀ {T T' : Tab}, (∀ ε k, 0 ≤ T' ε k) → Rel α T T' →
      Rel α (MstepsDet j us T) (MstepsDetS α j us T')
  | [], _, _, _, _, h => h
  | u :: us, hu, T, T', hT', h => by
    have hus : ∀ v ∈ us, 0 ≤ v := fun v hv => hu v (by simp [hv])
    simp only [MstepsDet, MstepsDetS]
    refine rel_mstep_det hα (hu u (by simp)) ?_ (rel_msteps hα j hus hT' h)
    clear h
    induction us with
    | nil => exact hT'
    | cons v vs ih =>
      simp only [MstepsDetS]
      exact mstepS_nonneg (hus v (by simp)) (ih (fun w hw => hu w (by simp at hw ⊢; tauto))
        (fun w hw => hus w (by simp [hw])))

/-- Good states: the scaled step agrees with an unscaled step of weight `u e^{-αj}`. -/
def Good (j : ℕ) (ε : Bool) (k : ℕ) : Prop := ε = true ∨ j ≤ k

lemma mstepS_eq_good {α : ℝ} {j : ℕ} {u : ℝ} {T : Tab} {ε : Bool} {k : ℕ} (hg : Good j ε k) :
    MStepS α j u T ε k = MStep (det j (u * exp (-α * j))) T ε k := by
  cases ε
  · have hj : j ≤ k := by rcases hg with h | h <;> simp_all
    simp [MStepS, MStep, det, hj]
  · by_cases hc : 3 * j < k <;> simp [MStepS, MStep, det, hc]

/-- On good states the scaled group equals the unscaled group with scaled weights. -/
theorem mstepsS_eq_good {α : ℝ} (j : ℕ) (T : Tab) : ∀ (us : List ℝ) (ε : Bool) (k : ℕ),
    Good j ε k → MstepsDetS α j us T ε k = MstepsDet j (us.map (· * exp (-α * j))) T ε k
  | [], ε, k, _ => rfl
  | u :: us, ε, k, hg => by
    simp only [MstepsDetS, List.map_cons, MstepsDet]
    rw [mstepS_eq_good hg]
    cases ε
    · have hj : j ≤ k := by rcases hg with h | h <;> simp_all
      simp only [MStep, det, psum_cons, psum_nil, add_zero]
      rw [mstepsS_eq_good j T us false k hg, mstepsS_eq_good j T us true (k - j) (Or.inl rfl)]
    · simp only [MStep, det, psum_cons, psum_nil, add_zero]
      rw [mstepsS_eq_good j T us true k (Or.inl rfl)]
      by_cases hc : 3 * j < k
      · simp only [hc, ↓reduceIte]
        rw [mstepsS_eq_good j T us false (k - j) (Or.inr (by omega))]
      · simp [hc]

/-- The scaled group at the clamped state `(false, k < j)`. -/
theorem mstepsS_clamp {α : ℝ} (j : ℕ) (T : Tab) : ∀ (us : List ℝ) (k : ℕ), k < j →
    MstepsDetS α j us T false k = T false k + lsum us * T true 0 ∧
    MstepsDetS α j us T true 0 = T true 0
  | [], k, _ => by simp [MstepsDetS, lsum]
  | u :: us, k, hk => by
    obtain ⟨h1, h2⟩ := mstepsS_clamp (α := α) j T us k hk
    simp only [MstepsDetS, MStepS, lsum, show ¬ j ≤ k by omega, ↓reduceIte,
      show ¬ 3 * j < 0 by omega, mul_zero, add_zero]
    rw [h1, h2]
    exact ⟨by ring, rfl⟩

/-- The group step with a clamp coefficient. -/
noncomputable def MGSEc (j N : ℕ) (E : ℕ → ℝ) (Ec : ℝ) (T : Tab) (ε : Bool) (k : ℕ) : ℝ :=
  if ε = false ∧ k < j ∧ 2 ≤ N then E 0 * T false k + Ec * T true 0 else MGSE j N E T ε k

theorem msteps_scaled_le {α : ℝ} (j N : ℕ) (hN : 2 ≤ N) (us : List ℝ) (E : ℕ → ℝ) (Ec : ℝ)
    (T : Tab) (hu : ∀ u ∈ us, 0 ≤ u) (hT : ∀ ε k, 0 ≤ T ε k)
    (hE : ∀ r < N, esym (us.map (· * exp (-α * j))) r ≤ E r) (hEc : lsum us ≤ Ec)
    (ε : Bool) (k : ℕ) (hpass : pass j ε N k = false) :
    MstepsDetS α j us T ε k ≤ MGSEc j N E Ec T ε k := by
  unfold MGSEc
  by_cases hc : ε = false ∧ k < j
  · obtain ⟨rfl, hk⟩ := hc
    simp only [hk, hN, and_self, ↓reduceIte, true_and]
    rw [(mstepsS_clamp j T us k hk).1]
    have h0 : 1 ≤ E 0 := by simpa using hE 0 (by omega)
    have := hT false k; have := hT true 0
    nlinarith
  · have hg : Good j ε k := by
      cases ε
      · right; by_contra h; exact hc ⟨rfl, by omega⟩
      · left; rfl
    have hc' : ¬ (ε = false ∧ k < j ∧ 2 ≤ N) := fun h => hc ⟨h.1, h.2.1⟩
    simp only [hc', ↓reduceIte]
    rw [mstepsS_eq_good j T us ε k hg]
    have hu' : ∀ v ∈ us.map (· * exp (-α * j)), 0 ≤ v := by
      intro v hv
      simp only [List.mem_map] at hv
      obtain ⟨w, hw, rfl⟩ := hv
      exact mul_nonneg (hu w hw) (exp_pos _).le
    exact msteps_le_MGSE j N _ E T hu' hE hT ε k hpass

end ChenRay.Support
