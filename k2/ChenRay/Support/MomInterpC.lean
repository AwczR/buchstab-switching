import ChenRay.Support.MomInterp

/-!
# Convex interpolation of the scaled moment DP

`MomInterp.segM_interp` bounds the scaled moments at `α ∈ [α₁, α₂]` by the *sum* of the scaled moments
at `α₁` and `α₂` (from `e^{α x} ≤ e^{α₁ x} + e^{α₂ x}`). The scaled moment `e^{-α k} M ε k` is a
nonnegative sum of exponentials `e^{α x_S}`, hence convex in `α`: at `α = θ α₁ + (1 - θ) α₂` it is
at most `θ` times the value at `α₁` plus `1 - θ` times the value at `α₂`, so at most the larger of
the two (`segM_interp_max`), with no factor `2`. The proof is that of `M_interp` with weights
`λ₁ λ₂ ≥ 0` (`M_interpW`), fed with the convexity of `exp`.
-/

namespace ChenRay.Support

open ChenRay.Rosser ChenRay.Rosser.Packed Real

/-- Weighted version of `psum_interp`. -/
lemma psum_interpW {α₁ α α₂ l₁ l₂ t : ℝ} (A : ℝ → ℕ → ℝ)
    (hA : ∀ (c : ℕ) (s : ℝ), exp (α * (t + s)) * A α c ≤
      l₁ * (exp (α₁ * (t + s)) * A α₁ c) + l₂ * (exp (α₂ * (t + s)) * A α₂ c)) :
    ∀ x : List (ℕ × ℝ × ℝ), (∀ p ∈ x, 0 ≤ p.2.2) →
      exp (α * t) * psum (fun p => p.2 * A α p.1) (inst α x).parts ≤
        l₁ * (exp (α₁ * t) * psum (fun p => p.2 * A α₁ p.1) (inst α₁ x).parts) +
          l₂ * (exp (α₂ * t) * psum (fun p => p.2 * A α₂ p.1) (inst α₂ x).parts)
  | [], _ => by simp [inst]
  | p :: x, hx => by
    have hw : 0 ≤ p.2.2 := hx p (by simp)
    have ih := psum_interpW A hA x fun q hq => hx q (by simp [hq])
    simp only [inst, List.map_cons, psum_cons] at ih ⊢
    have h := mul_le_mul_of_nonneg_left (hA p.1 p.2.1) hw
    have e : ∀ β : ℝ, exp (β * t) * (exp (β * p.2.1) * p.2.2 * A β p.1) =
        p.2.2 * (exp (β * (t + p.2.1)) * A β p.1) := fun β => by
      rw [mul_add, exp_add]; ring
    rw [mul_add (exp (α * t)), mul_add (exp (α₁ * t)), mul_add (exp (α₂ * t)), e α, e α₁, e α₂]
    nlinarith [h, ih]

/-- Weighted interpolation of the scaled moments of parameterised items. -/
theorem M_interpW {α₁ α α₂ l₁ l₂ : ℝ}
    (hmid : ∀ t : ℝ, exp (α * t) ≤ l₁ * exp (α₁ * t) + l₂ * exp (α₂ * t)) :
    ∀ L : List (List (ℕ × ℝ × ℝ)), (∀ x ∈ L, ∀ p ∈ x, 0 ≤ p.2.2) →
      ∀ (ε : Bool) (k : ℤ) (t : ℝ),
        exp (α * t) * M ε k (L.map (inst α)) ≤
          l₁ * (exp (α₁ * t) * M ε k (L.map (inst α₁))) +
            l₂ * (exp (α₂ * t) * M ε k (L.map (inst α₂)))
  | [], _, ε, k, t => by simpa using hmid t
  | x :: L, hw, ε, k, t => by
    have hL : ∀ y ∈ L, ∀ p ∈ y, 0 ≤ p.2.2 := fun y hy => hw y (by simp [hy])
    have hx : ∀ p ∈ x, 0 ≤ p.2.2 := hw x (by simp)
    have IH := M_interpW hmid L hL
    cases ε
    · simp only [List.map_cons, M]
      have hp := psum_interpW (t := t) (fun β c => M true (k - c) (L.map (inst β)))
        (fun c s => IH true (k - c) (t + s)) x hx
      have h0 := IH false k t
      rw [mul_add, mul_add, mul_add]
      linarith
    · simp only [List.map_cons, M]
      have hf : ∀ β : ℝ, psum (fun p => if 3 * (p.1 : ℤ) < k then p.2 * M false (k - p.1)
          (L.map (inst β)) else 0) (inst β x).parts = psum (fun p => p.2 *
          (fun (β : ℝ) (c : ℕ) => if 3 * (c : ℤ) < k then M false (k - c) (L.map (inst β)) else 0)
            β p.1) (inst β x).parts := fun β => by
        congr 1; funext p; by_cases hc : 3 * (p.1 : ℤ) < k <;> simp [hc]
      have hp := psum_interpW (t := t) (l₁ := l₁) (l₂ := l₂)
        (fun β c => if 3 * (c : ℤ) < k then M false (k - c) (L.map (inst β)) else 0)
        (fun c s => by
          split_ifs
          · exact IH false (k - c) (t + s)
          · simp) x hx
      have h0 := IH true k t
      rw [hf α, hf α₁, hf α₂, mul_add, mul_add, mul_add]
      linarith

/-- Convexity of `exp` along `α`: at `α = θ α₁ + (1 - θ) α₂`. -/
lemma exp_convex_mid {α₁ α₂ θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (t : ℝ) :
    exp ((θ * α₁ + (1 - θ) * α₂) * t) ≤ θ * exp (α₁ * t) + (1 - θ) * exp (α₂ * t) := by
  set m := (θ * α₁ + (1 - θ) * α₂) * t
  have ha : exp m * ((α₁ * t - m) + 1) ≤ exp (α₁ * t) := by
    have := mul_le_mul_of_nonneg_left (add_one_le_exp (α₁ * t - m)) (exp_pos m).le
    rwa [← exp_add, add_sub_cancel] at this
  have hb : exp m * ((α₂ * t - m) + 1) ≤ exp (α₂ * t) := by
    have := mul_le_mul_of_nonneg_left (add_one_le_exp (α₂ * t - m)) (exp_pos m).le
    rwa [← exp_add, add_sub_cancel] at this
  have hs : θ * (α₁ * t - m) + (1 - θ) * (α₂ * t - m) = 0 := by simp only [m]; ring
  have := add_le_add (mul_le_mul_of_nonneg_left ha h0) (mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ 1 - θ))
  have e : θ * (exp m * ((α₁ * t - m) + 1)) + (1 - θ) * (exp m * ((α₂ * t - m) + 1)) =
      exp m * (θ * (α₁ * t - m) + (1 - θ) * (α₂ * t - m)) + exp m := by ring
  rw [e, hs] at this
  simpa using this

variable {e : ℕ → ℝ} {Z : ℕ}

/-- **Convex interpolation of the segment moments**: for `α₁ ≤ α ≤ α₂` the scaled moment at `α` is at
most the larger of the scaled moments at `α₁` and `α₂`. -/
theorem segM_interp_max {N : ℕ} (H : WinHyp e Z N) {α₁ α α₂ : ℝ} (h1 : α₁ ≤ α) (h2 : α ≤ α₂)
    (k : ℕ) (js : List (ℕ × ℕ)) (ε : Bool) (kk : ℤ) :
    exp (-α * kk) * M ε kk (segMItems e Z N α k js) ≤
      max (exp (-α₁ * kk) * M ε kk (segMItems e Z N α₁ k js))
        (exp (-α₂ * kk) * M ε kk (segMItems e Z N α₂ k js)) := by
  rcases eq_or_lt_of_le (h1.trans h2) with he | hlt
  · subst he
    have : α = α₁ := le_antisymm h2 h1
    subst this; exact le_max_left _ _
  · set θ := (α₂ - α) / (α₂ - α₁) with hθ
    have hd : 0 < α₂ - α₁ := by linarith
    have h0 : 0 ≤ θ := div_nonneg (by linarith) hd.le
    have h1' : θ ≤ 1 := (div_le_one hd).2 (by linarith)
    have hα : α = θ * α₁ + (1 - θ) * α₂ := by
      rw [hθ]; field_simp; ring
    have hmid : ∀ t : ℝ, exp (α * t) ≤ θ * exp (α₁ * t) + (1 - θ) * exp (α₂ * t) := fun t => by
      rw [hα]; exact exp_convex_mid h0 h1' t
    have h := M_interpW hmid _ (segMP_nonneg H k js) ε kk (-kk)
    simp only [mul_neg, ← neg_mul] at h
    rw [segMItems_eq, segMItems_eq, segMItems_eq]
    set A := exp (-α₁ * kk) * M ε kk ((segMP e Z N k js).map (inst α₁))
    set B := exp (-α₂ * kk) * M ε kk ((segMP e Z N k js).map (inst α₂))
    have hA : θ * A ≤ θ * max A B := mul_le_mul_of_nonneg_left (le_max_left _ _) h0
    have hB : (1 - θ) * B ≤ (1 - θ) * max A B :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
    have := h.trans (add_le_add hA hB)
    simp only [neg_mul] at this ⊢
    linarith

end ChenRay.Support
