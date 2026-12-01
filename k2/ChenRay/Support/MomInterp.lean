import ChenRay.Rosser.RealiseMom

/-!
# Interpolating the scaled moment DP in the scaling exponent

The moment items `segMItems e Z N α k js` carry the weights `e^{α c} w` on the label parts of cost
`c` and `α`-free weights on the small primes. Every passing prefix `S` contributes
`e^{α (Σ_{labels} c)} Π w` to `M ε k`, so the scaled moment `e^{-α k} M ε k` is a nonnegative sum
of exponentials `e^{α x_S}` in `α`. Since `e^{α x} ≤ e^{α₁ x} + e^{α₂ x}` for `α₁ ≤ α ≤ α₂`:

  `e^{-α k} M ε k (segMItems α) ≤ e^{-α₁ k} M ε k (segMItems α₁) + e^{-α₂ k} M ε k (segMItems α₂)`

(`segM_interp`). Two packed moment runs, at the bottom and the top `α` of a segment, therefore
bound the moments at every `α` in between: the ordinary certificate uses the `N`-relative
`α_N = log z_N / (Z (1 - η))` (scale covariance), not the top of the segment.
-/

namespace ChenRay.Support

open ChenRay.Rosser ChenRay.Rosser.Packed Real

/-- Parameterised parts `(cost, slope, weight)`; at `α` the part is `(cost, e^{α slope} weight)`. -/
noncomputable def inst (α : ℝ) (x : List (ℕ × ℝ × ℝ)) : Item :=
  ⟨x.map fun p => (p.1, exp (α * p.2.1) * p.2.2)⟩

lemma exp_mid {α₁ α α₂ : ℝ} (h1 : α₁ ≤ α) (h2 : α ≤ α₂) (t : ℝ) :
    exp (α * t) ≤ exp (α₁ * t) + exp (α₂ * t) := by
  rcases le_total 0 t with ht | ht
  · have := exp_le_exp.2 (mul_le_mul_of_nonneg_right h2 ht); linarith [exp_pos (α₁ * t)]
  · have := exp_le_exp.2 (mul_le_mul_of_nonpos_right h1 ht); linarith [exp_pos (α₂ * t)]

lemma psum_interp {α₁ α α₂ t : ℝ} (A : ℝ → ℕ → ℝ)
    (hA : ∀ (c : ℕ) (s : ℝ), exp (α * (t + s)) * A α c ≤
      exp (α₁ * (t + s)) * A α₁ c + exp (α₂ * (t + s)) * A α₂ c) :
    ∀ x : List (ℕ × ℝ × ℝ), (∀ p ∈ x, 0 ≤ p.2.2) →
      exp (α * t) * psum (fun p => p.2 * A α p.1) (inst α x).parts ≤
        exp (α₁ * t) * psum (fun p => p.2 * A α₁ p.1) (inst α₁ x).parts +
          exp (α₂ * t) * psum (fun p => p.2 * A α₂ p.1) (inst α₂ x).parts
  | [], _ => by simp [inst]
  | p :: x, hx => by
    have hw : 0 ≤ p.2.2 := hx p (by simp)
    have ih := psum_interp A hA x fun q hq => hx q (by simp [hq])
    simp only [inst, List.map_cons, psum_cons] at ih ⊢
    have h := mul_le_mul_of_nonneg_left (hA p.1 p.2.1) hw
    have e : ∀ β : ℝ, exp (β * t) * (exp (β * p.2.1) * p.2.2 * A β p.1) =
        p.2.2 * (exp (β * (t + p.2.1)) * A β p.1) := fun β => by
      rw [mul_add, exp_add]; ring
    rw [mul_add, mul_add, mul_add, e α, e α₁, e α₂]
    linarith

/-- Interpolation of the scaled moments of parameterised items. -/
theorem M_interp {α₁ α α₂ : ℝ} (h1 : α₁ ≤ α) (h2 : α ≤ α₂) :
    ∀ L : List (List (ℕ × ℝ × ℝ)), (∀ x ∈ L, ∀ p ∈ x, 0 ≤ p.2.2) →
      ∀ (ε : Bool) (k : ℤ) (t : ℝ),
        exp (α * t) * M ε k (L.map (inst α)) ≤
          exp (α₁ * t) * M ε k (L.map (inst α₁)) + exp (α₂ * t) * M ε k (L.map (inst α₂))
  | [], _, ε, k, t => by simpa using exp_mid h1 h2 t
  | x :: L, hw, ε, k, t => by
    have hL : ∀ y ∈ L, ∀ p ∈ y, 0 ≤ p.2.2 := fun y hy => hw y (by simp [hy])
    have hx : ∀ p ∈ x, 0 ≤ p.2.2 := hw x (by simp)
    have IH := M_interp h1 h2 L hL
    cases ε
    · simp only [List.map_cons, M]
      have hp := psum_interp (t := t) (fun β c => M true (k - c) (L.map (inst β)))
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
      have hp := psum_interp (t := t)
        (fun β c => if 3 * (c : ℤ) < k then M false (k - c) (L.map (inst β)) else 0)
        (fun c s => by
          split_ifs
          · exact IH false (k - c) (t + s)
          · simp) x hx
      have h0 := IH true k t
      rw [hf α, hf α₁, hf α₂, mul_add, mul_add, mul_add]
      linarith

/-! ## The segment's moment items -/

variable {e : ℕ → ℝ} {Z : ℕ}

/-- The parameterised label item (slope = cost). -/
noncomputable def mlabelP (e : ℕ → ℝ) (Z i : ℕ) : List (ℕ × ℝ × ℝ) :=
  if ct e Z i = cl e Z i then [(ct e Z i, (ct e Z i : ℝ), 1 - e (i + 1) / e i)]
  else [(cl e Z i, (cl e Z i : ℝ), 1 - e (i + 1) / ((cl e Z i : ℝ) / Z)),
    (cl e Z i + 1, ((cl e Z i + 1 : ℕ) : ℝ),
      (1 - ((cl e Z i : ℝ) / Z) / e i) * (e (i + 1) / ((cl e Z i : ℝ) / Z)))]

/-- The parameterised moment items of a segment. -/
noncomputable def segMP (e : ℕ → ℝ) (Z N k : ℕ) (js : List (ℕ × ℕ)) : List (List (ℕ × ℝ × ℝ)) :=
  (List.range N).map (mlabelP e Z) ++ (js.map fun jp => [(jp.1, (0 : ℝ), uw k jp.2)]).reverse

lemma inst_mlabelP (α : ℝ) (i : ℕ) :
    inst α (mlabelP e Z i) = mlabelItem e Z (fun c => exp (α * c)) i := by
  unfold mlabelP mlabelItem
  split_ifs <;> simp [inst, det, two]

lemma segMItems_eq (α : ℝ) (N k : ℕ) (js : List (ℕ × ℕ)) :
    segMItems e Z N α k js = (segMP e Z N k js).map (inst α) := by
  unfold segMItems segMP mlabelList msmallItems
  rw [List.map_append, List.map_map, List.map_reverse, List.map_map]
  congr 1
  · exact List.map_congr_left fun i _ => (inst_mlabelP α i).symm
  · congr 1
    exact List.map_congr_left fun jp _ => by simp [inst, det]

lemma segMP_nonneg {N : ℕ} (H : WinHyp e Z N) (k : ℕ) (js : List (ℕ × ℕ)) :
    ∀ x ∈ segMP e Z N k js, ∀ p ∈ x, 0 ≤ p.2.2 := by
  intro x hx p hp
  simp only [segMP, List.mem_append, List.mem_map, List.mem_range, List.mem_reverse] at hx
  rcases hx with ⟨i, hi, rfl⟩ | ⟨jp, -, rfl⟩
  · have hN := mlabel_NN H hi (K := fun c => exp ((0 : ℝ) * c)) fun c => (exp_pos _).le
    rw [← inst_mlabelP] at hN
    have := hN (p.1, exp (0 * p.2.1) * p.2.2) (List.mem_map_of_mem hp)
    simpa using this
  · simp only [List.mem_singleton] at hp
    subst hp
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _

/-- **Interpolation of the segment moments** between two scaling exponents. -/
theorem segM_interp {N : ℕ} (H : WinHyp e Z N) {α₁ α α₂ : ℝ} (h1 : α₁ ≤ α) (h2 : α ≤ α₂)
    (k : ℕ) (js : List (ℕ × ℕ)) (ε : Bool) (kk : ℤ) :
    exp (-α * kk) * M ε kk (segMItems e Z N α k js) ≤
      exp (-α₁ * kk) * M ε kk (segMItems e Z N α₁ k js) +
        exp (-α₂ * kk) * M ε kk (segMItems e Z N α₂ k js) := by
  have h := M_interp h1 h2 _ (segMP_nonneg H k js) ε kk (-kk)
  simp only [mul_neg, ← neg_mul] at h
  rw [segMItems_eq, segMItems_eq, segMItems_eq]
  simpa [neg_mul] using h

end ChenRay.Support
