import ChenRay.Support.Moments
import ChenRay.GRay.LabelList
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Scale covariance of the label support moments (discrete G lemma)

Design doc §8: for the pure-label majorant `G`, `G_σ(λℓ, λX) ≤ e^{(1-σ)(λ-1)ℓ} Φ_σ(λ) G_σ(ℓ, X)`
with `Φ_σ(λ) = exp(∫_{c0/λ}^{c0} e^{(1-σ)u} du/u) ≤ λ^{e^{(1-σ)c0}}`. In normalised label
coordinates on a fixed grid `1/Z`, the label items at level `λ L1` are those at `L1` with every
part's weight multiplied by `e^{(1-σ)(λ-1)L' t} ≤ e^{γ c}` (a tilt, `t` the label, `c` its cost)
followed by a tail of new labels below `c0/(λ L1)`... `c0/L1`. Here, for support moments `M`
(`Support/Moments`):

* `tilt_le` (growth): if the costs are sorted (`Sorted cm L`: the parts of each item cost at most
  `cm`, and later items cost at most the chosen part), then
  `M(true, k, tilt γ L) ≤ e^{γ max(k-1, 0)} M(true, k, L)` and
  `M(false, k, tilt γ L) ≤ e^{γ max(k-1, cm)} M(false, k, L)`:
  a passing configuration has total cost `≤ k - 1` (upper) or `≤ max(k - 1, cm)` (lower).
* `M_append_le` / `M_le_exp` (tail): `M(L ++ T) ≤ exp(Σ_T g) · M(L)`; the tail is unconstrained.
* `G_scale`: the two combined.
* `sum_g_labs_le`: label items over windows from `e (i+m)` to `e i` have `Σ g ≤ log(e i/e (i+m))`,
  so a tail with weights at most `e^{β c0} ×` mass has `exp(Σ g) ≤ λ^{e^{β c0}}`
  (`exp_mul_log_eq`), the factor `Φ`.
-/

namespace ChenRay.GRay

open ChenRay.Rosser ChenRay.Support Real

lemma psum_map (f : ℕ × ℝ → ℝ) (φ : ℕ × ℝ → ℕ × ℝ) :
    ∀ l : List (ℕ × ℝ), psum f (l.map φ) = psum (fun p => f (φ p)) l
  | [] => rfl
  | p :: ps => by simp [psum_map f φ ps]

/-- Multiply each part's weight by `e^{γ c}`. -/
noncomputable def tilt (γ : ℝ) (x : Item) : Item :=
  ⟨x.parts.map fun p => (p.1, p.2 * exp (γ * p.1))⟩

/-- Costs nonincreasing along any configuration, all at most `cm`. -/
inductive Sorted : ℕ → List Item → Prop
  | nil (cm : ℕ) : Sorted cm []
  | cons {cm : ℕ} {x : Item} {L : List Item} : (∀ p ∈ x.parts, p.1 ≤ cm) → Sorted cm L →
      (∀ p ∈ x.parts, Sorted p.1 L) → Sorted cm (x :: L)

lemma tilt_nn {γ : ℝ} {x : Item} (h : NN x) : NN (tilt γ x) := by
  intro p hp
  simp only [tilt, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  exact mul_nonneg (h q hq) (exp_pos _).le

/-- Growth of the support moments under a tilt `e^{γ c}`. -/
theorem tilt_le {γ : ℝ} (hγ : 0 ≤ γ) : ∀ {cm : ℕ} {L : List Item}, Sorted cm L →
    (∀ x ∈ L, NN x) → ∀ k : ℤ,
      M true k (L.map (tilt γ)) ≤ exp (γ * max ((k : ℝ) - 1) 0) * M true k L ∧
      M false k (L.map (tilt γ)) ≤ exp (γ * max ((k : ℝ) - 1) cm) * M false k L
  | cm, [], _, _, k => by
    simp only [List.map_nil, M_nil, mul_one]
    exact ⟨one_le_exp (mul_nonneg hγ (le_max_right _ _)),
      one_le_exp (mul_nonneg hγ ((Nat.cast_nonneg cm).trans (le_max_right _ _)))⟩
  | cm, x :: L, .cons hx hL hp, hN, k => by
    have hNx : NN x := hN x (by simp)
    have hNL : ∀ y ∈ L, NN y := fun y hy => hN y (by simp [hy])
    have ihL := tilt_le hγ hL hNL
    have hM := M_nonneg hNL
    constructor
    · simp only [List.map_cons, M, tilt, psum_map]
      have h1 := (ihL k).1
      have h2 : psum (fun p => if 3 * (p.1 : ℤ) < k then p.2 * exp (γ * p.1) *
            M false (k - p.1) (L.map (tilt γ)) else 0) x.parts ≤
          exp (γ * max ((k : ℝ) - 1) 0) *
            psum (fun p => if 3 * (p.1 : ℤ) < k then p.2 * M false (k - p.1) L else 0)
              x.parts := by
        rw [← psum_mul_left]
        apply psum_le; intro p hpx
        split_ifs with h3
        · have ih := (tilt_le hγ (hp p hpx) hNL (k - p.1)).2
          have hw := hNx p hpx
          have hc : γ * p.1 + γ * max (((k - p.1 : ℤ) : ℝ) - 1) (p.1 : ℝ) ≤
              γ * max ((k : ℝ) - 1) 0 := by
            rw [← mul_add]; apply mul_le_mul_of_nonneg_left _ hγ
            have h3' : 3 * (p.1 : ℝ) + 1 ≤ k := by exact_mod_cast h3
            push_cast
            rcases le_total ((k : ℝ) - p.1 - 1) (p.1 : ℝ) with h | h
            · rw [max_eq_right h]; exact le_max_of_le_left (by linarith)
            · rw [max_eq_left h]; exact le_max_of_le_left (by linarith)
          calc p.2 * exp (γ * p.1) * M false (k - p.1) (L.map (tilt γ))
              ≤ p.2 * exp (γ * p.1) * (exp (γ * max (((k - p.1 : ℤ) : ℝ) - 1) (p.1 : ℝ)) *
                  M false (k - p.1) L) :=
                mul_le_mul_of_nonneg_left ih (mul_nonneg hw (exp_pos _).le)
            _ = p.2 * M false (k - p.1) L *
                exp (γ * p.1 + γ * max (((k - p.1 : ℤ) : ℝ) - 1) (p.1 : ℝ)) := by
                rw [exp_add]; ring
            _ ≤ p.2 * M false (k - p.1) L * exp (γ * max ((k : ℝ) - 1) 0) :=
                mul_le_mul_of_nonneg_left (exp_le_exp.2 hc) (mul_nonneg hw (hM _ _))
            _ = _ := by ring
        · simp
      calc _ ≤ exp (γ * max ((k : ℝ) - 1) 0) * M true k L + exp (γ * max ((k : ℝ) - 1) 0) *
            psum (fun p => if 3 * (p.1 : ℤ) < k then p.2 * M false (k - p.1) L else 0)
              x.parts := add_le_add h1 h2
        _ = _ := by ring
    · simp only [List.map_cons, M, tilt, psum_map]
      have h1 := (ihL k).2
      have h2 : psum (fun p => p.2 * exp (γ * p.1) * M true (k - p.1) (L.map (tilt γ)))
            x.parts ≤
          exp (γ * max ((k : ℝ) - 1) cm) * psum (fun p => p.2 * M true (k - p.1) L) x.parts := by
        rw [← psum_mul_left]
        apply psum_le; intro p hpx
        have ih := (tilt_le hγ (hp p hpx) hNL (k - p.1)).1
        have hw := hNx p hpx
        have hcm : (p.1 : ℝ) ≤ cm := by exact_mod_cast hx p hpx
        have hc : γ * p.1 + γ * max (((k - p.1 : ℤ) : ℝ) - 1) 0 ≤
            γ * max ((k : ℝ) - 1) cm := by
          rw [← mul_add]; apply mul_le_mul_of_nonneg_left _ hγ
          push_cast
          rcases le_total ((k : ℝ) - p.1 - 1) 0 with h | h
          · rw [max_eq_right h]; exact le_max_of_le_right (by linarith)
          · rw [max_eq_left h]; exact le_max_of_le_left (by linarith)
        calc p.2 * exp (γ * p.1) * M true (k - p.1) (L.map (tilt γ))
            ≤ p.2 * exp (γ * p.1) * (exp (γ * max (((k - p.1 : ℤ) : ℝ) - 1) 0) *
                M true (k - p.1) L) :=
              mul_le_mul_of_nonneg_left ih (mul_nonneg hw (exp_pos _).le)
          _ = p.2 * M true (k - p.1) L *
              exp (γ * p.1 + γ * max (((k - p.1 : ℤ) : ℝ) - 1) 0) := by
              rw [exp_add]; ring
          _ ≤ p.2 * M true (k - p.1) L * exp (γ * max ((k : ℝ) - 1) cm) :=
              mul_le_mul_of_nonneg_left (exp_le_exp.2 hc) (mul_nonneg hw (hM _ _))
          _ = _ := by ring
      calc _ ≤ exp (γ * max ((k : ℝ) - 1) cm) * M false k L +
            exp (γ * max ((k : ℝ) - 1) cm) * psum (fun p => p.2 * M true (k - p.1) L) x.parts :=
            add_le_add h1 h2
        _ = _ := by ring

/-- A tail whose moments are at most `C` multiplies the moments by at most `C`. -/
theorem M_append_le {T : List Item} {C : ℝ} (hC : ∀ ε k, M ε k T ≤ C) :
    ∀ {L : List Item}, (∀ x ∈ L, NN x) → ∀ ε k, M ε k (L ++ T) ≤ C * M ε k L
  | [], _, ε, k => by simpa using hC ε k
  | x :: L, hN, ε, k => by
    have hNx : NN x := hN x (by simp)
    have hNL : ∀ y ∈ L, NN y := fun y hy => hN y (by simp [hy])
    have ih := M_append_le hC hNL
    cases ε
    · simp only [List.cons_append, M]
      have : psum (fun p => p.2 * M true (k - p.1) (L ++ T)) x.parts ≤
          C * psum (fun p => p.2 * M true (k - p.1) L) x.parts := by
        rw [← psum_mul_left]; apply psum_le; intro p hp
        have := mul_le_mul_of_nonneg_left (ih true (k - p.1)) (hNx p hp)
        linarith
      linarith [ih false k]
    · simp only [List.cons_append, M]
      have : psum (fun p => if 3 * (p.1 : ℤ) < k then p.2 * M false (k - p.1) (L ++ T) else 0)
          x.parts ≤ C * psum (fun p => if 3 * (p.1 : ℤ) < k then p.2 * M false (k - p.1) L
            else 0) x.parts := by
        rw [← psum_mul_left]; apply psum_le; intro p hp
        split_ifs
        · have := mul_le_mul_of_nonneg_left (ih false (k - p.1)) (hNx p hp)
          linarith
        · simp
      linarith [ih true k]

/-- Total weight of a list of items. -/
noncomputable def gsum (T : List Item) : ℝ := (T.map Item.g).sum

/-- An unconstrained tail: `M ≤ exp(Σ g)`. -/
theorem M_le_exp : ∀ {T : List Item}, (∀ x ∈ T, NN x) → ∀ ε k, M ε k T ≤ exp (gsum T)
  | [], _, ε, k => by simp [gsum]
  | x :: T, hN, ε, k => by
    have hNx : NN x := hN x (by simp)
    have hNT : ∀ y ∈ T, NN y := fun y hy => hN y (by simp [hy])
    have ih := M_le_exp hNT
    have hg : psum (fun p => p.2 * exp (gsum T)) x.parts = x.g * exp (gsum T) := by
      unfold Item.g
      have := psum_mul_left (exp (gsum T)) Prod.snd x.parts
      rw [mul_comm (psum _ _), ← this]; congr 1; funext p; ring
    have hg0 : 0 ≤ x.g := psum_nonneg hNx
    have key : (1 + x.g) * exp (gsum T) ≤ exp (gsum (x :: T)) := by
      simp only [gsum, List.map_cons, List.sum_cons]
      rw [exp_add]
      exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp x.g]) (exp_pos _).le
    cases ε
    · simp only [M]
      have : psum (fun p => p.2 * M true (k - p.1) T) x.parts ≤
          psum (fun p => p.2 * exp (gsum T)) x.parts :=
        psum_le fun p hp => mul_le_mul_of_nonneg_left (ih _ _) (hNx p hp)
      nlinarith [ih false k]
    · simp only [M]
      have : psum (fun p => if 3 * (p.1 : ℤ) < k then p.2 * M false (k - p.1) T else 0)
          x.parts ≤ psum (fun p => p.2 * exp (gsum T)) x.parts := by
        apply psum_le; intro p hp
        split_ifs
        · exact mul_le_mul_of_nonneg_left (ih _ _) (hNx p hp)
        · exact mul_nonneg (hNx p hp) (exp_pos _).le
      nlinarith [ih true k]

/-- The discrete G lemma: tilted main list followed by a tail. -/
theorem G_scale {γ : ℝ} (hγ : 0 ≤ γ) {cm : ℕ} {L T : List Item} (hS : Sorted cm L)
    (hN : ∀ x ∈ L, NN x) (hNT : ∀ x ∈ T, NN x) (k : ℤ) :
    M true k (L.map (tilt γ) ++ T) ≤
      exp (γ * max ((k : ℝ) - 1) 0) * exp (gsum T) * M true k L ∧
    M false k (L.map (tilt γ) ++ T) ≤
      exp (γ * max ((k : ℝ) - 1) cm) * exp (gsum T) * M false k L := by
  have hNt : ∀ x ∈ L.map (tilt γ), NN x := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact tilt_nn (hN y hy)
  have hA := M_append_le (M_le_exp hNT) hNt
  have ht := tilt_le hγ hS hN k
  have he := (exp_pos (gsum T)).le
  exact ⟨(hA true k).trans (by nlinarith [ht.1]), (hA false k).trans (by nlinarith [ht.2])⟩

/-- `Φ`: `exp(B log λ) = λ^B`. -/
lemma exp_mul_log_eq {B l : ℝ} (hl : 0 < l) : exp (B * log l) = l ^ B := by
  rw [rpow_def_of_pos hl, mul_comm]

/-- The label masses of a run of windows: `Σ g ≤ log(e i / e (i+m))`. -/
theorem sum_g_labs_le {Z : ℝ} (hZ : 0 < Z) {e : ℕ → ℝ} (he : StrictAnti e)
    (hpos : ∀ i, 0 < e i) : ∀ (m i : ℕ), gsum (labs Z e i m) ≤ log (e i / e (i + m))
  | 0, i => by simp [gsum, labs, div_self (hpos i).ne']
  | m + 1, i => by
    have hlt : e (i + 1) < e i := he (Nat.lt_succ_self i)
    have ih := sum_g_labs_le hZ he hpos m (i + 1)
    have hg : Item.g (labItem Z (e (i + 1)) (e i)) = 1 - e (i + 1) / e i := by
      unfold Item.g labItem
      rw [chain_g (labItem_chain hZ (hpos (i + 1)) hlt).1]
      field_simp [(hpos (i + 1)).ne', (hpos i).ne']
    have hlog : 1 - e (i + 1) / e i ≤ log (e i / e (i + 1)) := by
      have h := log_le_sub_one_of_pos (div_pos (hpos (i + 1)) (hpos i))
      rw [log_div (hpos (i + 1)).ne' (hpos i).ne'] at h
      rw [log_div (hpos i).ne' (hpos (i + 1)).ne']
      linarith
    simp only [gsum, labs, List.map_cons, List.sum_cons] at ih ⊢
    rw [hg, show i + 1 + m = i + (m + 1) by ring] at *
    have : log (e i / e (i + (m + 1))) = log (e i / e (i + 1)) +
        log (e (i + 1) / e (i + (m + 1))) := by
      rw [log_div (hpos i).ne' (hpos _).ne', log_div (hpos i).ne' (hpos _).ne',
        log_div (hpos _).ne' (hpos _).ne']; ring
    rw [this]; linarith

end ChenRay.GRay
