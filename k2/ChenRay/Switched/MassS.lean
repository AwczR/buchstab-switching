import ChenRay.Switched.Premises
import ChenRay.Switched.WinMain

/-!
# The `s`-sum of the windowed prime-triple mass

For a window `w` and fixed `q, r` (`L = log N`, `ℓ = log(qr)`):

`Σ_{s ∈ S_w} τ(s) K(qrs/N) ≤ (qr/N) · Σ_{e^{tp} < p ≤ e^{t}} p`,  `t = min(th, Δ + L - ℓ)`,

with `tp = log s_lo - 1/100`, `th = log s_hi + 1/100`, `Δ = 1/1000` (`s_sum_le`). With `PSumUp`,
`PSumLow` this is `≤ (N/(qr)) · (e^{2t+2ℓ-2L} Pup t - e^{2tp+2ℓ-2L} Plow⁺ tp)` when `tp ≤ t`, and `0`
otherwise (`s_sum_le_P`). `Gfun_mono`: `ℓ ↦ e^{2t(ℓ)+2ℓ-2L} Pup(t(ℓ))` is nondecreasing.
-/

namespace ChenRay.Switched

open BuchstabSwitchingK2 BuchstabSwitchingK2.FiniteSlabs Finset
open scoped Classical

/-- `K(x).re ≤ x · [x ≤ e^Δ]` (for `x ≥ 0`). -/
lemma kern_re_le {u : ℝ} (hu : 0 ≤ u) :
    (logSmoothLinearKernelC (1 / 1000 : ℝ) u).re ≤ if u ≤ Real.exp (1 / 1000) then u else 0 := by
  unfold logSmoothLinearKernelC
  by_cases h1 : 0 < u
  · simp only [h1, ↓reduceIte]
    by_cases h2 : u ≤ 1
    · have h2' : u ≤ Real.exp (1 / 1000) := h2.trans (by have := Real.add_one_le_exp (1 / 1000 : ℝ); linarith)
      simp only [h2, h2', ↓reduceIte]
      simp
    · simp only [h2, ↓reduceIte]
      by_cases h3 : u ≤ Real.exp (1 / 1000)
      · simp only [h3, ↓reduceIte, Complex.ofReal_re]
        have : 0 ≤ Real.log u := Real.log_nonneg (le_of_lt (not_le.mp h2))
        have h0 : 0 ≤ u * (Real.log u / (1 / 1000)) := mul_nonneg h1.le (by positivity)
        nlinarith
      · simp only [h3, ↓reduceIte, Complex.zero_re, le_refl]
  · simp only [h1, ↓reduceIte]; split_ifs <;> simp [hu]

/-- Primes in `(⌊e^a⌋, ⌊e^b⌋]`. -/
noncomputable def primeIocSum (a b : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Ioc (Nat.floor (Real.exp a)) (Nat.floor (Real.exp b))).filter Nat.Prime, (p : ℝ)

lemma primeIocSum_eq {a b : ℝ} (hab : a ≤ b) :
    primeIocSum a b = psum (Real.exp b) - psum (Real.exp a) := by
  unfold primeIocSum psum
  have hAB : Nat.floor (Real.exp a) ≤ Nat.floor (Real.exp b) :=
    Nat.floor_mono (Real.exp_le_exp.mpr hab)
  rw [eq_sub_iff_add_eq, ← Finset.sum_union]
  · congr 1
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range]
    constructor
    · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨h1, h3⟩) <;> exact ⟨by omega, h3⟩
    · rintro ⟨h1, h3⟩
      by_cases h : p ≤ Nat.floor (Real.exp a)
      · exact Or.inr ⟨by omega, h3⟩
      · exact Or.inl ⟨⟨by omega, by omega⟩, h3⟩
  · rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range] at h1 h2
    omega

lemma primeIocSum_nonneg (a b : ℝ) : 0 ≤ primeIocSum a b :=
  Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

lemma primeIocSum_eq_zero {a b : ℝ} (hab : b ≤ a) : primeIocSum a b = 0 := by
  unfold primeIocSum
  rw [Finset.Ioc_eq_empty (not_lt.mpr (Nat.floor_mono (Real.exp_le_exp.mpr hab)))]
  simp

/-- `tp`, `th` of a window. -/
noncomputable def wTp (w : CoarseWindowU) : ℝ := (w.sLoU : ℝ) / 100000 - 1 / 100
noncomputable def wTh (w : CoarseWindowU) : ℝ := (w.sHiU : ℝ) / 100000 + 1 / 100

theorem s_sum_le {N : ℕ} (hN : 0 < N) (w : CoarseWindowU) {q r : ℕ} (hq : 0 < q) (hr : 0 < r) :
    ∑ s ∈ coarseWinS N w, coarseWinWS w s *
        (logSmoothLinearKernelC (1 / 1000 : ℝ) (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re ≤
      ((q : ℝ) * r / N) * primeIocSum (wTp w)
        (min (wTh w) (1 / 1000 + Real.log N - Real.log q - Real.log r)) := by
  set t := min (wTh w) (1 / 1000 + Real.log N - Real.log q - Real.log r)
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hterm : ∀ s ∈ coarseWinS N w, coarseWinWS w s *
      (logSmoothLinearKernelC (1 / 1000 : ℝ) (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re ≤
      if (((q * r * s : ℕ) : ℝ) / (N : ℝ)) ≤ Real.exp (1 / 1000) then ((q : ℝ) * r / N) * s else 0 := by
    intro s _
    have hx : 0 ≤ (((q * r * s : ℕ) : ℝ) / (N : ℝ)) := by positivity
    have hk := kern_re_le hx
    have hk0 := kern_re_nonneg (((q * r * s : ℕ) : ℝ) / (N : ℝ))
    have hw0 := trapezoidWindow_nonneg ((w.sLoU : ℝ) / 100000) ((w.sHiU : ℝ) / 100000) (1 / 100) (1 / 100)
      (Real.log (s : ℝ))
    have hw1 := trapezoidWindow_le_one ((w.sLoU : ℝ) / 100000) ((w.sHiU : ℝ) / 100000) (1 / 100) (1 / 100)
      (Real.log (s : ℝ))
    have h1 : coarseWinWS w s *
        (logSmoothLinearKernelC (1 / 1000 : ℝ) (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re ≤
        (logSmoothLinearKernelC (1 / 1000 : ℝ) (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re := by
      unfold coarseWinWS; exact mul_le_of_le_one_left hk0 hw1
    refine h1.trans (hk.trans (le_of_eq ?_))
    split_ifs <;> push_cast <;> ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold primeIocSum
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => ?_) fun _ _ _ => Nat.cast_nonneg _
  simp only [Finset.mem_filter, coarseWinS, Finset.mem_Ioc] at hs ⊢
  obtain ⟨⟨⟨h1, h2⟩, hpr, _⟩, hx⟩ := hs
  have hs0 : 0 < s := hpr.pos
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs0
  refine ⟨⟨by simpa [wTp] using h1, ?_⟩, hpr⟩
  refine Nat.le_floor ?_
  have hsth : (s : ℝ) ≤ Real.exp (wTh w) := by
    have := (Nat.cast_le (α := ℝ)).mpr h2
    exact this.trans (Nat.floor_le (Real.exp_pos _).le)
  have hsx : (s : ℝ) ≤ Real.exp (1 / 1000 + Real.log N - Real.log q - Real.log r) := by
    rw [div_le_iff₀ hNR] at hx
    push_cast at hx
    rw [Real.exp_sub, Real.exp_sub, Real.exp_add, Real.exp_log hNR, Real.exp_log hqR, Real.exp_log hrR,
      le_div_iff₀ hrR, le_div_iff₀ hqR]
    nlinarith
  rcases min_choice (wTh w) (1 / 1000 + Real.log N - Real.log q - Real.log r) with h | h <;>
    simp only [t, h] <;> assumption

lemma Pup_pos {t : ℝ} (ht : 0 < t) : 0 < Pup t := by
  unfold Pup; positivity

lemma xexp_anti' {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    y * Real.exp (-y / 2) ≤ x * Real.exp (-x / 2) := by
  have h1 : y ≤ x * Real.exp ((y - x) / 2) := by
    have := Real.add_one_le_exp ((y - x) / 2)
    have h2 : y ≤ x * ((y - x) / 2 + 1) := by nlinarith
    exact h2.trans (mul_le_mul_of_nonneg_left this (by linarith))
  have e : Real.exp (-x / 2) = Real.exp ((y - x) / 2) * Real.exp (-y / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e]
  have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-y / 2)).le
  linarith

lemma Pup_anti {t t' : ℝ} (ht : 2 ≤ t) (htt : t ≤ t') : Pup t' ≤ Pup t := by
  unfold Pup
  have ht0 : 0 < t := by linarith
  have h1 : 1 / (2 * t') ≤ 1 / (2 * t) := one_div_le_one_div_of_le (by positivity) (by linarith)
  have h2 : (13 / 20) / t' ^ 2 ≤ (13 / 20) / t ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ ht0.le htt 2)
  have h3 : (1 + 1 / (2 * t') + (13 / 20) / t' ^ 2) / (2 * t') ≤
      (1 + 1 / (2 * t) + (13 / 20) / t ^ 2) / (2 * t) :=
    div_le_div₀ (by positivity) (by linarith) (by positivity) (by linarith)
  have h4 : t' * Real.exp (-t' / 2) / 15 ≤ t * Real.exp (-t / 2) / 15 :=
    div_le_div_of_nonneg_right (xexp_anti' ht htt) (by norm_num)
  have h5 : Real.exp (-2 * t') ≤ Real.exp (-2 * t) := Real.exp_le_exp.mpr (by linarith)
  linarith

/-- `G(ℓ) = e^{2t+2ℓ-2L} Pup t`, `t = min(th, Δ + L - ℓ)`. -/
noncomputable def Gfun (L th ℓ : ℝ) : ℝ :=
  Real.exp (2 * min th (1 / 1000 + L - ℓ) + 2 * ℓ - 2 * L) * Pup (min th (1 / 1000 + L - ℓ))

lemma Gfun_mono {L th ℓ ℓ' : ℝ} (hℓ : ℓ ≤ ℓ') (h8 : 8 ≤ min th (1 / 1000 + L - ℓ')) :
    Gfun L th ℓ ≤ Gfun L th ℓ' := by
  unfold Gfun
  set t := min th (1 / 1000 + L - ℓ)
  set t' := min th (1 / 1000 + L - ℓ')
  have htt : t' ≤ t := min_le_min le_rfl (by linarith)
  have hsum : t + ℓ ≤ t' + ℓ' := by
    rcases min_choice th (1 / 1000 + L - ℓ') with h | h
    · have : t ≤ th := min_le_left _ _
      rw [show t' = th from h]; linarith
    · have : t ≤ 1 / 1000 + L - ℓ := min_le_right _ _
      rw [show t' = 1 / 1000 + L - ℓ' from h]; linarith
  have hP := Pup_anti (by linarith) htt
  have hPt := Pup_pos (show 0 < t by linarith)
  exact mul_le_mul (Real.exp_le_exp.mpr (by linarith)) hP hPt.le (Real.exp_pos _).le

end ChenRay.Switched
