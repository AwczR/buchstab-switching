import ChenRay.Switched.SegmentChen
import ChenRay.Switched.SegmentCert

/-!
# Closing the `SwSegN.Valid` fields from moment runs

* `momN`: the scaled moment field (`mom0`, `momH`) from a bottom run (`α_b`, run start `zb`) and a top
  run (`α_t`, run end `zl`) and rational bounds `s_b, s_t ≤ m` of their scaled slots;
* `mom1N`: the `σ = 1` field from a run at `α = 0`;
* `slackN`: the small-prime slack from `aLo ≤ zb/(Z(1-η))`;
* `slot_le`: a slot bound in `ℚ`, read in `ℝ`.
-/

namespace ChenRay.Switched

open ChenRay.Rosser ChenRay.Rosser.Packed ChenRay.Support ChenRay.Errors ChenRay.Labels
  BuchstabSwitchingK2 BuchstabSwitchingK2.FiniteSlabs

lemma slot_le {x : ℕ} {m : ℚ} (h : (x : ℚ) / 2 ^ 40 ≤ m) : (x : ℝ) / 2 ^ 40 ≤ (m : ℝ) := by
  have := (Rat.cast_le (K := ℝ)).2 h; push_cast at this; exact this

lemma alpha_lo {αb zb : ℚ} {Z : ℕ} (hZ : 0 < Z) {k : ℕ} (hk : k ≤ 2)
    (h : αb * (Z * (1 - 1 / 2000)) ≤ (1 - (k : ℚ) / 2) * zb) {y : ℝ} (hy : (zb : ℝ) ≤ y) :
    (αb : ℝ) ≤ (1 - (k : ℝ) / 2) * y / (Z * (1 - 1 / 2000)) := by
  have hZR : (0 : ℝ) < Z * (1 - 1 / 2000) := by
    have : (0 : ℝ) < Z := by exact_mod_cast hZ
    positivity
  have hk2 : (0 : ℝ) ≤ 1 - (k : ℝ) / 2 := by
    have : (k : ℝ) ≤ 2 := by exact_mod_cast hk
    linarith
  rw [le_div_iff₀ hZR]
  have h' := (Rat.cast_le (K := ℝ)).2 h
  push_cast at h'
  nlinarith [mul_le_mul_of_nonneg_left hy hk2]

lemma alpha_hi {αt zl : ℚ} {Z : ℕ} (hZ : 0 < Z) {k : ℕ} (hk : k ≤ 2)
    (h : (1 - (k : ℚ) / 2) * zl ≤ αt * (Z * (1 - 1 / 2000))) {y : ℝ} (hy : y ≤ (zl : ℝ)) :
    (1 - (k : ℝ) / 2) * y / (Z * (1 - 1 / 2000)) ≤ (αt : ℝ) := by
  have hZR : (0 : ℝ) < Z * (1 - 1 / 2000) := by
    have : (0 : ℝ) < Z := by exact_mod_cast hZ
    positivity
  have hk2 : (0 : ℝ) ≤ 1 - (k : ℝ) / 2 := by
    have : (k : ℝ) ≤ 2 := by exact_mod_cast hk
    linarith
  rw [div_le_iff₀ hZR]
  have h' := (Rat.cast_le (K := ℝ)).2 h
  push_cast at h'
  nlinarith [mul_le_mul_of_nonneg_left hy hk2]

/-- **Scaled moments from a bottom and a top run.** -/
theorem momN (hL : LabelPremise) {Z : ℕ} (hZ : 0 < Z) (hZp : Z + 2 ≤ 3001) (js : List (ℕ × ℕ))
    {K : ℤ} (hK : 0 ≤ K) {k : ℕ} (hk : k ≤ 2) {zb zl αb αt m : ℚ} {sb st : ℝ}
    (hb : αb * (Z * (1 - 1 / 2000)) ≤ (1 - (k : ℚ) / 2) * zb)
    (ht : (1 - (k : ℚ) / 2) * zl ≤ αt * (Z * (1 - 1 / 2000))) (hsb : sb ≤ m) (hst : st ≤ m)
    (Hb : ∀ z : ℝ, Real.exp 20 ≤ z → Real.log z ≤ zl →
      M true K (segMItems (endpoint (gOf (primesDesc z))) Z (primesDesc z).length αb k js) ≤
        Real.exp ((αb : ℝ) * K.toNat) * sb)
    (Ht : ∀ z : ℝ, Real.exp 20 ≤ z → Real.log z ≤ zl →
      M true K (segMItems (endpoint (gOf (primesDesc z))) Z (primesDesc z).length αt k js) ≤
        Real.exp ((αt : ℝ) * K.toNat) * st) :
    ∀ z y : ℝ, Real.exp 20 ≤ z → Real.log z ≤ y → (zb : ℝ) ≤ y → y ≤ zl →
      M true K ((realPItems z Z js).map (scale (uw k))) ≤
        Real.exp ((1 - (k : ℝ) / 2) * y / (Z * (1 - 1 / 2000)) * K) * (m : ℝ) := by
  intro z y hz1 hzy hzb hyl
  have hz2 : Real.log z ≤ zl := hzy.trans hyl
  have eK : ((K.toNat : ℕ) : ℝ) = (K : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hK
  have hb' := Hb z hz1 hz2
  have ht' := Ht z hz1 hz2
  rw [eK] at hb' ht'
  have h := mom_scaled hL hz1 hZ hZp hzy hk js (alpha_lo hZ hk hb hzb) (alpha_hi hZ hk ht hyl) hb' ht'
  exact h.trans (mul_le_mul_of_nonneg_left (max_le hsb hst) (Real.exp_pos _).le)

/-- The `σ = 1` moments from a run at `α = 0`. -/
lemma mom1N {Mv s : ℝ} {α m : ℚ} {n : ℕ} (h : Mv ≤ Real.exp ((α : ℝ) * n) * s) (hα : α = 0)
    (hs : s ≤ m) : Mv ≤ (m : ℝ) := by
  rw [hα] at h; simp only [Rat.cast_zero, zero_mul, Real.exp_zero, one_mul] at h
  exact h.trans hs

/-- The small-prime slack above the bottom level. -/
lemma slackN {zb aLo E : ℚ} {Z : ℕ} {js : List (ℕ × ℕ)} (h1 : aLo ≤ zb / (Z * (1 - 1 / 2000)))
    (h2 : OSegQ.slackChk aLo E js = true) :
    ∀ a : ℝ, (zb : ℝ) / (Z * (1 - 1 / 2000)) ≤ a → smallSlack a js ≤ 0 := by
  intro a ha
  have h1' := (Rat.cast_le (K := ℝ)).2 h1
  push_cast at h1'
  exact slack_le_zero (h1'.trans ha) h2

end ChenRay.Switched
